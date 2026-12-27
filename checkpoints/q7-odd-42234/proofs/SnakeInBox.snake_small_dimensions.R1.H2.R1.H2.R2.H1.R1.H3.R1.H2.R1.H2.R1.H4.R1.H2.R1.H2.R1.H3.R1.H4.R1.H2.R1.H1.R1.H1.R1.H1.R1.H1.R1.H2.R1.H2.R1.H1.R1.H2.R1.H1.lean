import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2476414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13577312605488510795824) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 3408241) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 52233044189259)) (node (node (lf 1695879) (lf 1153060609606779068) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 1187975) (lf 102815948431523) (lf 102815948431523)) (lf 15503777987) (lf 14967070927)) (node (node (lf 14429642899) (lf 3162391) (lf 14429642899) (lf 14429642899)) (node (lf 1080961229026295952) (lf 139648178307096) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1695823) (lf 128108474425509)) (node (node (lf 12684861595) (lf 3391811) (lf 12684861595) (lf 12684861595)) (node (lf 66524279021593) (lf 138555109113976) (lf 66524279021593) (lf 66524279021593)) (lf 12544182333624451366932) (lf 1941613))) (node (node (node (lf 873787397950718084) (lf 9445818464106941382832) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 3391869) (lf 1368103) (lf 1368103)) (lf 4094107697) (lf 121510733373595)) (node (node (lf 3422724115) (lf 140203773386943) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 15301927012) (lf 11879686315) (lf 11879686315)) (lf 15637995657) (lf 14967087321)) (node (node (lf 101715631349911) (lf 3277089) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550824099) (lf 125356405981236) (lf 12550824099) (lf 12550824099)) (lf 13893198023) (lf 13208364209366475784230)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (lf 32439015923739) (lf 52232775721031) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 8120893496) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 1106053) (lf 26940786663461) (lf 26940786663461)) (lf 15235326147) (lf 68725718605853)) (node (node (lf 46732801122323) (lf 1157564759124410608) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 12080783412) (lf 3154468903) (lf 3154468903)) (lf 5302214723) (lf 1153043565163249872)) (node (node (lf 50029859676187) (lf 3195179) (lf 50029859676187) (lf 50029859676187)) (node (lf 103915996995733) (lf 119860995244116) (lf 103915996995733) (lf 103915996995733)) (lf 1728595) (lf 136904835916005)) (node (node (lf 2214830105) (lf 3359067) (lf 2214830105) (lf 2214830105)) (lf 9224227823600260169882) (lf 999917878962176198) (lf 8523751535))) (node (node (node (lf 1679493) (lf 16846119099) (lf 1679493) (lf 1679493)) (node (lf 101716168319113) (lf 14362386518) (lf 101716168319113) (lf 101716168319113)) (lf 15369543875) (lf 14832803997)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 16644186232) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 15504023779)) (node (node (lf 120409073868947) (lf 3506485) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819161239) (lf 131956025983066) (lf 12819161239) (lf 12819161239)) (lf 14430134419) (lf 136905372803241)) (node (node (lf 15235063971) (lf 3539301) (lf 15235063971) (lf 15235063971)) (lf 68723570810909) (lf 16711885015) (lf 132507192058063)))) (node (node (node (node (lf 548883) (lf 132507192107217) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 3539313) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705567) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 69826438225983) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102266259726498) (lf 11275395112) (lf 102266259726498) (lf 102266259726498)) (lf 118211393151171) (lf 17114587351)) (node (node (lf 18143619768341) (lf 3424537) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 117659019165736) (lf 3557187619) (lf 3557187619)) (lf 7449747535) (lf 128108474179749)) (node (node (lf 14832378013) (lf 3293509) (lf 14832378013) (lf 14832378013)) (lf 16711622837) (lf 121510330785941) (lf 7584194605))) (node (node (node (lf 303109) (lf 679987) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 3506557) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010400) (lf 138003676356763)) (node (node (lf 10134659219) (lf 1153061708313116862) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 16107233392) (lf 11879686309) (lf 11879686309)) (lf 15638143173) (lf 14967054545)) (node (node (lf 88520954912905) (lf 3309861) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638579237) (lf 138550545711156) (lf 31339638579237) (lf 31339638579237)) (lf 16040714439) (lf 131407277777063)) (node (node (lf 12819112095) (lf 3375445) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 52232641372183) (lf 132507057823917))) (node (node (node (lf 6198790635083801870468) (lf 141303956185273) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89462576903014139050622984) (lf 1187973) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161633475) (lf 12839492372788972978204)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 14228267092) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 1153043564894748832)) (node (node (lf 50031738707987) (lf 3457325) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (lf 5704933395) (lf 16175145191)) (node (node (lf 10805813401) (lf 3490139) (lf 10805813401) (lf 10805813401)) (lf 4094124061) (lf 999917328870719638) (lf 62129856897103))) (node (node (node (lf 918828892453732484) (lf 208915598770236) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 15301910628) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14295867589) (lf 139103053717661)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 17046839422) (lf 62125695688745) (lf 62125695688745)) (lf 7315497029) (lf 15504007331)) (node (node (lf 2214830107) (lf 3391803) (lf 2214830107) (lf 2214830107)) (node (lf 104465954029718) (lf 126459138850916) (lf 104465954029718) (lf 104465954029718)) (lf 1744981) (lf 7449976931)) (node (node (lf 12013887651) (lf 3457383) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 136903762043033) (lf 140203773452495)))) (node (node (node (node (lf 1335429) (lf 141303419347177) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3473779) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 12765570287955625000986)) (node (node (lf 401425) (lf 1720444884026638398) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 12483354682) (lf 4094009387) (lf 4094009387)) (lf 14027382981) (lf 122610245099727)) (node (node (lf 48930482233365) (lf 3244315) (lf 48930482233365) (lf 48930482233365)) (node (lf 11289668610479358230546) (lf 131952670539816) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 6375989319) (lf 1062975421309026468)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 8117540287063797563540) (lf 8389501005))) (node (node (node (lf 1351813) (lf 2056371) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 3408255) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 9224371956933029609626)) (node (node (lf 10403111059) (lf 17249067261) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 16912539772) (lf 15906218149) (lf 15906218149)) (lf 1044953874766020804) (lf 17248805025)) (node (node (lf 119309428072601) (lf 3227943) (lf 119309428072601) (lf 119309428072601)) (node (lf 29140480991253) (lf 119859250413626) (lf 29140480991253) (lf 29140480991253)) (lf 1513254010252525584) (lf 127008828350631)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 12617969311018801217558) (lf 139104127590573))) (node (node (node (lf 368669) (lf 136904768684216) (lf 368669) (lf 368669)) (node (lf 10920724719606218145800) (lf 11275378728) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 46734412128323) (lf 14832853149)) (node (node (lf 99516071190675) (lf 3293443) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 14630920282) (lf 11879702695) (lf 11879702695)) (lf 119860593524939) (lf 827491)) (node (node (lf 102815008792731) (lf 3162419) (lf 102815008792731) (lf 102815008792731)) (node (lf 846776247694688404) (lf 125358687682646) (lf 846776247694688404) (lf 846776247694688404)) (lf 6107586627) (lf 15638257833)) (node (node (lf 2885984291) (lf 3318163) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 66526426882073) (lf 8523735143))) (node (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 16107217008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172895966150788) (lf 69825364451415)) (node (node (lf 10256777031044682629126) (lf 3162383) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7583703085) (lf 116558433779736) (lf 7583703085) (lf 7583703085)) (lf 14832738507) (lf 59930162274341)) (node (node (lf 4093911069) (lf 3522875) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 139653278580836) (lf 3825639449) (lf 3825639449)) (lf 51132995624981) (lf 7315677227)) (node (node (lf 29139809902627) (lf 3391851) (lf 29139809902627) (lf 29139809902627)) (lf 851282596235411612) (lf 16711885013) (lf 1080995317645164718)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014928) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3449251) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196232862) (lf 122610379350227)) (node (node (lf 1450129) (lf 141304358887615) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 14362402902) (lf 4094009381) (lf 4094009381)) (lf 15638077639) (lf 140202699612319)) (node (node (lf 84628054252200188107194376) (lf 3490079) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12148170899) (lf 102266661453876) (lf 12148170899) (lf 12148170899)) (lf 14027448523) (lf 1612349146651181126)) (node (node (lf 6375612447) (lf 3244363) (lf 6375612447) (lf 6375612447)) (lf 1116994424494424216) (lf 990910679573102740) (lf 62129722662957))) (node (node (node (lf 319495) (lf 137454121795762) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 3539327) (lf 15503515811) (lf 15503515811)) (lf 97322144410151951708749891) (lf 51133398294605)) (node (node (lf 7748434236364146507923) (lf 141304224751857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 10201735192) (lf 3288719403) (lf 3288719403)) (lf 1044953874766020744) (lf 17248788641)) (node (node (lf 7969822190145161576584) (lf 3424553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363446580124630417428) (lf 136351925076026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16174948559) (lf 1044962122311188646)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224227824150620029098) (lf 122609976631495) (lf 1135039063399170220))) (node (node (node (lf 1417361) (lf 16980599003) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 12483338298) (lf 128104447402149) (lf 128104447402149)) (lf 11953868503918561476612) (lf 139103053766861)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 15436226662) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 6913024067)) (node (node (lf 120409073885339) (lf 3375413) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308711) (lf 138552827412566) (lf 12819308711) (lf 12819308711)) (lf 14295916739) (lf 16712016101)) (node (node (lf 3422871587) (lf 3391845) (lf 3422871587) (lf 3422871587)) (lf 8389107765) (lf 14564384981) (lf 8523735087))) (node (node (node (lf 1433745) (lf 141304224653501) (lf 1433745) (lf 1433745)) (node (lf 3959808043) (lf 16912523388) (lf 3959808043) (lf 3959808043)) (lf 12027664488512300269574) (lf 69825364418639)) (node (node (lf 10671562903) (lf 3293455) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 126454038577176) (lf 132503030849705) (lf 132503030849705)) (lf 14832738501) (lf 13134568224772871192612)) (node (node (lf 6241624093) (lf 3440961) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119897) (lf 139653412798566) (lf 66524279119897) (lf 66524279119897)) (lf 48933972254741) (lf 1630363545496207402)) (node (node (lf 55528357437477) (lf 3539307) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022027194524) (lf 1777817) (lf 62129856946225))))) (node (node (node (node (node (lf 548869) (lf 1657386792661942320) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 3441009) (lf 95119098552483) (lf 95119098552483)) (lf 8523341871) (lf 52233044189211)) (node (node (lf 1433759) (lf 1139548160517701820) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 10200743943) (lf 102816082649251) (lf 102816082649251)) (lf 14430101703) (lf 17114587355)) (node (node (lf 14429708439) (lf 3227927) (lf 14429708439) (lf 14429708439)) (node (lf 1080961228892078224) (lf 98967321215016) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5436465227) (lf 130307497681093)) (node (node (lf 14832345243) (lf 3178821) (lf 14832345243) (lf 14832345243)) (node (lf 11511308765289616048152) (lf 139654620758136) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 12544200348022960848916) (lf 7584194661))) (node (node (node (lf 1089541) (lf 9445818463007429755056) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 3416479) (lf 56627600613411) (lf 56627600613411)) (lf 4094042145) (lf 122610245066907)) (node (node (lf 5570207763) (lf 1153061709118554334) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 15435874311) (lf 11611234469) (lf 11611234469)) (lf 14564335813) (lf 14967087313)) (node (node (lf 119307817394327) (lf 3178789) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (lf 14966972619) (lf 128108608643271)) (node (node (lf 86441664369572614550798358) (lf 3211601) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455804051498) (lf 52232775720983) (lf 110016824881924623227781164))) (node (node (node (lf 1630343) (lf 8120893496) (lf 1630343) (lf 1630343)) (node (lf 31338833174565) (lf 139269) (lf 31338833174565) (lf 31338833174565)) (lf 13624729795) (lf 68725718556749)) (node (node (lf 29139004497941) (lf 3162371) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 12482723857) (lf 4228243499) (lf 4228243499)) (lf 6107553867) (lf 999920078052524192)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447589) (lf 125358553464916) (lf 103916265447589) (lf 103916265447589)) (lf 5839167571) (lf 15638257893)) (node (node (lf 10625473221738958618640) (lf 3391835) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 999917878962176150) (lf 7584211023))) (node (node (node (lf 1417373) (lf 1144052860663316666) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 14630469637) (lf 128105521160357) (lf 128105521160357)) (lf 117111747289283) (lf 16980353229)) (node (node (lf 6641530511650192507012) (lf 3178761) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 16912449553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 15369789635)) (node (node (lf 837756402579759250) (lf 3522869) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954128038) (lf 136354072559706) (lf 104465954128038) (lf 104465954128038)) (lf 14698569923) (lf 16175145129)) (node (node (lf 11476983971) (lf 3359079) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 14564384921) (lf 132507192058031)))) (node (node (node (node (lf 548899) (lf 141303419363561) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 3359091) (lf 125905692565667) (lf 125905692565667)) (lf 12819325103) (lf 52232909840411)) (node (node (lf 1187857) (lf 210015244632158) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 12080021511) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 14967038111)) (node (node (lf 31337759301653) (lf 3473689) (lf 31337759301653) (lf 31337759301653)) (node (lf 3557187603) (lf 119858042454056) (lf 3557187603) (lf 3557187603)) (lf 5302214727) (lf 1062977070778040516)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (lf 12416524441) (lf 117112149942421) (lf 8389501029))) (node (node (node (lf 565253) (lf 203416228479026) (lf 565253) (lf 565253)) (node (lf 11342766243) (lf 3539325) (lf 11342766243) (lf 11342766243)) (lf 1441185969645944864) (lf 9224371956933029675210)) (node (node (lf 10403094675) (lf 1148555359906676926) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 16643981319) (lf 12685025453) (lf 12685025453)) (lf 14564237449) (lf 17248805081)) (node (node (lf 101715631349909) (lf 3326245) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638579221) (lf 139650057355316) (lf 31339638579221) (lf 31339638579221)) (lf 16040845519) (lf 128108608413863)) (node (node (lf 14966595743) (lf 3391829) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 12617996333166656897094) (lf 139104396091597))) (node (node (node (lf 237585) (lf 140754200363224) (lf 237585) (lf 237585)) (node (lf 10920724719606218145828) (lf 10200743941) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 15235375299) (lf 14832853205)) (node (node (lf 83417800140907063963435012) (lf 3227907) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 14362001425) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 1153042465383121056)) (node (node (lf 10404224882845128286226) (lf 3457327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571364) (lf 138552693194836) (lf 846777897163571364) (lf 846777897163571364)) (lf 6107619411) (lf 132506789404841)) (node (node (lf 725166411895472272) (lf 3539291) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107771) (lf 1777753) (lf 62129856897071))) (node (node (node (lf 253969) (lf 208915598639164) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 15435874309) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369609413) (lf 9298154428528259072156)) (node (node (lf 47830433718291) (lf 3260685) (lf 47830433718291) (lf 47830433718291)) (node (lf 7583703087) (lf 92369177608216) (lf 7583703087) (lf 7583703087)) (lf 7315628109) (lf 1035953273856082082)) (node (node (lf 1946378261) (lf 3440955) (lf 1946378261) (lf 1946378261)) (node (lf 104465551376534) (lf 131956697071716) (lf 104465551376534) (lf 104465551376534)) (lf 51133264076883) (lf 7449976907)) (node (node (lf 15235113123) (lf 3506535) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 1777877) (lf 140203773452463)))) (node (node (node (node (lf 1597573) (lf 132507057660081) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 3506547) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 12765570287955624935450)) (node (node (lf 663569) (lf 1720444884026638398) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 14227767303) (lf 7315234859) (lf 7315234859)) (lf 14564253893) (lf 140202699612375)) (node (node (lf 48930482233353) (lf 3277083) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482931) (lf 136350717116456) (lf 1482931) (lf 1482931)) (lf 7449731143) (lf 1062977070777794724)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 990910679573217428) (lf 8389500973))) (node (node (node (lf 1613957) (lf 1859795) (lf 1613957) (lf 1613957)) (node (lf 15503532199) (lf 3441023) (lf 15503532199) (lf 15503532199)) (lf 4765294659) (lf 9224362949183415074970)) (node (node (lf 14161207443) (lf 141304358969585) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 17046683655) (lf 15906349229) (lf 15906349229)) (lf 972891882010476680) (lf 14832836817)) (node (node (lf 7969714099905612644488) (lf 3309863) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638464533) (lf 125356808634426) (lf 31339638464533) (lf 31339638464533)) (lf 14027448525) (lf 131407143297191)) (node (node (lf 12819095703) (lf 3539285) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 12617996332616565440534) (lf 1135039063399366860))) (node (node (node (lf 630829) (lf 1153058409375531192) (lf 630829) (lf 630829)) (node (lf 10920724719606218129416) (lf 12080021509) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55530505150531) (lf 121510733455565)) (node (node (lf 117108257235091) (lf 3326211) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 15301640209) (lf 12819243183) (lf 12819243183)) (lf 119860459299010) (lf 6778806339)) (node (node (lf 120407194837147) (lf 3195187) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 126458199326806) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107586579) (lf 136905372803301)) (node (node (lf 3422855203) (lf 3342687) (lf 3422855203) (lf 3422855203)) (lf 68723570860077) (lf 66526426865689) (lf 7449927759))) (node (node (node (lf 647215) (lf 141304224768221) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 16643981317) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 52232909938719)) (node (node (lf 87421443301523) (lf 3211535) (lf 87421443301523) (lf 87421443301523)) (node (lf 7583703081) (lf 117657945423896) (lf 7583703081) (lf 7583703081)) (lf 15906480331) (lf 1603340847750594628)) (node (node (lf 6241394717) (lf 3350935) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 131956831289446) (lf 8120639541) (lf 8120639541)) (lf 46734814781461) (lf 7315480619)) (node (node (lf 55528088969251) (lf 3441003) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913260) (lf 14564368537) (lf 1144046262788145326)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 3187075) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228358193) (lf 138003676373211)) (node (node (lf 1712273) (lf 141304358756543) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 14630469639) (lf 7315234853) (lf 7315234853)) (lf 14027382921) (lf 140202699579599)) (node (node (lf 88520954929301) (lf 3522847) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532083) (lf 116560312827956) (lf 1532083) (lf 1532083)) (lf 14027448519) (lf 1612349146651181094)) (node (node (lf 4228112411) (lf 3293515) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 1761367) (lf 68727060930637))) (node (node (node (lf 581639) (lf 2039929) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 57349) (lf 15503581351) (lf 15503581351)) (lf 13356277955) (lf 68725718605909)) (node (node (lf 1220629) (lf 17249050873) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 11274616849) (lf 3288719399) (lf 3288719399)) (lf 1044953874766004360) (lf 14564335777)) (node (node (lf 7969822190145161560200) (lf 3457321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464594523139899412) (lf 138550948364346) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712333) (lf 1071984270166769830)) (node (node (lf 1318945) (lf 3473751) (lf 1318945) (lf 1318945)) (lf 9224227824150620029082) (lf 122609976631447) (lf 1135037413527748780))) (node (node (node (lf 1679505) (lf 16980598971) (lf 1679505) (lf 1679505)) (node (lf 97318121824393) (lf 14227767301) (lf 97318121824393) (lf 97318121824393)) (lf 11953940561512599404548) (lf 139103053766813)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 16107044881) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 6913024035)) (node (node (lf 102815008776339) (lf 3391797) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819308695) (lf 139652339056726) (lf 12819308695) (lf 12819308695)) (lf 14295916691) (lf 136904835899561)) (node (node (lf 3422904355) (lf 3424613) (lf 3422904355) (lf 3422904355)) (lf 8389107757) (lf 136903762043093) (lf 69826438291535))) (node (node (node (lf 1695889) (lf 141304224522429) (lf 1695889) (lf 1695889)) (node (lf 3959775267) (lf 17046683653) (lf 3959775267) (lf 3959775267)) (lf 12027736546106338197510) (lf 69825364418591)) (node (node (lf 118208171548823) (lf 3326223) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 131951596797976) (lf 132503030833321) (lf 132503030833321)) (lf 15906480325) (lf 1603340847750348836)) (node (node (lf 85837127663781805736280084) (lf 3473729) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825541145) (lf 136355548954736) (lf 3825541145) (lf 3825541145)) (lf 51132995510293) (lf 1630363545496010794)) (node (node (lf 55528894308389) (lf 3342701) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 16711884953) (lf 1657386792662171728))))) (node (node (node (node (node (lf 286727) (lf 1657386792527724592) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 3457393) (lf 99517145063587) (lf 99517145063587)) (lf 8523341855) (lf 51133398278171)) (node (node (lf 1695903) (lf 1153060608667254972) (lf 1695903) (lf 1695903)) (node (lf 95669055742114) (lf 10201653272) (lf 95669055742114) (lf 95669055742114)) (lf 15503843527) (lf 14967070879)) (node (node (lf 7895918115861830975622) (lf 3277079) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (lf 5436465223) (lf 130307766132933)) (node (node (lf 10805813397) (lf 3195205) (lf 10805813397) (lf 10805813397)) (node (lf 12416622761) (lf 139654889193596) (lf 12416622761) (lf 12416622761)) (lf 119311307530389) (lf 8389533805))) (node (node (node (lf 73733) (lf 811091) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 3441021) (lf 56628003282983) (lf 56628003282983)) (lf 3825606689) (lf 138003676356811)) (node (node (lf 3422740499) (lf 1153061709118554302) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 15436144742) (lf 12684992683) (lf 12684992683)) (lf 15638077637) (lf 17248805085)) (node (node (lf 101715094462601) (lf 3195173) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 128108608643239)) (node (node (lf 10805829787) (lf 3244369) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 48934106488855) (lf 139104396091621))) (node (node (node (lf 9740061023700435124228) (lf 8120893496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339370061863) (lf 1187845) (lf 31339370061863) (lf 31339370061863)) (lf 14161600707) (lf 68725718556701)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 12483436602) (lf 7449468971) (lf 7449468971)) (lf 6107521091) (lf 1153043565163249824)) (node (node (lf 50029859659795) (lf 3309867) (lf 50029859659795) (lf 50029859659795)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (lf 6107603027) (lf 128108608659625)) (node (node (lf 10805829789) (lf 3440987) (lf 10805829789) (lf 10805829789)) (lf 4094124085) (lf 972895731106496662) (lf 7584210991))) (node (node (node (lf 1679517) (lf 2072701) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 14630821978) (lf 128104447385737) (lf 128104447385737)) (lf 125907840311491) (lf 16980353181)) (node (node (lf 7822122132367603810436) (lf 3178765) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 16912621692) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 15369789603)) (node (node (lf 981871590655615122) (lf 3178809) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954128022) (lf 138553095848026) (lf 104465954128022) (lf 104465954128022)) (lf 14698569875) (lf 16712016041)) (node (node (lf 12013854883) (lf 3408231) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 16711885015) (lf 140203907735759)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192074449) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 3391859) (lf 125906229436579) (lf 125906229436579)) (lf 12819325087) (lf 50033349713947)) (node (node (lf 139273) (lf 210015244632126) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 12080701492) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 17114587343)) (node (node (lf 48930482233367) (lf 3162395) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959840803) (lf 125355600674856) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 1062977070778040484)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (lf 16711622825) (lf 121510330671253) (lf 7315693645))) (node (node (node (lf 1122437) (lf 2056419) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 3359103) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969377509408) (lf 8191345281055680184474)) (node (node (lf 12013707411) (lf 141304359002361) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 16644104312) (lf 15906250925) (lf 15906250925)) (lf 15637979273) (lf 14967054497)) (node (node (lf 101715094446217) (lf 3162407) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834789) (lf 116560715481146) (lf 33538661834789) (lf 33538661834789)) (lf 8781650092566125297862) (lf 131407143526599)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 103366625961301253300994070) (lf 139104396091565))) (node (node (node (lf 368657) (lf 140754200363192) (lf 368657) (lf 368657)) (node (lf 10920688686960707141640) (lf 10201636888) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8338874188302428700867) (lf 14832853197)) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122169894) (lf 14362484822) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410416439491) (lf 1859683)) (node (node (lf 10404368998033204142098) (lf 3178801) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163571348) (lf 139652204838996) (lf 846777897163571348) (lf 846777897163571348)) (lf 5839151171) (lf 16712016103)) (node (node (lf 1335331) (lf 3277149) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 66526426882133) (lf 69826572574799))) (node (node (node (lf 385041) (lf 1711436585126035516) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 15436128358) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15369674949) (lf 1826911)) (node (node (lf 47830836387863) (lf 3293453) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288703017) (lf 98966247473176) (lf 3288703017) (lf 3288703017)) (lf 14027432139) (lf 1876069)) (node (node (lf 6241361947) (lf 3473723) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 48933972369477) (lf 7449976875)) (node (node (lf 8338730055520019054755) (lf 3539303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 16711885013) (lf 1144046262788341966)))) (node (node (node (node (lf 1204359) (lf 141303419314385) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 3539315) (lf 125906229502117) (lf 125906229502117)) (lf 17114325167) (lf 12765561280206010400794)) (node (node (lf 1187977) (lf 1720444884026638398) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 14228185172) (lf 3288703013) (lf 3288703013)) (lf 15637995717) (lf 122610245099679)) (node (node (lf 84626873552489231146975240) (lf 3490077) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550840499) (lf 138549740404776) (lf 12550840499) (lf 12550840499)) (lf 7449862223) (lf 1892455)) (node (node (lf 2214846491) (lf 3162443) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 972894631594852500) (lf 68727060930661))) (node (node (node (lf 73735) (lf 1859763) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 3473791) (lf 11745419427) (lf 11745419427)) (lf 5033730115) (lf 9224371956382669815962)) (node (node (lf 12013756563) (lf 17249067257) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 17046757502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044949476048404616) (lf 17248788697)) (node (node (lf 7969822190145161576596) (lf 3375401) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782372) (lf 126456320278586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1712335) (lf 1071984270166999238)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 119311441748167) (lf 1135039063399366828))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 12080685108) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 139103053766869)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 15302008932) (lf 16040468655) (lf 16040468655)) (lf 119860593516738) (lf 6778806307)) (node (node (lf 102814874558611) (lf 3227955) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308723) (lf 131955757547606) (lf 12819308723) (lf 12819308723)) (lf 14430150867) (lf 16175145189)) (node (node (lf 6644080675) (lf 3514795) (lf 6644080675) (lf 6644080675)) (lf 4094074925) (lf 1549304248486510616) (lf 7449927727))) (node (node (node (lf 9961593105864873607174) (lf 139105067180221) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 16644087928) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 10268893331) (lf 3244303) (lf 10268893331) (lf 10268893331)) (node (lf 91882494582086001678942224) (lf 119856968712216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432133) (lf 1603340847750594596)) (node (node (lf 4093878293) (lf 3375425) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 136354877866086) (lf 31339638497305) (lf 31339638497305)) (lf 51133264076869) (lf 7449894955)) (node (node (lf 55528894275619) (lf 3457387) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913244) (lf 136903762026649) (lf 1144045712428351662)))) (node (node (node (node (lf 1597587) (lf 8892402629997261095088) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 3219847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228325425) (lf 122610379350171)) (node (node (lf 1204243) (lf 140204578824415) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 14630838362) (lf 7315365933) (lf 7315365933)) (lf 15638143175) (lf 140202699579551)) (node (node (lf 101715094462613) (lf 3178785) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466531) (lf 117659824472116) (lf 1466531) (lf 1466531)) (lf 14966989007) (lf 1612345298024710182)) (node (node (lf 6375596059) (lf 3342667) (lf 6375596059) (lf 6375596059)) (lf 33539064487979) (lf 52232775721043) (lf 68727060930605))) (node (node (node (lf 1122439) (lf 991320) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 1105925) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624713411) (lf 51133398294557)) (node (node (lf 29138736029715) (lf 17249050865) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 11275477032) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 17248755873)) (node (node (lf 1269787) (lf 3522857) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608667668) (lf 139650460008506) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16174948557) (lf 1071983720075411622)) (node (node (lf 2214846493) (lf 3490135) (lf 2214846493) (lf 2214846493)) (lf 9224227824150619963546) (lf 118211661586583) (lf 1957999))) (node (node (node (lf 1286277) (lf 17114816731) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 14228168788) (lf 128105521160359) (lf 128105521160359)) (lf 13758931139) (lf 14832804045)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 16107315312) (lf 12819226791) (lf 12819226791)) (lf 6241755211) (lf 811075)) (node (node (lf 120407194820755) (lf 3424565) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416508055) (lf 125358956118106) (lf 12416508055) (lf 12416508055)) (lf 14698602707) (lf 15638241449)) (node (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (lf 8389107741) (lf 119311441764505) (lf 69826438291503))) (node (node (node (lf 1302663) (lf 1153060609606910172) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 17046741118) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13893165251) (lf 12913148743045081579550)) (node (node (lf 14429659287) (lf 3227925) (lf 14429659287) (lf 14429659287)) (node (lf 797232803100295312) (lf 136349643374616) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906611405) (lf 130307766132963)) (node (node (lf 10805813403) (lf 3522881) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 138554572243056) (lf 8120639529) (lf 8120639529)) (lf 12544200349672429731908) (lf 1630362445313294378)) (node (node (lf 55528894341157) (lf 3285391) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 16711884953) (lf 1657386792662171696))))) (node (node (node (node (node (lf 286739) (lf 141303419363565) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 3482023) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 52232909905995)) (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 102266259734699) (lf 11274616839) (lf 102266259734699) (lf 102266259734699)) (lf 15503909063) (lf 14967038159)) (node (node (lf 1253401) (lf 3408153) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 116559507521576) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 130307766132901)) (node (node (lf 12684894365) (lf 3227973) (lf 12684894365) (lf 12684894365)) (lf 12416622745) (lf 121510330785989) (lf 7584194637))) (node (node (node (lf 172037) (lf 811059) (lf 172037) (lf 172037)) (node (lf 10846892702916925472774) (lf 3473789) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1441185969646010416) (lf 122610245001371)) (node (node (lf 3422773267) (lf 1153061709118423230) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 16107044871) (lf 15906218155) (lf 15906218155)) (lf 14027366537) (lf 14967087265)) (node (node (lf 119309428007063) (lf 3227941) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538930286643) (lf 136351522422836) (lf 33538930286643) (lf 33538930286643)) (lf 14966972615) (lf 131407277777095)) (node (node (lf 10805829783) (lf 3342673) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 52232641470535) (lf 132507057823949))) (node (node (node (lf 11342651529) (lf 141303956185305) (lf 11342651529) (lf 11342651529)) (node (lf 26940786647049) (lf 1089553) (lf 26940786647049) (lf 26940786647049)) (lf 15235342531) (lf 12839352759550854397980)) (node (node (lf 46732801155093) (lf 3195139) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 14227767313) (lf 4228243495) (lf 4228243495)) (lf 12175256455500821782594) (lf 1153043565163184288)) (node (node (lf 50031738740763) (lf 3326251) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (lf 5704933443) (lf 136905372803303)) (node (node (lf 10805829785) (lf 3473755) (lf 10805829785) (lf 10805829785)) (lf 4094124077) (lf 999917878962077846) (lf 69826572574823))) (node (node (node (lf 1679533) (lf 208915598770268) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 15301640197) (lf 101716705222793) (lf 101716705222793)) (lf 125908377182403) (lf 139103053717709)) (node (node (lf 7822230220957683957892) (lf 3195149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 17046683665) (lf 3288719401) (lf 3288719401)) (lf 6241755205) (lf 15504007363)) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 101167016493206) (lf 139652607492186) (lf 101167016493206) (lf 101167016493206)) (lf 8043744303020015894674) (lf 9150666052579048063144)) (node (node (lf 15235080355) (lf 3424615) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 14564384921) (lf 140203907735727)))) (node (node (node (node (lf 1204357) (lf 141303419363537) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 3424627) (lf 99517413531813) (lf 99517413531813)) (lf 17114325179) (lf 12765570287955625001034)) (node (node (lf 270353) (lf 210015244501054) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 12482723847) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 17114587295)) (node (node (lf 48932092846103) (lf 3195163) (lf 48932092846103) (lf 48932092846103)) (node (lf 3959840787) (lf 126455112319016) (lf 3959840787) (lf 3959840787)) (lf 7449731147) (lf 1044961022799544484)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (lf 16711622809) (lf 990910679573217476) (lf 7315693613))) (node (node (node (lf 1220741) (lf 2056403) (lf 1220741) (lf 1220741)) (node (lf 11745435815) (lf 3383707) (lf 11745435815) (lf 11745435815)) (lf 1441184869865881632) (lf 9224371956933029675162)) (node (node (lf 14161191059) (lf 141304359002353) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 16912449543) (lf 12684992677) (lf 12684992677)) (lf 15638143185) (lf 17248805073)) (node (node (lf 101715631349897) (lf 3211559) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661834773) (lf 117660227125306) (lf 33538661834773) (lf 33538661834773)) (lf 1712209) (lf 131407143526567)) (node (node (lf 12819095707) (lf 3473749) (lf 12819095707) (lf 12819095707)) (lf 138001528627387) (lf 12617996333166656897046) (lf 139104127590605))) (node (node (node (lf 630801) (lf 140754200232120) (lf 630801) (lf 630801)) (node (lf 10920724715757726105608) (lf 11274616837) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1613893) (lf 16980353243)) (node (node (lf 86321931657363) (lf 3260675) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 14630469649) (lf 11879702699) (lf 11879702699)) (lf 113263389532354) (lf 6913040483)) (node (node (lf 87421711769747) (lf 3244337) (lf 87421711769747) (lf 87421711769747)) (node (lf 828761849185206420) (lf 119861129461846) (lf 828761849185206420) (lf 828761849185206420)) (lf 5839151123) (lf 136904835915945)) (node (node (lf 2617548835) (lf 3342685) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 48934106603545) (lf 69826572574767))) (node (node (node (lf 647185) (lf 1711436585126035516) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 16107044869) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 52232909938767)) (node (node (lf 10256524826167014998022) (lf 3326221) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695672361) (lf 102264782405656) (lf 62125695672361) (lf 62125695672361)) (lf 13758980293) (lf 59930162520101)) (node (node (lf 2214830101) (lf 3506491) (lf 2214830101) (lf 2214830101)) (node (lf 3825639465) (lf 138553766936676) (lf 3825639465) (lf 3825639465)) (lf 48933972369429) (lf 7315677259)) (node (node (lf 1351717) (lf 3359083) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 14564368537) (lf 1144046262788341934)))) (node (node (node (node (lf 1335431) (lf 141303419314353) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 3252619) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325151) (lf 12765570287405265141786)) (node (node (lf 1319057) (lf 141304358985919) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 14362001415) (lf 7315267629) (lf 7315267629)) (lf 13356277897) (lf 140202699612367)) (node (node (lf 84628054252200188107210772) (lf 3522845) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12148170915) (lf 139649252048936) (lf 12148170915) (lf 12148170915)) (lf 100949364644900102929465414) (lf 61029808136231)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 990909030104334484) (lf 62129722662989))) (node (node (node (lf 188423) (lf 1728691) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 3506559) (lf 127005338427555) (lf 127005338427555)) (lf 5033746499) (lf 1810525)) (node (node (lf 14161240211) (lf 17249067249) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 10200743953) (lf 1433647) (lf 1433647)) (lf 1044953874094915720) (lf 17248788689)) (node (node (lf 7969822186296669536392) (lf 3408169) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608782356) (lf 131953878499386) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16174948559) (lf 1071984270166999206)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (lf 7010609527555859234970) (lf 119311441748119) (lf 1080994217999302828))) (node (node (node (lf 1286289) (lf 17114833147) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 12482723845) (lf 92919941079177) (lf 92919941079177)) (lf 55531042086981) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 15435874321) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 843875)) (node (node (lf 120407060603027) (lf 3277107) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416606359) (lf 136353804124246) (lf 12416606359) (lf 12416606359)) (lf 14698586323) (lf 132506789388457)) (node (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (lf 4094074909) (lf 14564384981) (lf 8523735119))) (node (node (node (lf 1302673) (lf 141304224653533) (lf 1302673) (lf 1302673)) (node (lf 3959791659) (lf 16912449541) (lf 3959791659) (lf 3959791659)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 118207768879251) (lf 3260687) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 125354526933016) (lf 132503030849709) (lf 132503030849709)) (lf 15906513101) (lf 1603336999258325028)) (node (node (lf 6241361941) (lf 3408193) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119913) (lf 138553901154406) (lf 66524279119913) (lf 66524279119913)) (lf 51133264076821) (lf 1630363545496207434)) (node (node (lf 29140078370853) (lf 3506539) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429847708) (lf 2040025) (lf 1974385)))) (node (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 3375485) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228259873) (lf 121510733439131)) (node (node (lf 1812111379) (lf 140204578824383) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307651620) (lf 15301640199) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564253833) (lf 9371950412022486253726)) (node (node (lf 88520954929289) (lf 3211553) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 119858847760436) (lf 1466515) (lf 1466515)) (lf 16040730831) (lf 1612349146650951718)) (node (node (lf 4228112407) (lf 3408207) (lf 4228112407) (lf 4228112407)) (lf 34638576115755) (lf 48934106587207) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 991288) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 1089543) (lf 1384489) (lf 1384489)) (lf 14161584323) (lf 68725718605901)) (node (node (lf 46730922074131) (lf 17249018097) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 12080021521) (lf 7449485359) (lf 7449485359)) (lf 6107537483) (lf 17248690337)) (node (node (lf 32437673631771) (lf 3162411) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447603) (lf 117661971955796) (lf 103916265447603) (lf 103916265447603)) (lf 1974481) (lf 132506789404901)) (node (node (lf 2214846489) (lf 3178841) (lf 2214846489) (lf 2214846489)) (lf 9224218816401005428890) (lf 122609976533143) (lf 7584211047))) (node (node (node (lf 1417349) (lf 17114816699) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 14362001413) (lf 128104984289445) (lf 128104984289445)) (lf 14295802051) (lf 16980353237)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 16643981329) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 811043)) (node (node (lf 120409073901723) (lf 3473717) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819259543) (lf 126458467762266) (lf 12819259543) (lf 12819259543)) (lf 14430134467) (lf 16712081641)) (node (node (lf 11476967587) (lf 3506533) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 1777879) (lf 140203907735783))) (node (node (node (lf 1433735) (lf 1153060609606910140) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 1187847) (lf 102816082665643) (lf 102816082665643)) (lf 14430036163) (lf 14967070935)) (node (node (lf 10671546515) (lf 3277077) (lf 10671546515) (lf 10671546515)) (node (lf 1080961229026328720) (lf 138548666662936) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8707854109071898132676) (lf 128108474425541)) (node (node (lf 10537361557) (lf 3547567) (lf 10537361557) (lf 10537361557)) (node (lf 8120639513) (lf 139654083887216) (lf 8120639513) (lf 8120639513)) (lf 12544200349672429731860) (lf 1630363544824922154)) (node (node (lf 88253503491431971867082756) (lf 3375473) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 1794139) (lf 13577312605488510795824))))))
set_option maxRecDepth 524288 in
private def p2476414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157464d400194be03a400085e5148a28f4011837106f6294c5278c5f17f608bc1158b930b8a170c29381b70111000652f85e51962297c2f28ca5021e067c1fd8a5f01d2290c0008a3b0802100c52b80f10636317c1b2890306d6294c1c688cd0442293c47a8ccf00ea23842808ccd145a33446258a6a821f297c2f28ca514be0434074810f14b6168c64889a897ff0e2442845a38056009c5ff410f94be03a42aa8be70b8a19b42aa802b0052121c535888f145a23844eb88bb117e1a9453b8a6f0b1e11b453386cf0f2a1be2086c10d0b46043a644c1610781305e3d38068821f305c539810f107d24f646f893c982f043c60b8c8899a31f6c4454c4b948a28f4011823b0472312a49cca19127132ce60f89d69913172c6584c1794be043c08680e9000228ec644819f01e2240c46688f5194a0fec62f8a530b96290c51d8403080201d452b85010636305c1b28221071a293c66788e1145a3334659888a9897312c0444cb38f9a32ca666c66d0cea33342e14ccf8052009c012893512b2092420d833c9913333c6448a7a999f333c6688a5299ab0e34669c76510a1333e1898bfb0712172c1108a3d005200940118ccf149e093c49a893911c223645168979111e10a433683c30b860d2c0ee8b9299a322ec45f8a770ff229ba648c8e1145a3242667c5cb188133362ae8a62999700ac0148c1a999311b43854c978f56325a663cb9512b933165ca89ac99871f1c660c6cf0e3132fe367871c997b0db41bd8c39149d32ee53387950df532e636b871a996f17b46398a5a996b1b3c3e3871a996722fc5374c8b84661cda642c31b081e32122d1c0e90052009c2e585d10b46043c5398cb1117622fc45a8c8b14ee29bc53d83fb0802317c52b8a5306360f641b2833d071a256c52788d705e625dc2174cb1805600a4012884f10960e343af874d0eb2293c5378a6b14ce0bcc36782530dee326449b4c8b917622fc45a8a7714de29ec4478a2d11c225d4214842d07b20bcc6458a52995f1fa44514cad890e1cd2655c233186932a60148027004a046419e8c9d120d329e16e8088994b22d453d4bb3976628b2651c5e119430e244274c9f993a25da284c50911153276511895a97ff16045ff854114c6326e33f85c29933288c4ec4c978f5a01a264acc091119324e3af884a992331344478a6b0cda3122647c7d10e413236234858e921b286c4864c89991222d45394c8b9882293a644c5d3187a296a643c4870b89321642f83ba99071f5c446490f943a243a640c0290466084c5358a6718ff1e545f64c7798ee256263ec7d1111531ee2d58513111531e63e6888a98ef2384516888e98eb09245274c7187ce0eea3fcc029004e0f6419e895912b61fe44ae497b916a29ec45f8a6f005200946388c7314b617b44288765149e093c179893b084e236c4bd4c738056009c6304c71935226ac4d687f991c2235c46c8a2d12ee289444684270ff221a25e6c85b148a008c5e64c6f917631b61c48c6b8bee213a634c5f70d91319e29c881e98cb163c417887c98c711bc0344c618a86160262fc31307120d9262ec3cb10d5316e4158959145e282a62cc7591095315e231858e98ab1ec40344c538fbe2292628c48b0b91313e5118a20979300a40128389109e31341278bc914592ffe015802717fd313645f888d0f8e29ba625cb930d16170a624c4870b8d311e2f2884a988b1d946134c4390b218ba620c765184930fe3b2884a987b15542eb86890b8530de2ab8c36987712045d24c398eca213261bc64b0c5d258e46f8962986b0c4c1c28366986723744d84c318dee30be2c089dd140e26ba616c9b1185727544b04c29944626aa613c5e510a130961c9885098471bdc610cbb912bd307e5178a2c983b1a4c2e44c1b8d9e1bda5e6c881077e21fc33284fd179924c650b893098330e8c4b3c8e112cd305e18d836b148a28f4206840b0111305601480270671304e2438bfc98231d044254c0f8be2212a606c4770b56145438c4c0b9372302650c8a32980f121c39c4991942e2642602c7d11119300e2a5866f08ee16aa600c4730e312ffe2a2858097fb15542ec85c497f70c4c1c4836697f31d1c5fbc8bf10952fd623b86d70fa61c625f9c30707a20cd25f8ca2f13c52fbe27c806897db1b3c37a4beb916a17ec4274be981b2164a5e3c4f1178d2f9e2aa85db0b850ae615c827c97cb10d426d84c708b6265450d898297c71c3c38684fb0f5201a25eac52917a92f863f5852901112f7e36887830ef12f76368878b0eed2f6e368878b17421ddc5ecca1f17af28bc4f74bd585c202225e9c8b311452f463748020979f13cc5e6c2a700d12f2e4f18bc9945e24d25e3c4f310f92f1641b83b10c5d2f0e372883897831f9445788a293d3281c4f44b9b973600325dfc1ef0e212ef6209869d11552eee0b0862e9773236c4ee4bb78b5e15fc5dac9b5176723844d44bab801a07f45d54bb18cb201a2479c5e70b89239e47988c980aa23244734baf8f7e1c6a461c8c300192eb60068bab80aa230c50d88e4975301d42988ba791e2286c4d04ba5906a2e325d1c79517430f644344b9f890e17025cec47d099a11325cdc075118e28744794b9991e601d25cbc867172b23645124b938abe15840104b91845a1ce25c7c0fd0b892e3611987389717037c2ca4b8984261c3a5c3c46d0b1d) (q (ReplayFast.packedGroup 6 0xdfc55c80fd0bba04e26d0c7631579367e0f582849b3b35b441c4d7583f62fb246dc8db0d1235d26cdc31b0775366604d8099104221dc40e4d978ebe311a6cac7810de5364e56c8d91813602546c7c4870e9a179425c4d8b818e0ce26bacae911b62b2433686370d421a9433f8ad10a8a35d4570884f109636146508ac10eb2362a6c6c7651579362e6ab8ad915aa1b3c3e3809b012a0e3c55c80c7111628b451988e111b226a44f3858319f61c626c4ca331b0f28644f34d858e9a212a6bacd751b0735fc5604d818ba6210a6bfc373107d35d646d8ac90d4235d26bec0fd157135ee05d85829aeb025c04a8d751aee2ae46bcc0fd027135de2e98d389aeb0db41c388410ba62ae26b9c057149203f408080e49ae30c4c1dd4d6f878a0e92505c8e1141620aa6b6c01b003a1baa5e8c9b7144628325dac5ab176a15f25dbca8114921b9c5e848db95922b343508bb711b62b842e68d69108135ae22784b29ad3025c04a836d06fe04e455c48db8d4a236c42749dd878621aa46dcbb7159a2b243368637012e025402b8a490d4a328446d8ab90266039c00e884b0136025403d8a8100b629243ac84710e9a123c25948db99422b042a185cf018e352c4d489af11c2236c4da89dd071a2af44258d650b55359e0fd833c9acb35943a68ad89acb11cc04d80950eb212cc56a844f03f6306a128c2f304a133ee2278d62976f03a45648acd0cda18dc04b80950d4a33ec5608bb715c217346b280bb018e2ae4691813a976f2b2431b866d0d4a33ec56080e9159a150c6b38ab90b9e031c5db4d67812e025402b8a4901ea0e3c073813a99f7359c67d8ca115c133ee0748acd0a8617342d789b511c226a42be844f159a17346af801d01ea2ae404d809500f62a0425d84b3091e33ec4214d5f812e025403b8a811abe04126b3c0e9159a02ec6508ae10b9a35962a18bb69ac711cc2594d6180ee015c05b81649abf0e1c09d4d5d871e213a6adc2f30ff935663de881c9aaf1d7c56e4d558a8615f26a9c1e11071354604c8095071a33926a7c56502c535362d186f499ef172c41e8cf69a97150c2bf4d4984721cf26a3c2390e71351642c864f1101350e26786349a83215c457887e9a7f22f440f4d3d90ae22bc43e4d3b90ae21f269cc37f108534de375883892fb28e421488df91be25f269ac7f5104134ce3e887189a6333144374d2f87122b02696c85f114934ae5ca8d1a9a5309043fe4b95972a276a68fc3891a3d349e04c8095046609a2692c7d10e35348e1b688408a9b15344614d118bee2b846888abd0b9617e455c8d218702210a68fc31306953476368878d08ae1bca68dc78b10d134661c4834e9a2f216c1dc4d158da2344e3c186f2822f07040618116928f003449788c7943a231a473c8e700e923564a384c711aa2672688c1ef0b96343c04c80950eca0e341394d0f907a2b8226fc77f0ef2137c2634d0d8ec6208a685c0c3066d31860638c609a13088438d4d0786e6341618383c50669340e1838ac491cb239402a4d01903a2b7267fc543018e15fa67ec5cb107933ee3a88381157933e61fd83b899ef17dc5704c2f985e1bca462c5eb1591230e46288c299eb2884679c78b10cd33c61ec886a99df031c19b4ced84ee09ec308860f0286052426284bf175933ae2008890932b286c4ca43f5887a13bc23843f387ea018c1f94ce98aae18ba673c88110fe19a464b4ce5846609c2671c4f709ea1c2a670c55d0aaa19aa66fc7e3046e1cda66ec4fd00d219943dd4cdb89f211c266cc7e31041335e04b809b159a17843644ccf80b2016c04d87bb10452ec6370870e93df196c5d8460790de287c47089ef14161ddc303882a999b17e43644cbd890a1cd265dc373108132de17c88209953208c16a8818994b08a41374c9b84560d9a648c313069d320634384830b8d31d63c0870a98e708e41b34c4d8cbe312e2368598979b0abc0344bc9872a213a5c9c9d70f8e2384516889494870db44274a3d90ce28ee60f8a1e93b31d6442849b998420cf24d5cc0b0b5525ee50c89b892b728bc4da493b97e2275a485ca6b1996299a483c2130eae1c3247dc3cb11bb1e14434410d86f22102000c00114e60dfc08688408a13141c284442393a6046603a88d511f500060748001023204342118cbc8ff30f441d244238ff2108c62f8bfb07f60dec527823314d622d42f68a7b14b631345d98c728847108c3fcc37114a5168e659888a884731041bd8a4e823304340748001023232c401480270bda296c6368a5318e626bc4d888db11ba27744b0833d06720f0c1ec83c5060a209c53b8a5710b62914015802900462f3443f888103061e0427e80690df21ec453341198052009445d88bf116a29dc5378a7b02321fe45298c5f17f60c4c1c485a307f608842f68a5b12f631cc1e18423135626bc1a588d711b624dc4ee82491902293a3fcc029004e00941ec833d0ff2256c1fd8401083e235c52b893706360d941b5838d044231d22d1c8b514f622fc53788bb14ee00ac014802518be2fec1c4885107f608843b28a4f049e2f2449b8a6b11ae1d044ec8cba823322ec53b8027004a046448389091216235c46c88db135625e449d8a3b14a632dc2d14a3b87b232a2481c8e1145a23363e0888a8b4700a40128c5f17f60c4c1c483fb0442214421483c3049e0d2c12c8a4e821f) (ReplayFast.packedGroup 6 0x229a710c2ab07e1387e2aa85db0b2538660fd8e191ae938760d985c89c3718bc3188449099d23c650d88f09c33308419a4e17887a133a49dc71912761bca70ac02f0316325a5e8c82b17a216aa709c02f0066165a708ca051c1f2b8466b88730c96383646c8ac89c170bc44024e09860e0cd2703c0e90b6138164568de4940b350c5024e0385e620125cbc6f313b72e5c4ed4c69868e1c3a502cae50222026c04b8c6919ae281456c859b01360254540807b0c6e1ad445a88bf15d22b747018ad50d9e1e546fd886708e628942598a19089e276c3794e038eb212ec25c8461091d380618d836a90ef17c443b4dff90ce33142be49ad943226b2502c74d0bee212c45f8a049beb21845ec4a059a862b9456e87850c6e219c45a8a2715d2281c3e08a051aa2356c55e4dad9432276a6b9c9bd13aa28dc4454cd790e6193c66b49099432242266bcacd1bea2b84439855d022218dc32585e119ae2b242e185c11b5a22fc45a81011ae62ae456e8ae908e62b9402c80571bfe2b041c48313069a0d3c42883f710c220e45db84470e0207843754dff87b2031c1b88cf1144a28644ae89e7066e0c141838ac510c233d441c4dfd8ea621426fdc795198637144334df59bea2b326f4c5d91bd137d6088809b012e37d4439864b1592157408886b50b8603f46fccd77157137de3258ac89b3f01e402c8d9e9beb177c3644df3863e058a6f8c6e11bdf0c4c41c4cf58d9a2edc67a8ad89bbf0fec4464d438c9e21ca67bc01d0162350a439c1110136025c04a805700b633dc4398ac90cd6377c57088d9159a35dc41f8ab906da35a46b9813a90e7197c4394dd18b561c646dcc9e913753026415888b1812283a6d1cabd0eca12e26c9cd891115240e3a6885090e721cc56a8cf715a2044404d80970c6e2b943648d9306da357c56e879510ce289450c89e71b462b8445a890315d22b342aa85c110a211cc6618ad90e9e2af41bd836f157237445604da39b2636e46d18acc9b7333dc04b8d9306da025441e85d1157204ec06f83731581357e45f8ae106e6368c6af4d938222026c67b80970d922b4443986371b262b346dc890395ca2b5445f88b515ba2ba43ca86711205364e2aa8111013633dc04b86c915ca21cc56a8637107e2b8445f88b515ba2ba42e0879508e6219c5128a1913ce330c6c94d61845a1cda67ac7c70e3121ee5118cf490e733dc088809b012e015c02d88730cd61b246b0887b15d222d46f5cae11b4620fa6f4c555173d37763de888c9bb30fec1b14dd58e821cda516ca2f145a36663e0888c9ac3044404d8cf7012e015c02d88730d9219ac43d8ae9116a2b8441f83731abd21ee67b887300b6015c33581110136025c36488871baa1d643aa88c090ef1d646ea487390ee21cc56e87551b3121ce6f4887310f637745708cf715a2044431b8dd915d2197c56488d90a8a2b346b08deb0eba2af46f6c37d107d37ae04d8097012a12e425d8487089e2b643e3883d0ba62ae44468a33143226b42c1883f01760db409d4d6187f601dc02b8401158a0c6c1dd81651ac202c42e14de999ee04446f3c09b012e1b226eec7591bb9379642b88a29bc728d44018de1940e28126efc8bb0d91377667b8dd79176212a6eac46d0136025425d487799ee375443b8ae100f201ec3f987f1115a304243bcdd51bba33dc088809b012e375c43b86c89bbb01e403d86e10fe1375e67b8ad10136025431b8dd715b237645748ddd159215146ed844f0e8612e42398487159a17343388bb49bbb1d0c6644ddb8e861c2a6ecccf7012e026c0888dd89abf357c5604dd991621b226ebc07b1baa01e438a87f09bab1e9404d80991baa1cfc45e88229bab1e9404d809900f201ec3fa88af1b05374e2aa85c098571b8410987450e1d26c64d88c2b066d371e200888c9b5f1e0c6b24dab8036007c2b34d838eaa208a688c7831a22359636886f491eb23d403a4d418e7e1c2a667c7a51a812f6618d8838936b2f643bc48e18902113246dcacd11b3173441e48d7803a05846a141118d4a04446c18ae111b617b465041119b8e36ac03b805900ae2b041fc8111158a321418d840f0c3a059400d885f00f201642d6c285077104466d58ae507b2360c57088db199e2b746d78acd0cda18dc62e8307143e288451288e111ae23644da897712ba276c2f6864b0d4a212c4278ad106da0e3c1c6854b066e2ae455e82f31aca10bc08881090b59374604b80950be20e546dd4dcf83de1bd26e6c7850ff9372e1e8886a9b07360c6d788db0d4220fc6afc37f1ad22ae407a80df1abd333e3528cce9b93235c5108cf0999f36ac46d8ccf15c236863af8c0e999f02646d08ccf0136025423684bb0b9617cc420837f1571368641f837d1b41371e6d788db00f601dc325869e9b8b2fc450f4dc3945a370651789fe9207219c4818a1e9b7f1e1456e4dbb81be04ea6d7c8db1b5e2b846d18dba9b7b28ec4354dbb9b5e36e641f8ae09b6f28ec4454db5919a36ce51688e1143e36c63c288669b5f236c2ed8daf0d4a213a6d7c8db0bb61a245748dab15ca19b431b8389071a2b0455e83d910d6287c51288e111b228b44ed888b0f7a233456e88bf013602644258747103e1d4c56c87811aea2b526d6c097012a03f41c781389b57197c46d4da98f7e1b5c38c4da78f7e1c626d2c13d0c21368e04b809506da))) (q (ReplayFast.packedGroup 6 0x111c2e24edb88de1c4276cc2db05be07b276bc2370e793b5668d8b6c9da71d2439a4ed1808600fc2e24ecf8a461352766c527091d349636b8d249d8b3b14765c78b16e13b263df87769d8f06c40b14ec598e22dc2761c6d10f161bca73fcb710796346a6a8c9bd18e31b443794ab58f0a1e2c5b54ab1806200bc1a74aad862e20e2554c1b502092a9623484b295431b9c39a4a9d862e20e40f0834a953316540c6858e952b04041b24a2f80360c645174a9187a21e545248a8d998e21a2544c06502c52a16018802f06a52a0602180410e7929e64ea81e306c5285e0ef8a1694cb0e3c5764a4983f62fca520c38f15ed28be06c8a23869e0d341578218943b17c44814a1b860e0dbc0fd8334943317c44ec4a178546085a50ac1f917d9235e43088d6804329c40104a0d94c22832503ca5d140d27f653c89fc93ab29d44ea49d194fa27424e4ca551391270e52689c2938329b44e049bd94d226f24cfca51133d266e52c899a932f29944cb4a1390b631c2044ca49011125ce5248972807b00b401e4a11806239fa507c2cf1aa101260168048804b023401a80248113290404440198032022200bc0170111005600a808880432aa40104a0d95320082503ca95004127f6558802093ab2ab401049d1956a00824e4ca8d0041270e542802093832a9401049bd954200824cfca890041266e5488020932f2a7401049739502008203fc07f004101f603e80208087010c01040418082008201ec03d004102060408020807f00fc010405592e60152006c973001924ae4b9892a80eb274403a48d193a223424c0c9d1133523ae4fe88ea91a727f446948cf93fa233a47cca1711f1232e50b88ca924f285c49348fd942e23f248bca1d122d25fe50e8996928328744a04925943a249248aca1b122924fe50d893e925b286c49649019436240248dca19123525c65118a0c8873288c21c49699446270a4abca2312d1255651789c0834725fc0d1417b92fe05ea4a9c97f12e123de4ea88f691df2754477495193aa27224a5c9d513790b3650382cc853f281c14f482b942a20aa4a4ca131055246e507882a923328444154517933e145a21cc98108710c464ab8310922f254c188491592a20c4247cc95506210b364a582cc853f252414f41a39236068a47bc919034505ee48b817a91df24540bd407591f201d2475c8f700e90156477805491d323a402a48d391d60152006c8d300192346468800c919f233c00648cb9196003249dc6cf1275367605a8d9c99ef159467b4ebf86f2360246bc56511ad045e1b88116991f1b5c6474e4d90b62202429c39710a538fe0218e3e9c8b1d0c7224cdf863a3932638c31518e12f963748cde97c3010c5f042f581220bd20e1c08f0385033601380cc83ff00a40ff420180520802078c03701e103be01b80ee844f00e41134479807611e223dc03b08f5116e015845a978300ac5f2445980561162298c0930a61011642b8bc0804b009402240cb804e032a5e2c8311789309e3ac8c269cff0a8c73f4d5181323afa66dc74f1aa12ef60198cda891f010c247430390be2ef2071c02f01c5039601780e481cf00bc07342fd81320bf2180c09906010ae604c83028397025c0e54049807a0122146c28d05712f560218bd4820b00fc08242ff81320bfa10fc031043d08f6020823c88e300cc238421d8062087210cc0310431086e018821a842f00c410b4e81805e3a0270bc4ef1c2d38be7188e2e87eb00cc1fa4ec18eb6214275fc2a105fd3af618d8e4e9d77019c1fc4eb9891a1cf275bcdc311193ad6295851d10413ace40d851f10453ac602384b89d5f14a43f949f5940e27d2756c4870bbe12c2755c66d0d853aa62ef85c09d4f011c09d4ea58e1a11ac3dc4ea3866a257650c895c9d43152c4d54e9f8ce22d024f8ca2313e13a76230844c9d3711ac3894e9983620eea74bc54b167d23c647880749d2b0a9c1424e938d12229a748c177066d3a3e0ef83b891db01544e888ec9d1b19c42a585aa9d1706343614e89906e0eea743c3c31cad395672a87fa918f231c006498993a22622742cb451d071f445a64987942e261a4c2ca1d1309214e3b285fd10a53a06055817f01cd39fe0ef821c9cfb0b5c1424e7b85460a120f2c1e503c60ee22d6c82d106a1b942d64e79844209aa73bc047097539d63c288cd1ce728ec4344a218786288c51088689ce30a8c1dc4e6f8f7a22aa736c82f0b852e9e5d380749cd711843854e6988fe1702732c6f50ffa1c6c0f78e649ccf1a4c4554e6585ca08841344e638aba20e2730c27517bd397e29784b29cbb1d6c4264e5b8f2a395a6e0c7fb13c737044f14e598a962d0272bc7fd1cab21a4729cc4f14013946235870a982f28cc44547b58f52305a3d9c7b300ce1ed26cec0b71b39263650d898c9c9f08cc1b14e4d84720daa725c06500c61eda724c5570caa22046748e478c560acc0c08bc700d139163708e43890a1ce26a3c67b111d32563748d4693cf32544f34e4185e610042134e3f881a2f5271ec2db050919a6334866700d138ee331866500d138e6032806707e138de0db84189c6b22cc4254e33869e0d2c0c580e49c6321744308b3c9c5f2d9c42f8b30941b28344154e2d840e1c32653c041194d38062078e009c571f9c20888a49c530be43f388209c4f00bc01985949c4b1d4c3894e23882e) (q (ReplayFast.packedGroup 6 0x35745754eeb9176197c2cc86cb094a212a3bacf231dd61dd47f08b7c8eeb3f843ba4f179176197c8118be71e2e046c3624f179176197c8118be70d8a02a40c280e28eeb0c1c5538a6f15b60f143ba85fb0bda178457d8b4716aa3fc4338890e8eeb0f1420088bb0cda0c1c1cd903f16c219c45aa8f1712b2259c60f83a3074a2234304877514153c5e45d884b06de0f141838a1b16d63c5c5a38ff11e822bea81fc64f10b21b1443e8881207b061c812c2b307e119f62ab864b0b25108e211867ca03b0f0c7044eeb9e463bac80e8b7c9dd73bac80ec36f20393c5e32f85551e2d3bae45d830708020f141b78eeb111e2dac5198a3912ba361c46f8e09066e109c120903d0bf617b4812503d90961d0481dcd2516e53c8e7918b1320733b9c41f5037934214c281ac68b0d0e3d4a819cd15206332cc466502f97722462816cde10ff540ae0498091100540a604b809b19ae1b1a6f3c7cf111931563d78c54822304446f35027805e00cc52e865f0b31044604b809b02221b2a812cafb018e2d1a811c65f204315542c94f2386de3c8a6d7c1fb1b5d407e2988055134d3e1630b860f0292050c31c8bac879f0c1c1e78f84a03b100480e8f0d111d3c8e80c84010f82223451c88df107e3c8a80ec3c51e41406e2aa8b86a03340445bd4c4d8bd6313280bc0c70b0140562f5864b0aae2e1a809c5df173d3c8e1e28f22a0230ddc41f4fc3863a3f0a807c79d10d134a665a87951a522fb2806c29b10d1402e18783a4a0131b6c111871a85df0bbc803c7890ff940163e88b229e131d0c784500387fa0ffc5cd50018dba232a7ffc46d1ffb15542ec858e9f93155c32a85929f4b3f240e14603860e18dc3018e1f074a02ec7d24ffb92ba0cda7fcc53110013fde2fe89d89ceb0f4473a4ff59b320f445188c4f11b93fce3ac870c998f331c6e54ff186ea33ba7f7c75f10a13fb64bd85b29fd70f4446e4fe98bd221427f3c5430b553f963a68cac9fc703fc1b24fe188020f141b782f3084e28b44ba4fdf931e11e2481c5fd12053f762008d989fb717945cf4fd988023c2e1e28f0a9faf3b1c3194fd58be22e1a7e5cfcb0c553f4e2b28fd1863e20e27e7c73f0dc21e943864fcd8da22db27dcc6e11f713f2e0d886329f9323ac4904fc79c2e18ca7e2c23b0e793f0e11a83629f8305fc05580e29f7f05fc05581631f7b10f42778085099d3a461838e909f771f045b04fb98e8632b2748c3cf1d213ede27588c89f6b1f045a34d0b860e0f3c68543d38aba3cc2149c3d310d20a4c1d14fb38f4228527d8c7550e193ebe56080150032005c4e44fad8f162c82772cee5143d3eae2368bb09f5328ec4474fa78ee225c260cc30707a2372c43484eb18323e8c0b68177074a3e9619b895d12d53e8e32388d313993e8600b899e9f3f23a44938d1b04013e7600b89d498330c1c60c4f9b972a21a27ccc7d711e13e5e2ed85f515e53e5623687129f2711b42ca4f9181fa04da7c7ce09079a3e360f88bac9f17119c2c74f898eb21c3a60cc3cd052630644ac4f8787461db44464f8581920cea7c1c9e9123131ee33c8c7a935719e44d58cd088a323c42288b989f032164440887f0f6227ba7bfc749195911464728451118d274e36a86d3118d243e1b783c508020c1c4ac8961193a259c60f8c3312ee0e941d1888d111e10a4213819d058a14540b482ed11e22e6408c891d11ca243c4e981c3029a19f406385cf0a9e352c27385809efb151c2a488c69ef7113c3874f798aba17a47984f778a862d6a7baca0b13ae1bd27b9c31d063e27427b8c0fd190f179c6434f6f8fa22dd27b6c7c116f53dae046809104a50b2615f82c9049511462a384510af93da607e85e70b853d9e2f28d849ecb08846924f6391963d862a38f5f8dba246a7aec5210886133a7adc5430b5d3d662a1891a9eaf0c1c1e78f5581920cda7a9c019002a01027a8c46d0b2d3d3e370873f0e193d363e38dc69c8f2164440887d1c8e18ba7a5c5231c2d392642c8655110221f415985571c2639247a4818b00d22f1c31980ab1d8d3d262ab86550be2164a7a3c95314713d1622785809e870ddc1e6c307079915ce19c88250ae61bda7a0c5e91ab93cfe2398cc29e7b077c3884f3b8a8e15244614f399e5e25c479bc55311953cd656b8aa311cd3cce3df8d5a8bbb15542ee8f3181fa170a797c6dd0aa225c2796c22504462e6a795c3c5066d3ca677388409e4f1c3c38582b1042d3c963d288189e472c4c7858b7a9e430bcc2134f179e2e164a78fc0fd06c90f361e681f706693c762a98551028e2e6a78dc2f310053c664ca88e49e2f163c05d8705066e0f0c4424f1591162334789c7d116e53c464b589c519da0e8a787c44f03de2ec2786c8df1471303e3ac8c0e9e170bcc1b7842698131b5c3e88c089e131b846644f078812101c4734f05906a0d9214fc1f9078e0bb413b829e9e0717d46ae4f0182922eb277fc5f11b092b465688019002a005c4cb4efd8dae2da2778c3070da23bc277dc30712e13be64aa8bd719da1de277bcee902950a7e3c7829e9deb25c45184ef3860e3bc641589631435264e01d850b08f600344c94eef88ae15f2776c6d712e1266646589989dd7100463b8a1a9dd3243c5cc4ee786fa0dcc5814ee5983e3b8e200888e94370f1450d4ee18d361a7400c4edf8a3a149c25c4edd9da2) (ReplayFast.packedGroup 6 0x42ce3f387e50111311e3b28a84867f0cfc85943578da61b54461433f801e0044009835713fa22ec19f4a8580be00b4018826f04e60b4417f433f950a0cfc62350a58c6e22027c4c397109d0cfe007801100260d5c4fe8a85106217943ac87650e9a213c534899f138207ec7c489e11aea1e0419f887e9f130db454290a514ba0c144b18f8906710d5e18280130022003c1ab90b90eb21d943a6875f14d2267c4e080210f2a0f6470c50c18026004400788b5117e29f401085a70f2a2e845368a250e9e42fe83e899ea1771f1c72b50b9950a17941b68a8506e229347c8c02f005a3e4285ad0b500410d5e5428033005a179425d884b06ae21427c4c0c721710d5e542883706ae1abc2e14a859f1229a4542904714e131ae3af90c2908f1b1c42386c2950b004400780130626272485f8a5d2176270c0638c6b13fa2a14182879521822a365468336a18717dc42550c1801e004c0088c6b13fa0c4c4e483d10636266a85dc38f0bf6004400780130626272463589fd109e2fac42888bf14fa008418d8a5921761dd285fc837217b17b47134a8598d6017c02e836d217a295418a83f7150942f61b6800f0022004c63589fd06e229345f585fb14fa213c42888bf00420dbc52890bb8eb61d3c53490b58b4e2702635c8bb18d620c445d90b5067e2202853c1fb05e641c44bc8426867f0cfc02f805d214d42d645d8a610026004400786370cbe297485b8f8914d217dc6c289c1216a173c85cc38f149942d636780130022003c1c790b5138542de45d8c6aa16b150c1828949186633fc859c31314a942c604287f09b83370438c50af8f2a0082856c45708aa2eb27c4c835006600c47c450ab9416287a854c5230c65429e18d83f0a14b20dc2ed8e268d5b072c35681a9114d428e3d083db10e140862eb9020a14307f46b2509f81be0d326dcc5b11b721c7284ec75f0975426e222851b091d426623a84771735425e1f683ef00d12fbe43f887d07da0fbc5f74bcd90fe21f4386818f179942561f483eb0cd201a427d887c9c93392432a888110fa0fa41f584fb00d1405e2a185cf202d424e48d9091944a21a2847c5430b9e031c4d88580a11b14fc25c508b8876123a844c5cf19fd421e15383bea10b0eec15283c0a1070b040eb827ca10335c41df82d91d2941fe109870ca0fb0f641b781fb20e141ee36887c10de641e66ad907799322802817c6d1205e36ba83ac3dd038210ba839c86910ce0f741ed84e3203d41c66d6895d0dea41be4138334a0db33ac6e18d5a9dd7197c43e888105663bac03484f720d71b0436581ab03953bae0c3818b1dd541a61c48bfb06c602a42068104a0cf217c20783b8a0c3136c22c4dfba05e1bca6ecc6d50612246a5d5c1f5175534a64468ccb844237624f1c3df0f4221a24c2c6d5061225c22d3c7950d9e1f1c69485a70e3224ec6fd89e51b0e00ac2738c99189e280c5f6886920561fec0bc829900aa14244d385308b4f1f1c694888d13c60fec44586cf0f2a00ec2889061140628046d68d87189e2fb43798ccb196a219c43484330442139c0bc829920ae26144c784790b42169c833498589ce08840e783fb130a231c22c85490aea419e41e891b15be0c141968abf20cb0e241b150578076415a830c7c71a52222c288803b111a278c0d086cf0f2a40ac3fd88f1134241843798bb9144e219c831c4e30a614186288905f89c214c2694c7c70d9e1e545198a31146a36b46c38c4f1bc22fb43798ccb196a34a4433886920560a640e784e702f223b44948ba103fd415e464905693c71f1c3ca82c7057a32d44f187fca0bb0f4431d8c2d866e30b42bf505b8d3641663f488aaa0af14440d08b98a0ab08cc1c6826ea0a702f4185833698c7164c2ca818f18c52ebe36b8baea0a311a47fe504f802e006401f504d8bf217ac578504b8cea3342824c02f00661662823c5f7192722fc64950459842306a821c749103140fe33a888aa03319c45a84ff58a7e1b2a7b1c66d1ec53f862a286109f0f02a40714f638a7e1b0279cc82f117a22023bac775058a3ce45884f5f83aa0802162c7751fc20b1479cc4011fe939d60b68fa28c071e1472b42c59cea2a9c5378adb0802180c2fd85ed15f62d1c1ba82c48c072b6c5378aa70c060dbc162c3d1060e3ce45128a1f12ba259c60f8bf3066e0e8c1d2888d190607c4060819d058a3d8c47a4f3987a2372c43486430c8a0c1c60c895d1ec20cdc0608f8e983325ac5198f868c070dbc5a38adb14de2a9c1e883070c06289450f895d12ce307c5f9833707460e944468c8303e202ec04f819d058a23d4465867d16c218247af4603968e2b6c53783d11b963064338860316a939d673a83d1060e2a9c5378adb0802223c5198a31189e255c6e5886905260e8c1d2836f02da13ac474895d07a20c1c5f9833703e2027c3b888cb1e723d847d14fe18eea10047fa90189e831e543fd4f238bf22bf278bca1f12aa183a516c95314551dd67918775162a2c447f085f71459290e2c08c33129128b633688bb073640fc2008a43161619c45848f17160e3d0451689589e832c241e283071e820cda820c2eb084d3f861838401078a223c519895d1fc217ec2f68aeb160e33be1b88cee9fc322ec5218fe09e83031c7a08aea9fc30f142008307111e28e446f8a3312ba22ec19b8429017606ec7758b07018e)))) (q (q (ReplayFast.packedGroup 6 0x29a40fd8c99193a35d460d833d06720a74633c3d7225d243e02f890f10c2103c34988a70026004400788b521a129666f08d5a921f017c0098011001e267c85b833f14b200bc0308a691436211453a90ed14ba179485b895f13d202242ff8a47147e008c633890f14f9319e2ae806114d21b3c89286930b82170c239835b1cde1c6202fc0130022003c4cf899700be29640308a690d9e00bc633910314a9319e0308a69002600440078a1b060e20fc4ac8a0b14ea15148768a06867f258452a4089878a0c1c70c405f801e004c008899700c229a44cf90b7005e017c19f83fb081e02242058a7d05fa440c4e481fb18ce2fb441f89df13c22ee453a8c3312c6289c1c790ed1742270c52e89fd018e0cf48678e4c98cf004400780131392267c85b802f0f0244541c790ed13862974063912b146222343de87c714e222fc633512b8a8a018453481fb0d9e291c0118c99185232744b88c1b0afe0cf427484550c7a0f548955103a16e004c008800f12c30e24868433f801e004c0088715216e00bc02e910302ca258419f910194aa0e2485c433f80260044007899f00c229a419f8c211ae92586007805d0e2a440c0b280130022265c85b802f0f0244044e4833f12c230cc4228a75071e43b44e18a5d018e151487d857f13fa18dc42d9123917621f2880c00f002600440308a692202448a19fc0130022003c4cf90b7005e0184534833f03f644541c790ed13862974063833d07860f641dd885b13f944be0308a69148e008c274912d88aa44ae87488e4a2070cfc00880830206440a894c4011809449e081836aa24b018453480130022003c42b91238f1627f2890c3e101860cf288fc67919a1432e03090caa23b169c0104ab195622952862c54b218943a651f802306160c244614089881a102c04450c58ce216ba85bc02f0026004400790b90026004400790c5216e27f2862c011001e004c55889c9005e431453e90e9117e447401050e9805e431453e806114d217dc8748854a23b018453480130022003c2d38795174629b45128031806242fa862c011001e004c55889c900c229a445a90c514b217dc42a875f00422a443b28a50a18b0cfc207885f1a5a0d8c45382df2189446e008800f00262ac44e4856900c229a481385ed13fa43044285119881e34b288bc8b5109d4456009800f00222a1654289d4a2231014473510b8ce2223a82ac857115e229a542c845005f0044007801306da2ac44e4802f06de267a017c02f14ea0db43b28a8506da4152859c4730bee12da558c33f1561415645f884c806300b4018874f20a900be1b6833f005e00c485950d58a8616c2859c373069e29520ccc1970332223a75ac2d305fd3466455880b114d043e07e85e3021d2f4e0e586c890270b7411e406180c2204c53a8bd319f317dc6eb4bd390264352030c011001e004c4098a751a3227244fe8bd314fa33e401080610f0a1d6c3a0899f13821f1c8724a218d9a20b438d83b91442279267ccbd314fa003c008801313fa204c53a8d1913920cfc02f805d006600c4712875307f21e043878bb117421b3441689c1144e287c3e889f5183e371c3bc888d19f2266a5e9c81314ea017c0198031222229c44598753109a1c3c5d8838d105a442c20a841705fa02248598eb517a54446009800f0022204c53a87f700c21d044e09111133e27f43c28d191392444e3df90e585e60f6472b4d19867e00bc0188d1880c3017c019806100624392888c38d0eb62a12887c427221b21a4869cc4f12ed204e0098011001e204c4cf90d3107d442e416833f0022229445390b30fce06d4881c23d06d5434e19f836d06ee434a871c7bf0ff9204e008800f0026442c4e483731082172c409838b1c4f270c2e985d11c4d204e008800f0026442c4e483731082172c019802d0062440c871875704e6204c25d510b867e00bc0188385069d44263ae8712a20b0b1c882510783b2073c19a51058576109a881c75d1509440619f802f006243fe1f38350a18b1a348624e27941a389c50350fd8c7621aa87dc5450c7615fa87cc411077143de28887189b9337244bb50f58c6e1b12879c3d9084d3e360fb8f8c9eab0f5c7aa50f190b6220a863c033005a1d8c86350ef8e9e2142876c5db1c4d26c606385cf136233fa726c0130022003c1e183d9078a27f44cd88bb1c9943ae19b895d144a33c2438c87121cf29c43af90e690e31e5443850e980260044007875f216b1d3485a4cf984ea33e2807c3df201d439e019802d0a7e177c25d50e58f721c4a871c03300621d5c38950e18aae165a86fc5cd1081389e2aa8e26a04f004c008800f140e17b481350dd8c86219a86dc435098d43662a58eeca0bb151482e50d7905e228a82ec0c720b942c604190b0a1ab1d6453a50d395622952868c83d13a9433e0098011001e18dc32789970a8a15fa0b8c42d02e2109a866c8b11bc9138e27084e31aa905be0ba842902e605bc6a5417582f205d46a54f918d06229a19fcf9106da004c008800f067e432641f89d49f23004c008800f062627247c890c9140d432e3c58a68a193004c008800f067e275441b8e270b9632ea863c53f097501163468044a18b1a3c0444f918022003c00983131f22272285cc84113a93e460098011001e0cfc4ea8ebf149a42e42e585cd1f22283285cc0130022003c19f8cbb13a9) (q (ReplayFast.packedGroup 6 0x66c0b68ef6a093216c440887d07d62eaa81acdad12ba41bc37b50278a7e17ac3604f818e9608c439b4f5b911a320c0cc82bf17313d4e01580290df53b7639b8edd0e693bae24080429dbb120411c804299d3155c8548ce89da302cc5544e6f9572005c00c80151385397e41b836306ce06cc0824e4d8976426c25b4e498316038a5f7c2f111cd003e0078bee9c8f003c7244e3b801e4252719c00f212d389e00790349a77003c8274c55801e31525e6c00f1799318e0078c6299ff003c7754ce7801e391a66ec00f1f01331e0078f5280ff003c03f407d801e01f201fc00f007d020600780808083003c0204c97801e3b42021c00f00852a060078a8098cf003c76e4669801e19a23dac00f0f69311e0078e3a97c7003c7194bcf801e339a5d6c00f19b92eae0078c9693df003c4f74a85801e2f3a536c00f17c501a6007806894d3063c0c183bc90e321c42f88cfd13a921c60078a85137a197c534883112e62eac64b8a6d110222ec43889d49757003c41b865f1da228342c9883101ba062c4e18881156222ec4ea4ab18ba220f2542c65f106e29d62f58b8694e319c4445487190e222c44e84a6d856620dc3db8e4b08d2163c536859694d3197c418887d117620c444189d519fa29a2536c3410bde038a534c8370b260d046bf89c894c306040b14a5d8dae246a52ac65f14a322f443e4a4d90620d3251fc18302c921c601087c10f021b444388a3f107d291e007844f0a5e010c01e85cb096528fe00787c1111a0fec020803f132f0db41b44871801e010c01e8a33146a36b46f086f3107a1fec22785cb1cbd0cfe1a6835107260862164c67b080a224a14ec8b11a75094e22b84551755044e29f87490969018611282c90e3500be0fc81f3175900b60fa83090671008e2fb8d848027040c1b24011871a1d8442a400f80260044007802d0b96008c52a802f07120e1c71389d4805f2ac4011c02d0b96008c1b6837314ea0dbc0178a508047004c008800f219200b42e5802314a20e34017d0c7188d008e01685cb0046018453480130022003c428884f117643044fe402380c229a40fd802f005a004c008800f071e270c2e780c7141a29844e0829d126e25dc0118d7518361e042ba833f12ba28944cb887113fa22ec6cb802105e6094c089842e932f004c008800f07860f141ec899b13fa216c45d887e804701845348a47147e008c4ef89e11866258c19c833d00be20a4185830907ae393431b90ad0b0500be0308a69005a172c0098011001e281c8248637132e27f40178867144a20fc53a8a4d071a42fa526d11b109d26ce3448de8805f003c0088013005a00bc50349978b96197c8244961998e2fca017c5cb2092018453480130022003c3c5865f13f900b60098011001e00bc85b802d149a0e3c85c490f915e2292016c02f0026004400790b7005a4402018c7a107b621a2016c00f00260044016802f006227f481390b88acf06b4082405d8ce22332018c06114d20f640188a251a3500c602e8a6d219600bc0098011001e42e40308a6900260044007803080671d2c645402d818e01845348325020e017453690b7005e00cc01680130022003c2b3805f12be2ee4487899f073217dc3a684bb0a7e29c40104567818e0184534802f148e008c4b081fb0ace26bc4d98bb912c60ce419e882707ae265c03086f714d1159e02e8a6d018e258485b8325020e08fc1cc8a5d0ace160252ec0130022003c2a18a611419159e4b090b7064a041c11f83990bee031c0308a69005e25840fd805d14da42dc1928107047e0e6422b84550e9a297419c895f177200cc01684bb0ace29c60308daf14d129863a68033005a121c2f284b694bb291c00980110046003c41490e90afe23943228cf913f9265e22b912c92c32944487c0130022003c85b838d1509017685b80130022003c02e838d21a10cfe0308a6900be2fb419e8c670671017e1ea81fd0679017638a90b700c229a40098011001e267c02f911507120e3c4e4833f140e17b4813904913fa18dc6788a2520fa1e5402e85678a7e29c219fc013001e42dc88a838f067e017c2b489610acd1c5e074836a867f004c008800f121e265c19f8a07217a434219fc05f14c2018453480130022003c4cf90b7005e1c5c19f89df13c230cc4b1884514ea0e241c789c9138607ec0638cff067a18dc7264717a16e00bc0098011001e24dc4228a7507120e3c4e489c3018e0a7219fc06114d2004c008800f133e42dc38b81fb067d1c5e009800f002229744e1806114d2017c530854b133e1b3c38a90b7005e291c51f80231836115441e8a75071217dc4e4805d018e14bc29f829d004226dc4f28a0105e6303453e824b10063cb438b80eb0b6129f60768a7c9c27051c1ff81a294fb19cc7ad4a5d802600440078a7d216d243e0098011001e42dc4878a5d12c229f61c790d092c3004c008800f216e258485b83990bee00bc0098011001e267c4e489c3018e0a7450090b70732017c0308a690e2a384c01082f300ba14bc40188050f7a1f1c3ca8a7d13fa1a0c702405d80ba00cc0168013097612cc424848f1d9a02145e94e13806600b429f909c921f192c709405f8026004400790b7005e017c2ae890f14fa19fc08789610026003c00889c3133e018453489c9073243b42f08a5d0b82031c239829d13ca330c873429d80c2) (ReplayFast.packedGroup 6 0x2b6466d8abd05e61c0c57288b515d201dc03c807b140a18ec5688569071201646be8ad50f2a1f0472b4d7d8e8235a62fb8850958b1c0c5728df915c222d457488bf15ba01dc03c807b140a18ec56885690f8e169c56a8a45157a0bcc6b483891afa395c02cc3c3079601644308ac49afb1e145724d69957a2b7403c807700f63ebc53fc78521c929161c685f71d81026604c809506da0dec1b88abd1582336c56c85a715aa084c3ad8272811729fc0458a4500aa23244d38b990a621f3c6f388009abf031c19e4d5781da19ec2d74c7b92b6307c63d4d438aca0584430862e9a4f08341a84a059572281456e88bf19ad2ed620281a2940b2b3455c85cf140a20f457087590e9a2b548988ad8940b2b342a18ab90b9e026c04a883d15c228142fb8eab097612e422784731769335e6bb8ae0959b1c0c572809b012e01e403b807b159a335c6fc8ae10bc2440c36188b5117e19b433f8ae915ba2b4431d8d9115b21f1c6d9888a98eb28cc51889ad189e15f4433844f18e934461e588689a1f0f6c21348738a0e14543fd4703812e350c04d873111762b8445888bd0e0619b4439405980b2015c189834d1072159407248db8e8a2e32398c1110bf223145708731022123162fb81108e631cc455c487399fa1b0a381cae90e062b5456e8099012a23345198d87107e0db41be8373157a2b041098d2704d23d9456c47319aee2312381cadd119a28cc6d68d1100b720fc7068d6906fe35f456640599a1e1cc43818ad500b621cc895805915ca350c46d81110d1222f4574912515b934be1a780a917c5236e02c8ae51a86026c04b86c28e631cc4570887311b62b22681c447091d2ede458888084bb0dac12e836490e721cc56687311bd521ce3988ae10bd63832381c7031466016457286e110e6340c56e8d2f19ae2b3402c8ae5176e22c457488cd0bbe3aaa5dbd02922022eda697c05915ca1b844398d0315ba1c0c519873115c234bc67e81109a5f1cc4570805b00f61b8c267805915ca20cc416807900ee22c457488cd1c1a19b433886b52229340e04d809900f201ec3d2881d104622bc3fa4d01837e10a2439c73115c21c0c519883d0dfa1cc4570805915ca20b404d80970b9621cc43e875515ba1b0c4588bb78cda233457447038e622b843708ad90d9a026c04a8d870e061bfc41e85cb0eaa12cc56e84731b4d1c0e6c3873115c21b8456c86cd0136026404a883d0b9612ec25c870308e61c643de87bf1a01016602c87311c1d25ce0b083be90e721cc66b85cd1bed016604d809700b2343c36147238f161bd202cc73115c233f43988ae10e462ba47068acd0cda20cc03c807700f619fc0888ad100b2163c5c3844f15aa40cc56e8d5f107d01663988ae11592151431d8835105a35dc55c8059176e367c56c87d1111628c4627886b18ba0f0c7678ac480b31cc45708e0d159a219441a8833105a025c04a807900ee016402b807b00360a1407b813301a2321c7408faf07f22b641df8d0318111c8e4b9809b012a343c25d84b3088e1c8c3448ecc9a1f172c3988d0e92e71a244b94b978f2a2e5a4b9c05b1a5e44ac3988ae1159a110441a8833107a20fc2e585d106da164c55c80d3022225cc44d81e706c534be3988ae10882026c04a86e10dfe3b3467e84b899eb1e146ff49b98c76219a398c5f7140a20cc04d8099012a01e403b805900f6355c5648593017644cc56e913515aa33d43748bb70e9a287406c84b906da3ebc10e87311c2209b455e8daf03f626e267ad13515aa44cc56e8ad9106628146ab8ac90b1e113c6978d6d0f061efc67a8ae9115a2b947618bb91932289c5008ba31ab62b046208abc99eb44cc56e87bf226a2b543c18a050136025475588cd146628d46c38de119ea356c2398da2a26b20cc5028d571faa2b22899c8bf1a5d44be86984289aaf026c04a805b0ad2355c895912f213a2b72898c8bb116a2b942d38ae8a25f016c2b48d5722562b546978a05224a22d457451259d564494896c9e9146a2332895c44108e1449604d8095097612cc391847319862b6288ac62b15a1355e3708d2f0136026404a807900f6355c56e88b30ea61fd440e87032139355e37286e312e6016c03d84cf1a5e2814419882d0136025c03c80771aae2b943c286c3116a19b457488cd1462313c43388690c760f2c5688ac51b1b05843194d57917634be4258d5710961d644278d2f15aa4454572884b1b1a1e5436681fb0dea446e5dc8a27174144563fb884b140a20b402c805b10fa1bf43db51038bc20442880cacd0d1240a2708c0590dc2384441683c300b60f64572888111061edc45c8d7f15c1233e46783109d57026c04b8eaaa1cf037c2c94e0da1ce3832876c4b9211612ea874c933044d439e04b809500f201dc03d883f107a0db42e88ab90276037c1b98faea1a31d841c6884ca19f0f9c18a83b8a1971e0c3bb50c986ce204c1b250c7803a039285cc34f0696062c85c50c1862a0d2c85fc3e307ca01a285ec3170dca0d3c1a5870d0e1e062c27d90b9856601a26f3c2bd1bcd30963a78c24a16f0e4c1ca8048a153012425a4ecf87720efc1fd813d112a3f844a88a368897112c76750978aaa425a84dc6e50e21425e2ed858ea12b13f40c780689e6f154479b504f8c5618b443081a502fa058a824d04910b619946238bab07d221fa77bc6170c1e))) (q (q (ReplayFast.packedGroup 6 0x391a71dc0571c7538ce02b8e329c4f015c7134d3b80ae34ea62ac05718a92f3602b8bcc98c7015c6314cff80ae33fa673c05719cd337602b8cdc802f015c00b401580ae005200cc05700313b8602b8ee08cd3015c33447b580ae1ed271fc0571c7d311e02b8c469c2b015c70a4bcf80ae2f3a5d6c05717592eae02b8baa93df015c4f74be180ae2f82542c057150929b602b8a6c8093015c0244bd580ae2f52034c05700d128fe1df83b9035e28fa8f3c7490fc24796242873aa3c7015c66380150032005c021873a9af30e2c6bc51e180ae195c3298068a3bf20dc2ac855b069e081401f51dd81be061c0c4909f106e164a8edc83106c604841b551d990ae21645b347238da21c8a8d8c5550636217c61e86890bae040408188ab0b8214a48aa91b105b60f048ebc18102c947561c58f1ea3a70dc482951d1916e3a4a8e7c6e90dce27528e6c6e30dca27528e5c0571c6621fc8e4c2b106a13e7602b80191f39471e02b91c70d3a1a6c00a51c780ae1a7434d80171dc227528e2c8a5226e0daa8e1c0570cd21ee28e0c057042641fc38784fb2171365e45f8d96a17f015c85f51bf855e063c1fb51bd85660ac41a951bb80ae158c03489ef099618aa7d0c05700323e828dcc0571c661e94728513f80ae0d9c39c913f0e6d46de29291b58aba18d460e862b2367060c8ac51b190be10441dc82db11553a660db8e98a35f015c32e866100d146b618f801b17f60e240548a229127224c6c48ac0a357015c00b80150032266a8d4c05708da2e1c385870f153213f41588068a34f1d3c39b4c078ea2301a8d2c10106d5468e1038ed8a3430074082519f8fd622aa8acc1ad22b1467608d919b830a072a8ccc785164946560db9194a32f1cfc39b5195835e310a8c9c4830b8146462f5853f0d85463e1e590fca31b11cc6d4518b9b622c928c4c68d230f1f944515185808e12ca562cac52307015c1338048a3030e5c75340f381e601f28bfc4731ba145f66f087fca2f7169c5925179814e052a8bbcdc7147634428bac5e10b8145ce60f8dc6a2e325c48b7ca31112936de6db8cf2a2db2c943e08b2aa2cf0abc1dc457d8afa459c2c1516b84761cda8b4cee51a21459e2e780caa2cb0b7420b8cc6a2c742ac4335161966607ec582515f8c6a18ac0c18162a2bb2cdc3ca8b32a2b7031c6ff51598162058a8abc057114e44fc451515580ae005469d51538d9e1bca8a8cb250f7e2c8a8a7c4f1099d453614183b89f073e0c6d4514b845e0d8a8a4c18b07f1451e1c683c103c608f28a2c2e10fe1450e02b8017003200544fe5141896e12e427a8470a27f06cc5ea513d889e12da89dcb5116aa2c241ec879506de386289cc04704e144de16f8cc6a26b040c2e14cc780ae331a899c041007e0daa162c23f058941ee3c1907aa1431e3c8504a95863e2a523f7c05702fe01a23f6c7ed010e1fba7c2c5451f09429e1b790a6805f00a401742538052094a84cc03b21311dd619287749e5b00e4796505d860e4172834c31b20d13cd65358f34a1971b44865408986de022253ec5cf14f9264e21b89929a671b5c6994c679066319a7c0c7e31f013b5e3748ed69c57217c71550cf90b6433a811c5d72045418621a9060a0cf0c6c8335131896e146c25d512580ae005c00a801913814456293874d0e6932f665e91028acf02c42b3510380ae005400c8017150144060da836aa1172c4c1198b74994f015c6534cc7802e331a83ec2170e2140a622787129fef1b5c38e47178e2e16c2731c8591cc53d9600d820d17c53b3e19088389d6f0c6c20783629d570c4c07e838706cd38d600d80e29c230c4c5f18d2f00364322707c3890695383643088389bff0f445464df9871e3fda6fbc0df1bd70e441a74ddd87a221a26dfcc4f174136ce42f88389b4f1d0c39b4da38e822142669c39719a5367e5dc8a2719e536462fe8bc89afb077c10c4cdb87ce220a66bcc01096530e62f98592983b157460e4bef87b241f48484bbf84560d8a574c01b01cd2b961c4884c857b10a421782bd05e92b863af8e3495bb0e3461c4ad9803607745f14ad590ba228a0e7c6d5039e1bd24a3c947044d21ee43d8a30959b00740714ac99b7a2232562d09d211612e2560c6cf0e352af61c7810495730c4c832487790b62f62398c55d17b11c0e3c586d11a361bd41e1819f83de0d2a04dc1dd0431025e3cc88e4812b1f0475b8d5a80af015c564809b0bd61cc404b8ae1116a1c0c572887715aa2ba445f8add0b4e2b6404a874d0976113c3ca819f20f62af22d7c781177d025e04b883e833f1cc445f8add00ae2b242f68cdb071a2b64760819e812f015c5648097012a0db41bf837315722b042f78dba833f44c456a4059911e067c2d7405780b217e402b4a0587ba016e322886a80af015c02d8ae08223113c2c1405780b217ec2b48057072a044445f8add01322b6489889d915a9015e1c78097012a015c09d81390152039a462c38f10a102661ca890281170bac5f7407b8f3a0bc43fe40599572016466b407987f6377202cc059118901de0f183c080b337e457088bf15ba22d4574807700f201ec3818ae5140a190c3228acd0a862ae42e78099158a2b6466d8abd00b23ebc06383d91afa2e845128a27143e25744bd8de1183e31ec19e8d5703ee022a6bec70315ca22fc6df40599bf22b8445f8add158a) (ReplayFast.packedGroup 6 0x4bd6597854316594bce25484950b814bc61da808500361a5c27a92ef82c605f4976c4a9094a1b0a313c3b5010e021400f801b08e20fd40328163083213d642e86970c610ed6430832109ea155c5e186270ebe1a041da481796da3b0c5c043b58c4e13d44308ce9075a220c2078159076a155c1fd844f0c56132428c806909521d243b186c1102e0824969d2d3207232ca975c88d1d864b9a659cb6d16ea2e046028cb31d854ba6973888ca5c73bf4971883d1edd4b9e3e88b68a5cb22dc36044f58c4e1d5427a52c7907a2dd227ac681003e218431383f508e213d425492c710161b02971c88d146636b437b92e1907a2db296fc83d17054b4e5c18b1720222caa6a9c34b06a20e1c072462790c20c8431392d30aae33a41d68159076a1d9423480691aa6021c18082b4a5a7189c3ac8627081e007c23883f509ea12543a6868125953bf63688efca58b2e146c98b768c4f1a04313840f095212542528743258a4b2e3f6852c8e6321843984627881e21849658ce925a6189c28c84a9258b4b1436052dd96222dec8088b24a5a72184965855725a54b6e51a8de10f821ff296cc6e910714b5e4478cb30de54b2e340840f003e11c425484f525964b5646086c0a5a71a0431552d196fa2e148198b6ea59f2d0c5a69033168d4b365a88d1516a94b2e43092c9099247d2964c8610c620eb4441472b8e5607b2963c62b0aae11c427a84950a594b162648321003e2184962862f076a0eb40ac888311821d643b2883903c2205a962c8610aae11c43ac91f511814b0e1b68366a583192c2f5853f0cfa4afe8cd86c2a23b44744de52bd836606b41e052bb96ee18ec5af52b983f60dbc12752b78eaa332295ac5cd0cfe2d6a5ddc56517754ace3c287bf0dae1c643bc89f113c94ac611292af8faa1c6a956c68b0d0e498e00b92629f071b5c7c152ab87da1eb443f50ff862a43fa7e3c55719d23f1a954c81f10320b3c150875705f94a9e22e84b509da1132666c53f19994a9629f86c6a54717ac94852a1861e282a94fc835069d4a7637087450e6d3c060a18f00a5370df4790523b890e48ea94cc69d0d36331a8fcc6e123f14a5e3c18b50a52b03d41cc5293882e1a3c45552918dc21d0c8d4528f9b5e1e0c83c42a583620c6c1e08e99054a0a12869d0d31e1549ae34e869b251e08ec9358835063a49bc39e526b84760dac93585bf1dad4a3e18f801504764692946c04106d528b61e88ddd145a0e92945c0bb20414a2607e85e31cda171c74988a3082e2f52943c9550ed6183a487c8570fce243a942c45f0b1d464e2ec9192a50708bc1b55281882a105c00c527f8b2a2a64071527d845e0da293dc6ab24f530ee3a88c3aa4e70e2c939527b8d4a163a93cc75123c949de34690cca4eb1d4413551e58fd24792939c41724e303e41b4526f8916010a918c103246149ae936836b234a48c491f926b007d49b620b9126a4cb0f64214525fa4be499246dc6e111b549ae245873ca4d3304c080923ea4cf0b4c40f5265836e14ac1709263802a00644e852618f0641e437a525f8a5606dc1708016a4bb04042b085c8a4b745541b35259a47e1cf292bc7e10fc6455292ac82110320ab417e5253924e23a2770c69d0206105c0418cdf0e663b842e4856100f9494618983851c9d493e1798e569d7308e437480170fd23ae2926c1870395492e00c8015002e28328bec78522f9399e42e8e66a493012425c5247a2aa10540809137046a22ac01f882f1cd14916138826f05520bfa921c313070a452a920c06908de163a91fc6e90dce00fa91ec737047632f291dc7510e7548e611d8415233e20b439e52378bde46bc2c95235841a0d3a919c41506c548c63f487eb22a948be29a852ca45b085485c87109dc33b842af85c8a457103c42f88aa9f331f647cc522981b60d32913c23306cd35e641f883d11b2172c5a88d7906fa2c326bcc0471af23aac07e81c7045e32046634fb7907e23641bc8b51021e2bda7adc63b0c29205e0438069102e0c043d982b4902f205c40882b4852f13ec034417387b225e45128a3321e610a45d08cf1052e3d6c0b98fb6a1eb0f644bc8a25085233c40dd90f4a44b158c2b289c0993f109c64f8334a4470e3c1c68048a443176c6e94bb78cbe215c5db521f90ae22c4749521d8eca17c41c68850a4370e1418990b8a433397c115804095c317c45705217838e105c07c81b8a42b081c3874d938fa2364c6925213840a0d2a908c88110fa1eac7194c5b94361b3c62d5173a2e6287a907ca33146227c448d839d0ef1483602484b2a41706d40db8cdea41347a441f5207882a005a902c65f0539480e4178a50a3ff1fac4524edba3fe0fb41f78edaa3ff20dc417835123fe162462a8882902b205436252018816005a8ffc83701c20d428fec8ab0e861fc28fdc1ad06d547e63a18cbca3ef20bc419871108de161c8fac88323e70fac1f48068a3e312fc4734edb906601a462a8edaa09322f482451ef8da2346c3c589b4a3d747ac41f51ed905e20cc3f488ab0a4e1cf282cc82f0d1a41628f5c55523d60dcc58e51eb86da15542ad8559141a20dc8f583671cbe037c8ef91e8a3d708ac8f4c37d1611425614083b89873034c61c405780ae425285bc057216d42e602b90b8a183015c86050a980ae42a2824c057209142f602b90bc801f015c0074e4780ae)) (q (ReplayFast.packedGroup 6 0x281c4ea8e0f91b2492a689c40b033d205e98a883f102d067e1da819f1a260fd4989841907ea46b45448e0ea35b1a5c3158e7f8ac615940404e0f8d0618b2689c19f1a2621740d784189513006400a8a8908e1344e42e819f07ea38dc316419f833e0fd41da88fb0c66383c0418d130e9a367469fca611105344e041819f07ea0ed447d86331c1e18ac73f92590cda0b4c16e82e1094a0fec2278d3f259e46b433f8efd2632223c5198dad259a23645b68d1316f54c665ad88d917054c2e0c09158a35b113c96784a9092a1d448d6873d106a44ac4418e3914460db498a92cd265a2dc468a8b7e9cff226c43e4e0f87ea067c1da88fb0c6618ac73f8e0ea4b302ac98551ad8b8a02c492c4e0f87ea23ec319862b082a020c25684a90cda0b7417083fb089e4c643a687651dfa4ca433f888f146628c46d68c4f26824cfc97183c306260e245fd91ad069a041408d8e0ea6330fd431984ad095218ac33684a5092a0fec22788c125a21b2c0be81cb02c64564055813707160e1c3b3873d0d9a4b8a969c441107139fe04184ad09520b4c17084a5089e207c3a487630ebe0fec44d8cb325a64c74189867f0d6207bc41f836d1c1e04e451180ab17c5383e0588105261604ea47dc5630aca01fa0cfc19f26322174416849505ba0b8439e8efd10b220c441784a507ea0fec2278e3109521d9499e866d1cfe223c5188c4f26824b8c99f88fb078607bc707534196de344c5be533f956a21a299ec62d0d821b0c424904f01620d9a718c85910ba38c499dcb851d963b1499ccb951a214c663af819f892a1294227819f095212b498c53378b4e2dea98cc82d05ba0b8439e87671dfa216442e882f05a60fec98c92d50cda4c9673f92e326723b1298cc38504d207bc98c867f26494c662e09318833f20b424a82dd05c21cf41fd819f089e217442c876325a54c9e5a588d916b13b167628b84833f20b424a82dd05c21cf442c885d1062020c1fa83b507f6113c99b806500ce3f5c99d862d264e19fc1c2819f26494cee418816322b202ac61a821906a14cde41684950e7a20bc1fa844f08e2007425484a50ec64c9c82786c2a64f217442c8cb3240e20c43368e7f263a07bc447867f1462313c41f836d06ce34bc6bc9209264223645a54d799af22d0a990c8310e053f5e032806707ed0ed67eb83b5261a4802971cab525c6223c5198a311b5a313c379886926230f6459052e396e22cac5bf8ec5172a2e8a54ec84915393f5e1da8fd7261a005c23692e2a61b06dc0d79336a5c74c9c16c82dd01063f5c2ab83b50036113c70b933d09524c3498881ef25c61d943af859326163f1c42c93290cda3bf41fd888f146628d46d68de10dee2dbc9738b6b161a2ad46ad52e39fae020c16e82d909524c4400d83b51c2e4c3499e93270aae113c99d85570b2621640f7866d1dfa0fec659867f2642223c5198dad1b0e1bdc5998b6916a234cc97185d10b3e2bdc48d80df060e2c82990c3fb26422dc2988c55700364cec4169310a61b155c986862ca67b0b8424a8ed6a677164c9858fc6a6632ad49988b6ea6732dbc8198b7ca64f0ed43134fd7876a3f5c99386e50e124cd400b815f036e4cde70b862ca66b0c8416e9333850607b2993cfd7076a0fd499381b724014cc63c18b7ca65f0db41a5532d91b22dec5b6907b16254c9e316815f24014c7e83d8b72a6334c5c3b192d4a62f32cc77e93190dee20f44eb8c1f17e2481c4479209262e16846998b44a40f37b458b4fd7803e006c903882d10661bfc23883f500ca3f5c3155207876a4c7c3848e17240e4c9c0db8017194e0b6418e81eca6570b1459353278c5a054c00b8ca705b207b441b88310c554c7e1da84950952007c227847107ea4c4c032920703de019c00d801702c60b84316866d0c4e4c7c319855d1dae4c9c3b2875f043e328445d88fb9dfa0fec994888f146628c46d68c4f0dee2ccc5b788fb16d54ca658b8b8516e22de459e8b7f05e61efc1e58e5aa64f4c9c441887d117a1d9c1028e38a64f07bc1fd9324a63f4c7c00b53259dfa32cc98c93238cda1bdc41e89d7183e223c95ad2b516994c7e1708ed70cda07bc1fd931f043e1d9433f8efd10b24c64990ce7f0ded32ce6598b82a63f3bf442c866d03de081498e875f1cfe1bdc5998b6f16e22dac3c291689cff21644eb8bb9183e289c4478e311cfe2e1298ecefd0cda19fc98c86f713ae307c447931b962e37b45c1531996862d445b89317a5c61734659531593ae307c447883f1705481e9039313836e06bc316c62d105e18c2903c017194e481c16c9311906207b2903c01b002e329c0b182d90c6620dc0f64627882e481a1dac3b50c4e4c3e042808708314c362c9930b82fe058a313c6270aae0ed4042801b10ba33a40b1817f25e312a42c947f9860e1fe2313c3b5010e021431386e50e124bc429085190a463fcc25487430eba1d5420c92f70d860a7418e930726124bf697e8b49260735fc58d52fda6064c2c97e88d916720f2c982530ba0722e02984c34b06a20e1c8cd530787864c1c5a38b45160e180c5a55307a6064c1441e85cd16122d643018b52a60b2dd45898b810c070bcc3df8602a6072dec5888b55260317341be8840a5ff04dc09c818501cd4bf65ab8d7f16394bee5a3854316a94be636b8b44a5ef15742e052f1876a021404392f10831) (ReplayFast.packedGroup 6 0x1fa44dc4f90ca2226c03452fd965a2d343ba8b1a9727174c2e68af29137230436481a90396106498382d905a6226a073c64f1fe64bdc32892fd0176217431b83fb089e10545c98541106e159407380e5070e0d2c1e192eb10d6289451589ad11be160c5a38b4925362c1a97ed2f710ba10545c9883725f94c5e5898b7b14fe2c9a983c38719214bf6983835125f92e4e5c9931710714d760d981af00fa0c7c05c53418d9e2e5a991cc5d16654c7e25485c0848702d43258242a4cf0b849335317863a0c7c0404fa9a6624d82619cd6d18652e4e5c98e17002a30ce9ae8634972702140d78e170c69277e5b68b81172e2dea121c0b50c9e090a4eec9df186620f45a48d5516ad090e05a8bbd094a0fd4227936313ba06dc12186810031090e336863707f6090c3af87650e9a4ca477e931716fa4d045c98b76902f2c3c98f8b68848719b41fd8fa916de2e145c092d10da21d243b18b77162a364c40b824326453ea616982e10cda18dc1fd867f0d4a207c99892cf10ce3ea498c49dd889e02d41fa8495094a2ef425493630c6e27749b3875f0eca1d349b253678ac600749ae86350b824d8c31b92eb07f64d9c9988867144a287c6d68c1f1d8a22343de852d003206a49b4c8c10d914d9e3a4876326ce1fd40428418a6cf007c296801903660fec6598831265a43224eec0b5177a13e424a83f5089e44ac9b1863705c20b7439e89dd0ebe1d949b2d31716de2e145be907b16294c5e99883fb25d33bf497449dd816a2ef42b184a9092a17044ee92eb96962d6446c8b8093bb0fd405a8bbd09f244ac170849505ba1cf477e844f26c618dc1fd89dd26624ba64338a25143e36b460f8ec50de64ba24eec3f5016a2ef42b1801d26ba18d427c912b05c2125416e873d05a60b6425485c1089e4d8c1fd87630c6e38c498b81ef0ca201a415a89dd144a287c6d68c1f25d54d8e00e935d0ac6217431a869725014d8664c8c4f10ce4d029aec183035e058a99bd0bf06a14bc62ab92f10c5d0ed67fd8a32833f2db45c18b81266e2dd205ac19f016a21841da888326b70fa41f5846b00d10ed60cf846d033e1d641da530d9b1230121dac3b5033e4c3405a535990c22eec9a1862aa61b1bfc9ac930d08161cc49ad875d08c24d749afc0150a4636329aec9d526923ca29adc31b0e12103c98684a9094a11ac3aa90bf11824c243654d8d90c215946c6535990c22eec9a1862b0ac615749abc9d5141b281c46c8a0ca6ab2ce49a9cb8116f63fac59353518f0a4bea9a7c34b06a620c492c8632a6931a0400c801524964cae2e68a06a5af1fcc8814fd196722e0c9958b12858b2cd43e38b3682af2cec5c28b15058a2ca205ad30d033e1bfc1da80b50832021c47d8e1702ae2164441863303023f440b14157833e11b40cf875902ad18a659787751639055e98680b508320b74170819f0dfe0fec0ab8629092a1cf496b9347268b20fc3ae8ee68c5302d41da930d083223ec0cf84a9092a11849a285c482af02d40ab83b5261a10640cf87090c520e1c64880d1269118a637f930d08320b7447d8def0c520c4c384934d06b612a4252875508c2230403f906b01aa02e29a6c3131a5e0d9a0abd30d016a10640438e17076a23ec0cf862b08da055a9a5c78516fd02d634180b482af20c405a819f0dfe0ed41fd8419010e0b8416e8e170c5a4d2c058815706ce4d3424a873d0eb20db49a7838703964bb29a7d2d7107e4d1a6b7c3071add4d3624a85c8a69710649a4c46100fd4d1e5a48b3916ae2dd459383070a863bd636b8ef518094b5e5a68b5b16562e0c1b990de9a272d345958b011d7e2e0a05ac85d033e1c2437f83b5082e02d441b85630aca010401e803f26860d9c316925902c606040be8ff306a212a43ae8133073102d641c862f0c5602d49a1419f833e155c6898861076a3f1c0b093430c560eb4441930d0cda0fec227840b081e1a04931801925ad4d0e70b843d0101344e0cf930d1a2621647e3925909523f228b0d16116314b8e2eb92e2a673155c31692590b254b5e8a189bd0da21e2c96b52e38b86374c8aa81010912010a689cd13033e4c341da83fb08320b8416e93390cda4d0c24a8557089e4b449a38efd25c612a422f859301b201fa9a3c73d105a3f1c92c84a90cf94d16080807ea6871d7c0cf930d1a26106417082d326720fec9a2866d05ba0ed49a18fc724b219f29a2c6a90d56207a9a1c557089e20c43a48cb3102e0db49a18cfd0b254d0e1b380a908be01fa986c08526194ce60cf8557010e020c70b862d25e34964978531581620412964cab5166e2dac99c8722a14f0f648535225907e2ce2689c19f10ba3f1c0d792590aae4bc244dc3f30569067e0cf9225262a22ec0cf83f5244a4b2498a889b0cda344c1da844f26864b3c9649315113619b4989867f0d024d1498c5343833e489445e93148437086c15a531590c221f2912cd13033e0ed49a19224a5a700540105225881e4c54430831b244a158c96952258e9a1bac6fa8565244a27f488e89d0a16b27f44e890b513794d0e1da819f1a261d7c98ac40f07ea4c4c1fd844f262a4d0c336868124c64d1600c8015137a40cc0105343863621845dd862b0ac64cf601f89d500820d9c996c36d107d4c5622793150cda1a0400a8f9d0ec6205c98ec37d1f414c5643083f5177618ac2b1855d1cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1294236875d11821b04365868127a64c240c3906b260e046c1c380d106d201049eac235198d4f4e97e86291fa14c169828b3907962e029d4c5a30eaa34ec9d453cf836a4f3a9e8cb3d170a4d2c68853cf835a18b27bbcf7716994f3634293cd0c594ea646093a8a79b069436353cb86e62caa9e4d1ab1dc6498a9e3c313070a0d2a984c31326114c2e33f855d0c5e4c2c2e353c590ba18bc31986971c2d4bbe41b836b198e4f0c02051fd90ba22ac96886309a77168c05a8d3b25de47f29dfcb9316ae2d242e78afc97272e4c59f85d115e147f634c8083010a21748fe52ef8d32217405a8d189a7721742d187090dfe02d434193bf106e159445593c125de18c429291371a754f0e41b823506d54f0641b8ed911f54efe42e80b522071a0c9074aa98dfe20e2517d25303fd168e5548859271628bc2b28557094a0fd4238806509524d3c2d14ed785e62c322d1caa910b228bc2ab83f527161594238806502c618c424a8883106e168c05a86811c723b5c3b38fc9870a4e5276bc55d0aca20cc544913727452a268818ed7150128be554938b10b228bc0428e171f9502a6054803e945f2aa49c588590b4602d451786811c2e18cc7e4847115124efc03280670ece456444183f1070a49f27e4c8591f921aac43e53bf88e201946f991590e494ef611d82e2a69f1a149a7511d802a450c8928017223a498a9ddc22903d94ebe00a9143224a005c4de80210f2a454a9d6cb5916962ca46308afea73b080c0f6538382ba01f29a0cb6d17022dd49a08b7a9553168c05a844f26622aa441785570aba15945de8471094a0fd424a806500ce12a49ce87511dfa4d3c336868327054e762b2855d106e20bc4198767269e1a0c342868125ae23ec76b82371db24e8c10f5315a73a4bc6117836306d60e2c98a520f91564b443154aa98b4602d490792e1275e2aa425492f095534ebc9d684a91552164a8edc20f06952aa625284a91d8a02a4460803f0d964e5c11591db0cfe2aa29dcc8c10d8e06940e553b7907e4e3a9d7d3ad0ea23bf4998844f276e19b433f9383a59e4c64073888b146636b496686f327054eb697093ad09524eba9d6c85d177a4eae1fa86830c55483e2d180b509524eb490793ab25c24bc29d9c5c50202325a978d2f11f8e3ef42c953aba41e129424a84a90ece20b441892e10cfa4eac39e92d1267219fc1b583630152047455453ab8ece4ecc9db52d18a4a385a907c767177a11c41fa806527564ee43de8bbd2662113c9db866d0cfe4b449679319111628cc5188dad189e4b3499f854311b22ce45b686d1241d4ee64168bbd092a1d9c39e93b70d0a1a0411d9102a76f23049cb53b5820217129d9c6850d0208ec96b53b18d02005a9d6c5a3095202d49d692e1275f21749788fc70b261a6492c53ad8ece21745de847107ea01949d5c62b0c663f2c76380b11be61c929d4c685272d4e9e1e883a8a52b0dac1b19295007d4e966c48dc6a73718ac7de8632a64749641a84d3b802a34ec1b545a3816a113c99185a3105e20dc2ab8565177a11c425283f509521d243b18a5127354e8e41b836b06c60e1c768539b80ca4d3c98d86850d024e6c9cac36506c600fc11a9154a69f18c40b181a50d85168e2d18859271629427e4c8591f8e3f247dec1b124b11c9641c872506d528be42c93948b474c8c05a8fbd09521d243b1844f263619b45178b6d17022dd476187d10b4528be97086850cfe4d3c41f836d1dce28bc18990e7020a0d929a7d2e10d0a1a0470b8471274618cc41880671fae20fc1b68ee706c6026c9a753a380ce01947639259003608647eb93a1907e0db41a98ee6a73f4cb41b1539d802a34ec663836aa7374cb49c753998d221a542e28a9522aa3f0c64b4d2b9a563b0a762c83104b9367e5b88b851b3e3b129cbc4a9094a1b027ded323016a4b847de93958c564bc41fa4fbda5c23ef299cc62d0d86069499c4fbd889e38c425484a50e921d8c361938f272a3ef481c52c188022cca7dec59301b2439c8278fbd25814e56418847107ea01943169159265a0d929c9c40116694e462008b3aa71f2ce42008cb2a71b07ec594538b8caa2ef29c4c683116e4b8436052f18c563ef4978532390ba02d43418d189e2733cc99140e78f823c4a05ac0e726fe02d29bac6810a5902d69ba8759016a4b8627c864b08e127764ee92e1168634545a352e193ba4b3497088d91a2a2dea4efcb6d0da2277a9c3d33127024e165a18b51270723645b653818de62ee464c8a2714021ff46798b7ca6eb039c9ba937f8882158c6fa5375816a192c9ba537d8da22d429bdc69326f22f5445153798d264bda99bc315266d4dd605a80e709f22ef437f87090e861d743aa86510c9e4dd441b856526ee42fc6a953758c9e4dd49bbd03926de2e029bac86126e70c5441c5371836645529b7cb1316ea2dec593936d8f0a444a314c8d90c522d6a9b3c4a91fe7125497b42438ca201a2073c0e7016a090c38486ff1fe61d743aa868326ce4dae81c8fd0a6cf186c30c8deea6cb2d2c2a18b58a6c70c5c18c8c9681cf090c23080e6a6c32d346028b44913706340c7835081cf090c23680e686830e1464842b585c2228a073c2430e121bfc05a84a91fe6125425287430eba1d54073864f09f2226c0c6806911821b240d4919b08320b7416c82d3056a0fcc1a080d103da) (q (ReplayFast.packedGroup 6 0x1cae2ab8e7108e2019c24a83f5094a168c43080770e921d4410f8e8711062a049c2856510664e2ca0a86810e552a062ab847100ce01dc3a8821f0e920fd42b288330b4602d49b789c9137a2a04010899f0f7a4a3a743ce710aae11c403380770ea2087c3a484a9092a12942d180b51d0e159441b883327164c6ca0a868125a94e2e03f808100fa4b5a743ce710aae11c403387510e920fd42d180b5106e3a1a738c7431ce11cae9c5883710662184318852d07661caa9c5c83710662184394852b03da0ecc318536f906e20cc43091fd26de07948f69332a6df20dc419886120b20f040f686230e5222aa405d385106e20cc43083bb03ca188c99986c110164dd29abc9f10ef147d61ec88dc8c4b20dc41986249ce3155c2d1886108d647d43aa875d00ee1574392d2eb20724dba03bc5a310c202d418a80770e4a13e42c691e1217e39c499b472589521c943a680770aae164c2d18861016a03849ab831508d242fc03483b910720a043755357862a2aa2392c4a9016a168c03b886119b64d5c2ab859301b2038418a886108d242fc03483b9050200fc39253578aae164c9ab80d901c2439c18a886108d21d8c85f806907720a044ea89c3133e0e0441f5357a6ae03640708557062a218423490bf00d20ee414094030d064d629abc557062a218455440778b460c5443080b500ee13e42548bbd217e1c2424a8759077235c41a8834b1136058430e87ef01ca047414085c726ad01de25480768c4b005c114933280ef168c05a8625271611c4252849500ce01dc3af87650e9a4f528fec15f0d3247f29eacd8d10c2336c69d938528061fb49ba911d05064eae15c823505c54c6e3748861010a020c0af87f30782078c39e4077a71601dc3a887490b46218466d80b50c4a363418a938527561d443a4844f11824c6c9cb868127aa267c4de907b00414f5618a88610dd2005c14183c10c4620e29d5c86108e2019c74393aaa58f2db47e4cded161901de9c5847100ce168c43080b50c4a363418a93e1270a3f243b192c700ee20cc375862b03ce1a049ca836b27830e1c9e752c7862a218410c809b03be0ee41a1836280ef168c05a8625271611c47e484a500ca12549c2886127c2363418a80770c561a049ab9133802e08d499940779b1a0c546a9913310c24f8418a92c70c4601dc9d152c7a70a218431886c10766202c0f6937527a93f262d180b50c4a4e149c584ad08e2019c0328495094a363418a844f0ece4b1c3f693751f914e160af86850c594b1e43093e119b61a0c31586310d86057c45581cb258e081447d91ad0fe14b1e77e933107221ef441993c105fe09a411093850de6275c5f88ac1258e2dd4a0fcb450b9a2d4aa0ecb4311b22d4282cc3b3050647f427a9058a83728946c38baea8332e145bc8b7f162e4d2ca0bc7bf249d4cce9998016a82b2a249e092d6a0b31a6400b4e879b1a218434190590c6222ac8cf815f0f7a005c7d0914300420a1417987851d0e0ee2972c68325c94e2e2d180b50c4a3634384831510c211ac85f8d7102b2354a312c31510c213bc1fa90bf0e120ee46b8933702c21fbc14093428b47189442c93672716448c2d1540d96662c1458c87c1251d4f3e9e781049be720c46f9540380fe020403e911ca673169c59946258b461d3431253258eea2c8295fc23b06c518962d1875f0b461294a0685ed0cfa4d9c9709403016a189406b81850d961b0c42486810d0a44747e1807e8c4b500c9b385a326721294a0685ed0cfa4b8405a844f1f7e4c944188625257e4e5c361884902360d92a07c0a921914ffe58b93ff16554ce62d1940d0bda19f406c80e10aae4d9c97090e7094a1254a0180b520d621243f68fbf257e4dd441893390d0a4e52a06d4150b464d9c3a6875f095211c403283f5094a2ef4a0180b5089e4c96a069417106238c41b183651dfa08848ac862d0cda503c99254179be60d949e791590c5a18cc3408565272950562d193670eca02d4238806706260e24832809b1fae0d2a7dfc55727363efc7e35413810a4962a08cb05166a2cf459b8b190f8e29fa95fce170c4a021428c92bea81f364c9c9540d90920e3c835540b8aca4e6aa04cb69161e286c591504583f6411450d5407972a1bcaa02c3130712324441c81e11445500e05a8d3b0b4550065838b1b27ff1e540444c2383f6308c50d53fd85e6396a9b3c7590b453e461a8834b072a03926f9c8370c663f2c6f94d3b90ba22d47c845a39a76193c2d187430b461d549b34ee59dca31729fdc5c127ef11cc6995367a6ce34ec31b93f716ea2e0c5bd87c717024fe659c9173a2e631729fbc5a308da1d749f2849509524fd633f92f6a7e72cb497ec8d9165d18a631492fca7e321ac1e58cf116314fbe1e583d916314fa618c89d4a6cf34ec2d1868326ce1d743aa93e926094fb607c9154a7d7219c3c28c5d166d4fa632593e4a7cf0db409c53e5907e4f8e1be936b9612236458353099e1a371a69dcd3b0b464c2442c936b11054f862ae867f0c554dae3ae846b0eaa38cc9b553098b461d5498453df86c604741b553dd8bde439a9ccd399111d4f6e663915506d14e663e89392a613168c05a93090aba12a424a87430eba4bcc9cc836d107e4c169828b7aa73f4554117939ea7b3159497753d7966e1dd459253a9816200fa984cd3b2752168c38480b50952) (ReplayFast.packedGroup 6 0x39c69f2938e9aa7038c4e080770c6e113c77e8e711aa6067c99893271b3e4ba4073883f083a4e1a6a9c9c101c613e403b87631ce211c43288069003a02d42279031217e0c541dc82a31aa540c6975903922063a1e1ec8b269ce3038c27c89c100ee44ac398407780ee11849b34df590c220dc30f90848e4b3a4c35a937880ef1d6403b46ffa17e0c547c8407781c6193c03b425f8c42097a03bc75508c201dc3ae89c10e4a1bfc3984d0990d60f648c542ffa66e0c5415182fe9383192c0714997808600fc2e3425f8c6a097c842832326850ec61d880b51a76038c32789c1132e0ec4071866d0c6e113c3a68d9f1dfa3c547d48a3093831d641d849978ebe0ec230cc2db05ae1cf21d8c0e30c9e186433680e30c6e113c341867f0762265c96789df1b3e23645aa903316a10ec607184f90ca201a435186a507623b1c30c8637089e0bdc40f87bd132e2704341867f0cda4bac6cf888b1462313c78949c181c613e432880690c3a186c05a831b2109265e23083b08c33117c1d8c0e3016a168c27c861b0c32192c2388aa906460c844cb425f86420a041e040e381c600742b1843d0882097c1d889c1209e129442343b190b2220c3198fcb10720ec453049c184be02d469d89c11ce2038c12f80b5087a158c22784610eca1d3477e866d1bea20c4718881701ce3c545198e871b0e34248324df58cda4e6c6fa8f15280a3a1a763c6810d0a0062743d331146628c46d68c4f18e22dbc5b591f5164139c63af825f81c6097c00e843d0ac6413c9764e0d8f1645a269fca612645205640a86c284bf038c21e8563003a270412f88590c663f2c69f425f9382038c05a8e0d1ce2118442e88310cda10f400e844f0d0219fc342801908be4b3c12f87511d0e4f4a12fc44f10ba4c6412f88310ece4e7c7624e8784760dac9e083629ce3038c4e08e0d10622174230866d016a113c3a487631c624b1c9c793b71aa240e41b68a3314620d8c6d68c4f04424c849624e0d8d06038c21e85630c66270400e8ec702fa383446084a9094a1b2a706c0e3138210f423085630c66007476380631f9629849cd801f089e1d243b18df504324e849c74df5a6762cf26a8d39911152f1658d81fb160d097e5b68b7b0f06097a4e0d37f01c50bfe85f83b884bf2db45bd903118e108a628e852b103d038e11485a310c201dc05a825f01c62eec3159359178a0bfc1fa84a90b262f649078e4885ff1bfc5ec40e381c6168c43091230b46097c43082291e9618cc1d881591b1a0f0c0718077016a0bfc5548e0d03ce270475d8470938312a42c993df1c910bfe7a58d8d089e27244fe875f00420bfc99f8785172a354212fc0e30452168c4308077016a220c12f9359206a0c8484a425f90c2113c7a58d8d1f96097c34b89c10642453400b49c1939227f43af80210f0a0bfc88d8d5085ff00843c287410eb62704889899e84bf21847a58fcb0ebe097c19091fc84bf3d2c6c690b50dfe37d2071c0e30ec639c42d1886104524b6c7a5863302b20bfc82c8e8700ee220c336844f07860fa4034846925be40e45938b1316da097c5ba52df97064ad496f4e7181c61d8c74380770b46218411492db1e963f2c7388321016a4dbc1dc81e5142e07ac3409332a6df113c1e192c7207234ac5c052db8b4639c41908e870452218405a862b0c5e12a425283f502be056436192db03954c5640586f6a5b720e42c9920f83ce4f7a071c5a310c208a405a807705fe3a1c73880e31e9618cc7e587670642483a131c22b06c6098c0f6520f8d0219fc98a51fd87720a0c9d840e386422184315862f07ea0564254801b1072164c0f393df01c5416682c8e87095212949c450598b4608a49e2815f1ce20c8474382ff016a1d9c254849526f2416434b9314a2072e046958b6ca0b321849074997932e275281ac8610c5618bc277815900d13a1e2d1886104521bfc7678e718b4608a49ac8f4b1b1a275405a8997907e00fc02089969503057c1e042ff8e921d0c11485a310c202d45408fc702c2440c17f8624982f4b6c46642ff8dd20c844308fc702b211a4034828107720abc11c82fe8c4b113c9ac866d0c492a063a182290b46218403b844f08e20fd403387511b1a3f2c315821f0cda1a0c3128681136b0c8437493330e5708dc00b4625937a008481989d085ff0a040f642298452168c43091230aae08a43a6872b0c4a11c403380770eca087c3af8065092a0fd42528565106e168c43080b528060fe41dd815f05fd1cae11480b51a7518963ac822885ff20dc41988610776079431192cb266509663c289b511b908a62d182292092096212fc1fb06de1f4481a8c1684b31cac73887670b46155c24a83f5094a159441b8077016a4cf417f87ed270a4dd431280171422097c12c82e285ff20dc2b28e710e56168c4308229267a1d9c441855707ea20cc05a905905fe07b41318eb685ff08ac3b34229816a168c73882290aae11c403380770ec6087c2548065092a0fd425282ff1501202e9c68b1485ff0fe440542298e56155c73884ad095212541fa84a50aca01dc2d180b50ece0bfca0187ed270a4dd488e8625050608a412f82e285ff155c238806700ca47f454088611d0e1894043869705fd4c6e5c08b6d164e0f6469542ff8d86072c1fc82ff03ca0e2c1344e87906e218450883f907712a062b288372679))) (q (ReplayFast.packedGroup 6 0x12f43bb4a51a3fa294478a4e89873e0ae462a83eb02b21d54073878120722dd436b831b077e0eec13a83fb0ef23014621c9f51469294633683fb1d12310a398c7a50c9e29421cfc75d073e1cc43aa8b17170a2cf45bf8b7926961efc927439f8eba1d541cf8b810e622ce45898b7b0f0a2dd43e3924f8796493a5c5c5f317150e7e3ae92b5251a1d5441f836d1c6240549b5839f264d4ace07a803e873f405420d859d0f8e20fc1cf8a33146a1e146c38de10ffa0914692459d96aa101e46c8b46873f405420d91fd1e2a4b142048407107a17fc3c28511259a16842ce92b3073e3e0a966cacb152e108a963c3130e220d3c37186e5281d4b165aa88d9202a2d1a960c0e71b8d4ad63ae8731251a25cc582883d107e172c1b683811c622bbc5978b8b11b22cb294fc6d90e312e2e2ab8b8a8a2321cc2888a031b0e34ca94ac5c9093a170a2d7cc9d189e37742d78bf2a51b1cc43aa875d24034a343ba8b03202a4f4c0879201107d4a365829011163142d62ab80e12169483e1e88307074548061bb838115d946b62ab864b27b938c6189855d1bde1b8c3728701281e4a7a4b9c70500ed1cc63aa82b90e0e1bf43c08e310e621d744b9806509e613f427b920116262e0c5bd82f3235a305a900d01527c925ce3dc90bf266e430403182a7070e25cc07285571bdd47f6073888ca35b19b431688c10d8217e49dc518b970645369e5883e9cfb05641fc49dd93ba46b251ec697230d18863f288a889530fa44f742b98eba0ae437286210dc627440b088350952193c66d888317760fa43408685147a39f2310c4a9057220d437186e50c4247343ae914ca2cf12f43bf514d96ea193c66d864f177619b434086851b260054110840b252918863ae84a90c9e336c81c42b98eba12a405a87110eaa1fb43108a170c9e220c1f583e9057201a410b853b03ba13fc26482e32257103490050958c9e220a73ec3c11cfa4a5251ec40b24c50b8e19083c105c6057c00b4973864625ca310ccdb042a27ba276c56513a912a625484ed170620f480a92b489db12a45c18621165613b441986e30dca1c044e89095107e019c1b690c089db12a45c18621165602d42768710941b313c8fa4621907e0ddc3ae8b1689531d542ff80e71c6212a436686210cda3c545198a31146a361c4f88de1141a29cc5558b7516f62e048e680e31b261e1404e87770ef21fec28184d9086e131c0eb8998941b1c0418a883f06da0d3c3ae86e30dca02a41b690c88c430c54073862116f62e048e687851f3a2eec1fd863711ab28f444646218e021b943718833107e0db48608067212a020403e807f0eba4c72254ce310eaa039c1cd80b50bfe1c4410984a90cda3c545198a31146a361c4f88de10c422dd45898b7b1702038c80487850dae305c3bb87790ff60a3428184d9086e2352314c9811289188605a8711041a4dcc2b185570aba159447d807d269220f2254ce31016a1c441068215062a1d542768b7b17021e143108565095118865c0909513aa40d484a89d5062a18dc314862110ce113451284731b0e038a276c20d042a13b42b185570aba159450644eda12a13b441e50b5a3c2165a84ac31502c218a45dd44ed8b96090c317862b02b201a426584ed008600f42594e318eba38c282ccfa90eed413e2b190358c5e18ac0ac84cb00d140c66d48b7c9f5318dc25e862a9f3b05845dd90850485097e12f928c9ce305641d84e318eaa4dda5cecb9d010112be36384af0d89367e00a8f9c848719341214d53a2ce085a695c64b0b1d1c9e92e872693bf42148f049dd899a020240bc4cd00311c9e12f85c88c5318d427890bf0b4735c41df82d9050912a68e688390e22158c10689d487630abc1fc425f8dc61b9401f40e39a662dd205ac0770e9a038c32780b500ee0ec412f885d11564b443f487271a32467c0718637102e12a42d191b508be113c4ef875127c912a697085630032057c31a425f81c6193c03b83b101c618dc12f882f10c2168c21d8743263e117c22787490ea24cc44ef89dd25d6219c31493bf144a36b46388d7884bf01dc1d880e304be168c2b1843d0c6a060c00e8163034a1294254874926d1097e07183b1016a34ac2ab91e104be34ac2ab8077076218d40b08bd9106a1104374933c9a57205c07184f9092a01dc1d88637089e11c425487490ac6170497589df2662219c5128dad259a31c44e0c8d91685205e3a1807781c6193c03b441b968a23645a94077816a354c69d80e300ee354c3b2875f089e205c31b93311dfa4ca40738fa9146222349c892c12702106c69548179382038c27c80771aa61d943af84710ac612941fa8495076218dc05a844f10c218d4328815f00d21fb4296801904fe1fb49988efd1b3e3ea4073881713ca280438d822105c60b949c087fd16d5354e4e0807701c613e42388563076218dc2278d5310ba21849798e31033e4cc499393f31b3e10049744e31889e01dc4e08d5301c613e4238856307624bcc3b1885d10c239c47184d53938201dc07184f908e2158c00e84ad095212941fa8495076218dc05a844f0c6a19446a98725206245640b181a50d9222dc9a0883d107e4f9c9df503181c613e44e0807708e2158c8958bd89aa7038c27c89c100ee11c42b183b10ca20fd431a801d0952129424a8637089e354c0b185c1034a1b244608d9f0ec6) (q (ReplayFast.packedGroup 6 0x1eda14bc9c11fe60ae41e98767052e4efc41e42978bf2011c9c78efd052e38cc9668e330a760f9c9c780470bf2193c42c84b3091e13fc3c0887927324ddc76685631be64e6c6f5448f8992132c24742978c9e21644418781278e083c14b939983de083c37a806913ae14ec5f884b30b3a3cfc20d538f8bf20e4406d81c91d4d3fce4e082b907a63fcc3b353878cb227bc71992f7841e4f1a950c37f107d3fce95085df0cfe3fcc69552a18aba177c33f8e69021e398e731838525ee35b422386eb03c22f8a4e0c9c107a60ae40cf883d107e23049e5837f1f6e2c045a6810f0b9a2d6a5c5c55727ba037c5c592a123c14d8e29787fa8c9301544e78648a433158c2b2921893830f4c46082b9033e27047db9363270e4e366bf8b20a70f4e1c9c4cd7f16514e1e2d393819afe2c927dbc5eb0c96155c8d6867d0b1e0384252906a93830f4c15c819f138219fc20d941d27024dba4e0c3d30572067c4e08fb726c735fc5914fb793820f4c15c819f26c62d0c7db8b20a6c727041e9936f05720f4c0cf9381033e20f441f85d3021e40d61b98aec93830f4c15c819f13822eee5a2883f107a0dfc2e68af9021e2d4a4e0c3d311820ae40cf8bbb206a2dac5b78b330f8e45cc4e0863726c62d427a6cb7d1e9a2cea81ac3d326de0ae40cf9035270323649b4537f830a061c1a6503587a64dbc5dd88c10572067c9b1883d0ba640d29b1c5df0aba1b0424c85c09cd339a49b1503587a640d4518810f15de3d3457d50358c6e313c0878aef18ba2bfa5ddc3d311820ae40cf8767206a27045a8855d0bbe2eec9bb90bf278d40d615c83d3033e1d9c460883d26de172c2e69369107e15741b6937721822eee430820f040a090c81a8bbb28054dde326853b0d814dbe5a385a716954da65aa85a716b1385670a887ca54346f403b52079e764a8446143d387a62e0c3b1920685b30b641dd5367860e282a9acc4bd0c59353e3158d4f0c6115ce64c8c9d0ae625c29a4c01b01c90f4e3b183d2a68b35b41918838a687155c2c75341878a0dcc213533d965e0c1c58e4bbf863a2efa974cee316313c661988580996742845ca89e297bb0f8c10783150695245e04084ce902338cc44043d387a60ae4408891716722c4c5b68b750fa2371c519895d14363c645934917a09220461e982b916da17fc5c08bdd122e155c2ff8bdd0cda1e2c5ba87d122ee2ce4430881513ca038c239881097bb2dd43e88adf14e62f744458d8901c5245e5a48b1305722db45c0878b16ea1f448bb8b39122e446c6ba491785722db45c0866d0bfe0e6c4308917267a2d5a48bcb7516da1f445c0931f0d9e2b7c5558a730cf219ec2a1891708062e644a08cb304fa40240ed8eed13c932ce3c5877923de27cc1ee8dad25d1245e5ba87d116da1b3c56f8aab1966301422b8a331462361c48d89f11a4a4ac4804891717314cf65ba87d10aba177c40a92f713ca4cee23980e29f3b0c8c7ce5335944a05cc873c40321cd4c8e3ed84770e314c86206840b1b3d4c7e7d98b9500614c7618790989f4300547d052f38a0a1c62976ce3311054bae15582fca5d33f2446452df844a1f7456052db89d61bca888c64d09fd343e01d80390e390bb61768d0e80b70f8402d4d2b8aae17ac6954d95889e365403b4d7d854635f2873ca0522210b8e43082e29f93115c3cf86f287a70f4c6f68b0e9e33216432788bd24213b0e28690da87a740e42ff87d11f9237b45278abb07a6222c41f8d93146608846c38d33107a172c5ee8b1506fe2bac75590e697bb222c51889f1189e28cc6d68db70e463b0c68d8bdd09ce0a640bc850b1e32436a1e9c66d25b620fc1bf8aeb107a172c1e990e7a7ca155c32a90e6a5b719b43e88b15107a20fc2e5836d259e279469984730b424bdc58452cf8e0620dc41888148e0732646278702922f25fc4a089169f930ae47e452cd89f601da962c8bd11093ea60d2817d039538c629f85df0d81245e48b8009098e1ddc3bf878f210538be3259026902b27c46278cf31f522f72408c557186e14fc2f5864b204e205440881a502fa02d40e584b30252164215cc75d057238c45bc875516fe1efc42c8b85269617fc717924f162d38c615c885910c238c45ba8b8116721f443aa8b7b0eba45f45894d298fa220c45128a1f1b0e307c6948cb8a45b040423f8042a2fb371c179917d14693a26033922c9c6338c43ae8e88a403486c7eb93c69d1325cc7448b8b232b20fc8c5c37d06fe2baa744c83f27ca0df41bf810f15d538c63ae82b910c21d5490042b98eba0ae21cfc0d921c10ae615c839e94a32d6c46c8b4c85730ae45288b82873f462c15cce3105722ce43aa8b7b01ce10046e38a351472378446f8e89164e1d741cf5095986a1b8c054439f96f60e7c4b98b1305e61ff440187810a5e42541e18e33084e10ac32c84ff06da0dec0dd84cb258e2bf410683490bf204d407a89d49d133c2c3ae8b129c630ae41cf8973268a0c4c718838504260d3c9e383ef1c66315432c871110661b8c372939b0152132412e8c35232a329a422d3bf108938c69a28a51a02a196a383cdc71659196e41f836d1c624f9215cc755073e0ae43c086fd18aa1ebc38381590cb60fac7448315142642041df933504ea4ad400b86810c5a12f452852b5810a1a1470d4e898eba3a22528c0e714a228c44f8877aa51b) (ReplayFast.packedGroup 6 0x193c4588ce6a1c3149431650d796a61efc5aa50af87da4bda82cc18100d13fce32788b121ae339a273c4e725b53b261838eec948f0e1c082465b9fae133a0d2c077034a291c80a903910ba196a717c5290a4a11340404deb966a2cdc3c2841a9b8b081c0f64d4f83921b0a67bc6d726cd2b5642e8529236d13c60588cf70c6a13c43174a478eba06922d4c4bd08351646241937888371b5c76441a580ee217420d81a50b222b542d493268b2301dc42e83d3083606943b385910b52353c41e8a470b392b066e28ac0948f1ef46f588a7144a289c17092810c4e105c6d68de1002a38bc9d78a470ff5398e82c88669bd7229c1709281082e3fca6a7c85d034a147c29487b3016a398a5ddc17d1a9d164603b885d0836228a0d2c64b186e4e5c25781a50b2116a642e88a705c221742ae85a9252a2f548db9154883737ac20d8b4b107a4c9c6bb85cb0aba3cc457f441b9bd6106c1e99331107a01dc1e98767107e0db42e58efd1776217485788ab0f7a1fc416a82df21c24de49218cd6a1c311cc250871904d227940f78c99189e4b2463f933f07962cca857c83f06da172c03b83d310ba43842ce93f319ae4efc3df8d11008e4e3c8578a2721321ae44fa928d1a9d438603b841521c146169ed80f906260972870c55d0b8642d60819154a15f426409c841522a942660d481b302713fce8d58e2f1a213c4e433886b07964572732c4330e3138be00a8017215e26f26f5c3d3093b1ecc05a8d2a88370f4c3b387b3016a37ac29a8e2f083614a4731441b80ee0f4c71785351bd61ecc05a8767264e106c7328535010a217429684f51a9e12740be86c29ccb1484731c83d1ac7172c8c293be883718dc35a8f13144a361c41e859d08364efc6d480471ac538be2ae84831d5137ae1e987b3016a01dc42e80850b23155c3258c370bd649642c84d9580ca13f46a74d1989e218d21e9c3d300ee217434188b7150a34624eac8b713a935e63f388a4950b217420b8415147a367a507c4151b3d27e61bb8a4893bf2d2c2e68b5893ab1a0c71749c1802e00644de461d8c3a277a1e9c3d300ee27044ea876327c9275642e855d1d2616a42ef937a938301dc34183d31c5d25f63f38947882a22922d4c69303664a521e9c8b700ed0b1e03190b4857303dc01f429793d237843e58ac105761ff2131c0c104a501de15c807716e22de41e98b7f170627043b38263229a193c5c182c70aae4f7414b42c78b52157433f85df058e39a473145a9a6322d32163c3910bf2193c42c93e11bd613cc7194297a5422c02131c0b5229a34ac5a687bf0c9e216466d92ed110614ec27f84bd219627cc6c38da9107a236423985cb26162d6a071c6550aae2164440887d07ce38cc27d84f32736438203bc2b900ee2db40718117a5422bda071d38d235a35e203bc29700ee270442c864f1b2a0a5c5078afd00ee2c9c5a480c71382193c1e982b901c6392c5bd878316ea1f1c3678adf155629cc42c88650ece08fc2ff8371022e2d5c9df85431cca30bc1eb81c108aa0ed41fd8263058e251a131c833106e158c2b289d504ba098c54293ce876b25f46024117a7c23fcc25e8b392196310c6e340e3941e0ae41e98767047e270414b8b7b00ee2c9c05a8afd1a562d240638b750f8e0dc40718b39060e0f141da8dc681c7193c5ba87c710b2038c2ae867f1fe6056431740e395fa34ac5a480c70c9e1e0c5ba87c70d9e2b7c5558a7310b221942ff8b57277e150c7328c2f08aa251c44191f30a7613fc25e90cb13e624246c381170b52038a4a3c5431b26305c60482bb06120c2c4a342c787ae150c1b88b750f8e2b7c539866d0cf618ac25e90cb13e627e44d6895d1b0e376446f816f23a6038c1638cb49fe71e0c2ae93e10cfe177c25e862f2196057c4f881cb14024d8c3614fb78d9e2fb412986f29ccb031c3678543185e115c3e38e65136e27945008d57196a1ff415d82f111ca4c8c4784e6586e2031c6148c9d2112017c3244a0f938201dc14b864f1afe21645078d958bd619f46958c399f823f1a508c379107d283e58d8d7715d90b1e16390988c4b2c641bc8aee891f3624661429787a618945bd878316ea039c15c8767008e01dc4e088590c9e17e414b8dc718fa301459c866d07f6043c1c5831b141e0ee48f9853b26ee21e405a84ff091e12ca507c275141e28445ef826913e608846c38d248c4b189405a8d2b1b29189615c83d30bf227043278767008e21646ca85570cfa30e4695883f08d2117c7df836d0f6e189415882ad1be708ac1344297946628d46d68d871bc20a5a6cac077021e335e6bf8c91963613b646c8b1c852f1fec29786cf0f8e365466b426586e62c8a03bc2b907a61d9c03b8b7b052e0e1418989c1270e1e0c5ba87c70d9e216413283e71672371c5198a311b5a27c46ca86f50eee34ac0f784bd1922502c5f1426585720f4c3b393c707a60ae44e088591106392c4408b7b0f061d9c107820504ca37cc03486ab09e618ac8dd84ec852f0ae41e98767008e0e4403b8b7516f61f1c36789c10f060a5c7db83e71672371c5198a351b5a361c6f08e649f6f2dec3c1804710b2220c72585f9278e37ce5ba86cf03de083c37a806913ae14ec27d8bf1267612ca6f5c55d27c219fc2798e6923b61eda14bc64f138101de4e082b907a61d9c14b8fb71a5601dc234887925ee)))) (q (q (ReplayFast.packedGroup 6 0x2cf4580934b22b542f6279870a8a9f084c9e3454d8a9e15327a6c20d217937ae27c870a9a6b17f48c0412f827e33340978b7716962cec09f8b29060e0f1469a88c515fe33bc4ac8c1f25823d345c24cf78bf64ca2097c13f025e33361c48d68825f04bc376813f0bfe34d466688c5267233dc5778b2d25ea2cf458c83d91bd5318606385cf135a25746308ac5067937ae2e78b3711ba28945138a1f135a27d463d8c61178237aa67bcccd1a6a33da462c5fb118933de9ac933b19ee4bec7bb93510f7e45da67bc30726b233dc07393191b8d4cee5928b2b22a24cea9accb7916e6039c99d4cf7a7a233dc50f533b8f0a45da99ccb3f165e297c5658a97163a2d6c9828af2a6530e5c42a530588024c12992c8bf21854c761548822a6333bb451852e1927a28227bdd367143d2b160f78f7a94bb29745124701882e46aa097c701025e43d42ae917508e617842e18b6f16ee2cec09f8ac5213b2e145be86fd274a330a562c8bf0a7e427442a412f8e022d2c5ac854316ee2dbc3678b3b027e33345c2812f1e9a28c477d85f717fe2ca2097c8bf0bee21540978ac4a58322d486150f58aba17842e1917510ba22d48ab4701a5c24b042fb8b69166634d438088b516e2196c55a91768e032ccc1e58d3516d204fc42a836d15ca0e343808a4116422c3469d83071fe20fec4ae90f4a58334d49608b3525ce333645a8ccca58317dc69a813f26322dcc3ca83cb10d2289450f895d183e4c7445a92c116f14c161e5830726094c7642a8ca1071a502298cc5f71a6a04fc98c88b50e02214298cc13f10954b8669a813f165a2d145a18b4726de1b3c3ca8b4d0796217445a88a310d21ef45128a271b5a361c6f085f70de61c643fd844f08e614bc258509d825e1b243608189034e072a69ac8bf199b04fc861412f917e14fc66686c1025e427425c843b25c12b1645f853f0d921b040c481cb010a020c5628d348de31bc419d4e75852639d41d2470187120e34380530ba6de2d0a982c371018e3fee7fd8172a5ff150c96dcee325a73bec5184e5f862615942b18e5f259a2f8a964c2d50fe90396055817f01c94b1e00f821ca52b2ccc582928f163144ee3c18b20a07b356c58146318712384228cc181030e386c31885190d8d0b1e08090c8827f44ec09f82c710b222ec3278d45095e40f443e528d860e40ba6cac8591176193c6a2887d1c6613cc27b93cd1b2944ee09f8c6f058d41de3c18d5b20ee2fb2556c7831ab51d6e42c88b9255627bc90842c7827e1d6409f8765058e2ddc96d8b7316d21e543ad885d027e2cd458788b511461ef4927475b827e1d941638b3525b62dcc5bc8b7701ce1e149278b0e858f04fc3ac82c6893b455400a92fe858f4b6c24e875b10ba04fc16392db251a34ec45a83fb11461d945568b3b16de2c54594933101112ab63de8aad16d62ccc5868ab5249d2ab655692950f2a44ec58290a7163144ee89d854307961e543678d111cae28946d68d87123631fc38d830704822c0a94ac6cf166e4bec5888ef316494a3642e813f0aba4a542f2810102061704241847f22ae45544cb8849082a3f0a89dcb1d060e44ea556cb4728022cb23adc13f0eca1d6a4b9ca1f10dd1d6e96d82c70e031d6c0ab92e70e024ffc5b8475ba7ae2dfa380c5a726491bf65be87c71709196e5b587c716e10e7e3728aac858f196c2ab813f07120c4c94689730eb60b1c37e8e8923c201a484b839f0b1e17d41fb834b041a432401f84cb279d1bf638086fd258d4a3609f865b25b648663d99065816a3d962ab864b0bda163a32dc13f0eb2196a619c01725a52a7618b8f648cb704fc3b28a9d16de1b3c96d8b7d1866196c5c287c70aba04fc2f293310b8211cc66089e519321bd40f7838925912a76619865b25b64b9c8328b6b16e21f1c96d865b16e24cc48bb465b827e1d9442e855d027e179494a85c11cd2394c241847f22ae2124906865b153948360548a229b230aa41558350986704fc6198d9118db22d46364d91a5b62df409f8b850eca2c549989391012930ce96d87b3266202d461992e720ca2dc49469176986704fc42e8d3b116a228c858914517aa147c2928d9107262fac1899219107230cc3154d919b2217dc9065065827e1d9409f92db20ca4ca2973d2e71679270600a89c0a5cf4ce459b50658712419296dc75f027d4b3e2fd8d5ca59b077402050658fa20c4c96789e514623494602822107f64192964cf791c213a0e5a58b2d16862d34741878b22ed40168028b2aa51b4b9c5b851b38b9a2d1a673c5570caa339a32cc85d114646cc45341a58f5e196443e413f827e1d740d251b395aa4512729c62b236618d21e9c3cb1ab6394c43641a5834a0f4c982807707a64382881c30d263904fe1e98767047e069459c8b7b00ee17fc870813e945b0c1c415891912a627d46b7841b027a4d62131c0c904c510d65eb89fe827f2db43c18b750f7e1b3c56f8aab14e62e0468883cb1cb62894513910304b20bac1788dad1bc227d413d8c7f0ff6106c27084350a06436c4ce892b00aa046400681ff07fe04fc1858a2c9eb325ac1d24a0fa526283c45547cb9eb22d5a175c2eb0f96396a0d2c3d300ee43840d252818f62082c3885259a4b218d28ddcc5511061c4415783f0a36f084c1a050e190ba22c43278ff3216246dc2b28d45114e29848709144a36f) (q (ReplayFast.packedGroup 6 0x1a6420988a6834b06948f940618f8e41e43cc879705e60dbc3678dad1272361c37b806119864c8c804843308b2260c4c588f111860154202830b07ae327a83cd0791ae935b66b68fd28953218443e84a910fd440e2fe8cd2a13b0c6c1b2914706d540b61c78fef8bfa3fba7faca3b1a353a0e9b48b509b3b4c2c5a6475b8eb62c6472f812f0d061a046ce8b3516764b9c3af8e828eb73fd472f875a9d0722fc2fb853f10aa42dc8764e5f871238362fb89d88eb73fd43ad8e0d1b3a2dda706cb69025e1a0c5bc866d1c191d6e7fa8c6f0eb5367642c88bb0c9e22047198bc7025e1a141c492cf1cbe36723adc12f0d0619b43ad8b5b16b238345a8475b8dae1d6c2a1812f0d0619b4741902d1dc628cc51a891b1bc20c3c186910314ee2abc5b78b7d0dfa42742fb847708ea31044638b1513460bcc6ad916990061e5c29851039dc628c462783cb267d40b60978683170a0f2c2fb8c4128313a0e45f875f15c91d6e09786830cda2d3474188590eb6193c45d887d168e1e043e3906d26c53a0e09786831d053fd659186d7025e1a0c59586850d023ebc15b8b1d164619b47fa8b1b0a862afc52992e9146637e457685cf22053fd609786831656100434286811f5e2c8c3368b21205a2ca442c864f117621f46a287811c720acc0348187200a225451a8de11fea2c9456e903ca20725ec48d85ab1aae440a816d1690b4e1e046548b249ceb084c3ae870f1e9a470423093e89a6b26b42bf4c5984422ae2398c4a30e621a0c59c8b4916ae150c5ba866d0dae4b6c5c14a0d871649f2251c731141a128c36b8b3490a717dc62c44a3904e1a0c3368d35117635141e184a30dae2d145bc8ee30eea28cc4ae8cef10a62be269ac6830cda1b5c5bc8b77272645a44478a3112ae33ae3b8920e941b1cc4341866d141a2d145a98b3525fe2de2506c7310d061a04342866d19d646ac59e8325141a216432788bb10fa220415983f1030e1e0445d8b3d0bee3fd43658b370a5e1f1c445902d1469283659d8d35166e1f1c4458a0d146134d659d8ca90f022e8450f8c1f1aa133ae39886830cda39d445d88590c9e21f444082b307860c941f8818703164b9445d936f060e4ddc7bb854325f61f1c6758775146634d44ae8cef15e54dde2fb936f060e282c4ac8add259e0c1c42587591e464d429b7cb4d168e10043e388951472237c7ec936395ba2c1a972c8bb10b2193c440832510fa0acc1f881871feb17dc7fa4e758e621a0c34086850cda0c1c2ff8e7525ca2b2c5ad8a5f152e2d647728401078a190c3228ee3146628c44ae891b189e255c2a485470ae20a4c1d1833b11d20744465535f99de2c02972c543060e4b945058971143e28c468893c90f0232a496d934a995322fc3af853f19514d6616a8822a6a333bc57b4e75860e2b1c52d8b4d16960f14772840122d23b8c2758a31189e255c73a44a389463bf26bcc4151af14d3e6ba8b109b3b18cc6ce8a60a68f42245805343802a00649a14d79916635e29a1c017140d4b965ac92ff17093c8e1e2830719de286c57544a391721d4c251884a945b27d448c4731825e2dd436b92e5025e2ce41838b571692150c5168b6d0e623c8a99dca311b8d3c8e5bd8b3916ea1efc870891b170628cc6e34a2da5ca04bc59c8b571692150c7918b7b0c9e2ce45ba878321c228b42008b829e47193c1e283070a8622f450589590a7e33bc79186c0a5cb04bc5ba86d725c94ce62fc853f1d614cce47288e91186249c060833706764ca61b78200950b217454288a6a5cb04bc5a48b3917020c1c5ab85431416287c8fa92e4a5eb0ffc6b752e5825e2ce45a48b57064a4b945c18401268d4b965bd83c50a860c1c5058a1f18ba18dc4ac8cef15fa14fc2fc92e4a5e303242bf52e38f3207f45f6517d8f8245f2923c103248d02563c18094a30b490c8c24cff917633fa72fc55d1cbd0b1e00d82c6a39710548e542a5836e0a928dcc7552371413e430904ea55721847ce52398fd648e27adc5451eb546d642e91b4a34b0c7c8d25211917a4aac6239210944320d45105073812641ca960d385269d46161c8918499ff17b467f49ab88ee26aa163c31f058d168e18a85a2a563020c978526b8aaa4b8a88ec0192239472e3f5926a854b020c152508180ce472a30ec3152101186e30d861c973b39fc5ce472590ba1c9217fc06705fd3efe2c68fbea55b158c9ec5133863a44ca944c32126654a0636b92b0a36b1a4c8da51b1881e46c26ffc3071bfd391e42c8e469cd320dc7344a3d90ba28f24eec85d13b91c9e4198726a4bf0c1c9d35235a6be350a90bc68f242d35263748d48a32715548c94da78dc2369a916c6892511470e27e91c2a3471b948d14e3b90b638ea8c0c6e525013fce3418ff29d8719549a141a590b20692398c8590e61136e26d8ec2a2b71a2495650db862e48d266dc85b19b53b4626d90da9143228492f45bb8b763b4202bc2b300ad3d1e0478091085d38963d2887c9b2b10046e38f471add337643c8e9b1c6527be27987b68a3317942e1922d0b8104be09788bb025e21643278d951a8a21f41598e390a320fc2251c8b910b233743d2887d13de0aac15788230946389287ad36712b233ba097c13f025e17844288389025e04fc2f0885106da212c45f90f51ef20e340ab915b28221dd499d515b96562cf41838b4d1656) (ReplayFast.packedGroup 6 0x356c58b43319b5a1be4198891a8dff2d349a38b5a843f046c10f82618e8e4c9210fc11b0e9a35c419088610236087c13089b50106057c3f983bf03c61cda130c32103ba077c39b8cf70771087e08d8d71131617dc428801b0952218437f821f217e0f941a190b70c9a14ec4da92c11c2e12ea10fc01b04c2087c3ad89b484c30c8411691a70fe60b5476c8cf704c239c237fc5f7003e006c254811b0dfe4f24386870b04160ec42488243030e1b0a6b8c11b0e9a046c6b8898b11ae3baa834c4910d85235e430816111ae350a75dc0651d753b1e36887c1188539f614083be9a3339fc5ec48d79a32235a6b8c5630aca2af26b6c847194e2f5439b4cf785c21fca644c7c10f061b44621c7771886223255ec04100861ce2540c5250a423522510c019002e4dda4c5c7390e6a0b7c3f948fb90c21cdc11b81e31502478a423c739226e1cd237fc7410dc21bfc106938a8eb73b74318c0830fe513be29285210e6904be3168e1b09de42f208dc11b0d0604bc2078d3a89470e545f542e38826104470041e1917e1d8467b411b823619fc09785e11b2e0b8c62081e085c7046c33f812f095221842ae85e10b8645d4251848308fe1fb49a28043064220e40f581e7257a4554205832110c20b8c1dc83c1055639f2251c8610aba19fc7088518823720ec08d84a30eb5117655e8afe834b2184644411b8bee324c08d411f8dae1de208dd3cd023e0c542fb8c6f07124e144ec845d07f6102c9bd86810a6a1fb499881a508fa046c5bc8b7f16e22c5c3df8d5b0e06280208dc389062a47f45188c4f267e219c1e1863706960d3491a86c3259a41a408d8bfa88fb2e145b78b7d012a2c5222ec5f7071221444ec8c6f062a0d8c1b28d71217e0f8c326853b013634bc1a780f50236211c340939508ba132c3d99110823f047c1fd85f719aa23ec4c58a2108fa18c2510c8fb131617dc66a8049023e102c20683fb0eb235b45108b7916fe2cac58b934b2225288602491fd1462313c76388670c6e48d451086810a6a12e436185211f5218b2510c01914413b1e5188c4f146626b48cc8ec70a6a12ec2278785168e2d5480b8afa9d8f006400b801523ea00826b6cb77170a450c29a84b908e64c32510cfaf002e3e8401087c121c923ee2fb8cd5023e0fec6fc92cf11764cc423e8b7916fe2e145959113162d11f699880e704be22345188a35189e378443483d9207a2c9212fcb7716de2df459490791629069629a847d102e4dd208fc1a510c217dc66a811f010623ec4c5863101ce097c6b6810484bf4cc404180870bee335418d8861255a0dac5ec822105ae0ee41e1825f25fd262e43085f71176193c44083eb23e614ec83548fb86362184967838f11760d8c7e1822105ae23ec1dc8bd907864cc497f941901ce097e9cc8a2116e62c8c8728b0e823f17dc66a831b10c2047c12f9385223a1a0429a92ab020a42741b581591f5208f40f283f90d86079c6fa8bd884bf218425486810d0a3b1c9db80170dd62f6208fc5f719aa0c6c43092cf118a0e3c45d836306ca4e1411e8cc703ca03d44c581e70d0214d41e18bd902b2187c9bc86c3016a047c99892ff283212cc0738473273221a45129077144d06962fb87591bf24f34024884b034a021c04190ed0d5e4ec20d2cdf9034a21849c2825f1f3a1a0400a425f834a4e1443085f704be041484e92ad1f52187c31193cf8a6a1b0a9c2c68527094f362fb8cd4a7934b949bc4b9d973a11840404c89864632220d2c64f034935c618a88611ae20ee40ac81611afa3e42739ce73111d4f162b383c0a7830aac41153b985fa0a8415583b8843b0ac410e4e718106021c43082db226e0f041dc8e7104d9413e6a1828304fe413c03f53b78b764ab29d8c8612556097c08292aca75f1e1460b41a590c222ec0d28880a74f4e9438584f300d13a0e7418b52957b2be457d85a715ed262e18d83c10506078c84e8abd1315097e708831b17b21b8c12f4199833210a29d2c70f05621c2a9c2c15f10c20c6c20683c1210a4aac1dd8243209e01f40f192b5157201941fc44a990c222ec3278d4509520fac8f984f7178e1b1c36093850bf6072a97fd33125fe2daa92dccc724b545ee5918b2b165245ec59048e794ce2a7c56988e6a74313f43dc5377808600fc2e452e981fa0e3c9bb8f1e9ef310649ed4ecf85f208bc1384e118dca3b3a16cc2d9077d0b1e411881905aa0bf20f0c55d10c20c5441c8f7907120b1c70881e126de1b8ca028d7d01ca4ba27f4c3951fd14e6e9cd8bfaa73f179466a539b994e317a922ccc7248939761c68e5ca29f18d48a7862ea7332ca45be928f162941de6c38de119824e62318cb7916e22dfc58b87bf251e41dc59581ef0c61110625b84412281452e18d840b22954c369868d32a7332dcc5568b0ea727220c27f91f2a27744ec592538f871a3b029c3c2110e194dee205840d2239087e157821ea6f30acc1fc4c9b81fa326a7bcc31b1ef203f41c78f1f0d2244ac8645377994e0d9a9b7c03f00820d9a9b1c3fb11254c2e3818a308867218421952ff96d22c34a0b8b6ea5f7103c5df52e986920efa6cecd9d16894b9603292e48dff1c3438784fb0dfe4b9603187b8a5b7018c10a8a6ca53f1e9c7285147862a42fc860834d042a036c0344e01998e45547004c9fa10a0a124c5c31b06c5116623a929e8867))) (q (q (ReplayFast.packedGroup 6 0x38041d6c68310ba229c3278ff30a4a13d41d68d448867394c32782e30d06217434b8433002a3514530862d178e386a729c68310ba229c32781af26262f1c95a44339fe60b8c2194d7191623aa44e4472590ba1a0c207922b0a4a14a439293e0939302d499344f1841a1c32097c683116222dc42e812f222a35c431a42e390ba1a0c1718443882a229a15ac2b51d2510463f588a285c7020c341885d116e22c4278855d08862e045bd878505c62ce46888a2713ea10544e4919f05be2dd48d2841b097a457a171c4f11162110c5c088b716f61e14341885d08220b8c7298e6716ea289451387bd0dae361c4fa8777097a4f848c68724a09f1574341885d0c5e485435a85c09ca7413c46e83151d0d110e278855d01061a0c42e841513920b7c8d2932d1ca6110c67e85c0a7d32d1c6bb8afaa65b1a0c42e89c905be4ac69968eb69d53043c05a8b4b1aee2bfa711c4731d51291e1e58b1889e302d47118a4709e24ac43988b26a56302d466b44f190ba1a0c4e482df082a020c04384f0948f217434189c905be0b6c3de84151c4622c445b808306363e7475b83c1148e0db495893e9262e2e029f4c0b527164fa45aa8b1d14fe2c229f4c0b521be2d145a38b1b27cf4db4583538b9696437c5ac504f8d0636c446e86370786413a711c68327151a6642e86991c453e4644d8f90a67f00548a7915f002a4cfc267526d929616c2770cee124d94f6e0af914ea36b1ea440e4693810a15742468693099246d29ecc6e10e7e1cd279ec55d10ba06cc0d792151839288600a8a209a7f34fc27a412f8c5e04bc3168e1b106e1c142798c9f1e7a0f029eac54112e14ec620b92aca5371ba4511500390ba057c20983ba886710cc9d8492f94160c3c1869003061e0c34463800d125e267426f8279073a4a6c11353958fe24e52803c2f1200d10d63c187c504f2356c21a8bdea55b0c4c95653d391b608cc9e4927317c14f26119929ca55b03e495650d5807600dc86a8a96a4f308cc93c53b791b22a5a9d8c7e91c01465e37091969ca7021c42e8e53235a01fa9ccca6d042201a2278c313148e0dac2b284f0948f0c4c1b18a4706d54e5642e88aaa717217420a919ea70b0f1c4644bd18da22f42221c5630886457a9bdc7410dc2211a61acfaf186a3e8293ec36d24fa3b9a9a3cd11165900be22a802f0e453f8e39f8fe2a5a30e3c4814fe38dc245aa71dc7511fc527564408e3b10f902d64ea80b4a50708ac1b551e58466479290ad3470c6947261429066a35b105411a831d06d53f4e1c580471d9d34ae02390ec99cf015c8e44c3796de33045bb430190ba3f4a10dc75d2429058e20a9282816b155c42e864b0d0617ac61b901519ce18ac3d98d2b08d24b4470b80b5010a021c29a85210d8612e40be81cb00d246b402383012456086c0b153778a6a1484361812909654dd6108826aa6971d0c37093a4a68f1484221914ea68b42c40d788aaa67f0194265807d02c543e6106909aa09f217482790f8a64b1b846d9531193e2047a96cd2ed1c66472296bcb2511ba2ca2966c54d12e14b06167881ca55b0e1c1b24d399a722be2955c2fb041e09ca905c6e504161c328d3c2fb04e60ac440e5025882a283271dce4b2049205e71d88808d271a4c42e8087091a497440b51158dc213bc70b870b25ca4e9a889cb7d1ab62c52382c7050169086e00d83f3043544465be90cb16dd339e4588ce6a17b2db43c58b80a13b08c494e4c21943630846d750798fd248aa83bc4810961394e72984cf229e01948ac4fe384621cea151c315266e0f8c15183be922f10548ff4289863a4b6210dc2890435205e8af88171502245a775c56706d5272620a88aa938700844cf89bd138627244cd837b15213aee7f1807c9ce3105c20a92449c930dbc5754bc3863a2f0a723d31125fd37d62f88c409b7b391c76140e38aae195407188811c8e39242cb4d8d8be230fa34bc85d0d2e32ba6a1cb37160a2cec53f8b1895431e0438593308083010c020807f0fe61cea1fac48115410b8e208919e843f069469d886102361a0c45a8caf05c50696430811b043e069437386e907ea057c0db8be488831b8441984870bca11042e28851024a01221fac11b0e9a0fd240acbc71b190fd608d821f034a1aa440a86810dc21ba4373883510c217dc425885111760fd4396804323c605846c682d91e96133c25d90b71d750fd625c84b1007a0fd46c64be5810601f41918c9e91f72f9400b44a99b7a222a0d2c21f023612a43a38623034a2f949058016834b218408d821f09520a943a386231ada23ec55e8015109a069247dc7470c4600643f188d7117e1aa441046238a4e14ac39a44a9843e218408d84a91a860c8496c86231bea020c0db87f30e9a23ea6fac01705060f043a68d6c9a87046c3a68d42993f327c1e04d43823612a410f86851ada211c96b884d034a3baa46bc2d505a21cda354c6a90d5e212a426c2d705b61cda40ac6a10d4a212a254c11b043e14ac88a421f8236098408d821f0dc212a499886e90dce20cc430884d11ae01fc03e802113fa27444de87f30f82478c40a874f1402356c7d0484d8236087c37486e71066218404081611f3a350c31a85250a421d3439d8359109a1ad44284d719bea090a10fc11b0e9a087a68cd39916dd087e68c811b043e08e47214d1990c2346410f475b96fe) (ReplayFast.packedGroup 6 0x313c3688cf31a36139c19683e112e223a479b8fa28d2f1b846ed469390fa13dc36546838a3e14ac36446598ab2156c4e8413b81c20e542fa91dd027518a645d887f10fa16a63318e328b23157408d867f202513d61ec82f31b92109a21ac32527e110461b883d90c7626c21d6cb391bfe2c9a180c8bd204d0b8e42c8fbe837b1b8441c40b583a2140c29881ff1256269a017c85d005e1a0c45a88a3016a046c34b8411043e34ec34c8d71226e2f54419874d0e71065610a870c827f14d473b412f803230ca03dd155198e30d2017c683027e00bc03d8a8516f501ee097802f0d2e1a0c42e87f700f6298432c407b827e04bc01787f700f62e043c280b50d2e2dd43df850116922b7c5558a730d0621742ff8b570a8629844518b390e62065468884f5164e0c14187830d144a289c31b82431b5a26b46c38de113ea356c20d8b13037a0e141078bc11af60d3a03dc6970d060eb4870402f825e04fc42e88b711622dec5c08785005e1c9459c86931a222dd42c88a270d6a27d42d493e0805f04fc4588b81116e2dec3c2802f16ea1efc03d8b1305e6356c9278e5714022ce41e189f120ce09d408f407b827e29cc56f80b5169204bc45b8b7b11622e045ab802f16ea06543df87850a020214555868310ba17fc1718a25144e36b46c389f50836047c25e81db00f62ce4398830f164e06f41c28b6d1cea46dc419925880f704fc5398adf016a2d2409788b716f622c45c08b57005e2dd40ca87850f7e0b8c51389f5023e076c13a8a25083636b418285010d0621742ff839b081e3e7403d8b6d239a2e741158dc480f737848a9829700f63b44314827c85c704fc4588b81116e2dec3c2812f010a0b8c8fa8db11a222c9c31b8b39070a48d497d89dc837b454c22c89991da106563df86d70a861e142808eed1236458c50089f3144a1914321811f11ba344460e907307b639fc40088e5039a24fc146402f827e22c45c088b716f61e1405a812f0a022d2456f8aab0d0621743f488ab07f6103c59c83cb1a22287c515896711be065493c8b1305e63c2c213842b164e0db41bd81bd061e00bc5b686e11bde3d3473f402f8f0a34445138de1144a36b47018435005d06f61d283a304f205a20cac13f11622e0445b8b7b0f0a02d442e8683025e1fa4455840f1672344451588df143e259c5138de1144a36b41e583fb0a022d2456f8aab080e1f1493c8b1305e6380c785842708562c9c1b6837b062605a41d2830f005e2db4370870506023a24121402f805e347429881bd174d05a60ca81691f4900be3c28d1d005e31c22cfca01100905762978e02825f04fc1718d9f0d320b8c09f8d9f0d06217445b812f209e3cf40ae9344825f04fc45b82e30d06217409787f1141d04be09f88b1170222dc5bd8785016a04bc59c8d11144e3784512895d07962d241718d9f0d06217450787bd0b3e356c589459f882e08cc939925115fa2c9c219c30719dd04be05a813f16922d5c2a1812f05c604fc6cf8413116e1a0c9ca412f827e22c45c082e31b3e22dc5bd89c9144e27d4512885d0d06104c7ce815f0f0a473c45587bd080e04bc5b686d117be246c13a83050781101e5138de11ab61d44589413f8d0621742038d3f144204fc56a88a2827f101c51086970b3e2d4c69f8b2f0d0604fc21980b510ba0f2c51e88a316aa435c27a878519ae2374121924f1cae289441f8b0905ca361c1b6820f1cf22eba2cfcd3f0d06101c5108697027e140421980b510ba17fc4518a3d0f7a147c2948cfd09ea18dc9f58a25144e287c5158d8713ea237c46c86d714b62b1c5498b2d168e167c41e44f58a3e1494042868310ba13d45dd86c699fb2d142e68d3910820df45878cfd1d61288620382e30d0621746a2855d1d263cf45104d718d06217400c8017267d351669f8407016a0b8c341885d0d324d0c00c8cc722aa005c925933f106e0d9c1b690de9a7f101c341885d14c1348e3c8879311d13076341885d1cc5298620788a6880f101c1718a61209e157445b868310ba30749a28a210bbe164260ed04f0aba1a0c3498a211e7a05760d6815d183a337c9374a61880e413c2ae82e30d06057c3928a20880f298445b80b508661a0c2038b3f165e2d541e5878511ba28945138d871bc235dc5798d23027e335c5a990d7070e2ebc6ad8dcd26d6088417291389a4722dc05a8b3f1aee2bcc41f836d06e60df458e8b0924a249e402387511ce124be29887fa880f22dc05a840714c210cc1718d23107e0df446c85010f0a02d42ff8a5b158e2a4c5968b071a2228945138a1f1456361c4fa88df24f220f497c8b450f7e167e5d78da908b2167c4974301810a21743708def06260c0473f820d150234fa691c0b5107e0dcc1bf88d926862c6c9d88af097271e6c86e4a619726298445b8433107a35145a98d2316a9351645b80b50b9a2d145a38d23881e20fc1b68eb70442506c42e86831f3a36c446e8637078607944ee4b9394c21a0c83c4a61816a0b8c700815f14c2485c5c94a6185c6380442e841302be0c6c1e08c9f03c6348c75b49c982be1a0c42e88dd1b620f0c31b9003106e18ba219c2e30d0621746b884330aba3a4c4518f3d1442103c56a44339ae22724171868310ba3fcc32788a71ca62f542198c1d27c214948aa44339ca60b8c34180b50866298487080451c1e4d0a530ce5305c6)) (q (ReplayFast.packedGroup 6 0x35ce3d28906998f235c92a4c978a8a458a63ad10b1816431207bc47f01ed31a620a841723ca00f2633c955143d316e3388ea097fb197c44042cb91160b2c4474bc58eba3322568c85b1776315433283eb110128fe3ac8a1908da303c85b84bb0d6e3f542cc883318d1281e2e8884093fb13e45e649c38bc2375a4e0c417007926f66e28a0b12b20c941e28335137a3c8c5e249bda6a22d0a0c6c8bb0319267e04a8b0893370e241a648498be23b0a27ec58f0b2613ec3f7418d87ce216c440818d133600bc19fc655034906361f3885b10fe220427e8849062a006c0c680690c3a02ac840418d80c6063419f499b87ce216c43f888109fa212418a8a3f054e19a40348f91031a077c19f499785b2226e0ef8e7a91230e2450e4849862a0f9c42d887f110231543d88183113608342d142b58d120ad22d4c3ed10fd09b63c18b42825f190c3c8886680f7209c184830b11963cb447a87dd0e35010e2f5908c8083215c458829d0b5221fa01ec0151b3e04bc03d4021854209b200cc53f0ec612e200bc66d1ba100568aa801527363eba00ac8490086498c02088bb2286005c00a8019007a00848aa8cc71f421dd4179836f13360c6c1b587c107f612be4468f0d21e50106020924b0086498c00b8015003200f40109155198e21247d084af0f820e3c73788911b8e266c18d8ddf06d522461c7836f00420bcc5198a39135a237c7ec899b06360dac1fd90f3084e27f41e1885b110233fc31b9089140d2126021838d095d010e2fb88b50032005c00a8043187e267a021c041249600bc568854b116a005c00a801922aa331c02191251c022fec4cd8faf109221c61838c5a9093214c4e040438032005c00a804326f626f4663803d004245547008bfb133630847d745dba18a19c46b940418bca005c00c8015008645542e386890032005400b8c9724c600f401087c1008645542e3866d106e20bc2a085db140e04bc6638bfb25de0d9c9748faf07f60db41c68e6f11223e840638a331472010417989ad11be212421390f30afe0f0c85289fc8083006400a8017192e157456891550a82319c2ed8a07007a04bc0208dd72286500c31d8c748bb7176c758403d802e006400a8043007a12762fb8f9c825f12740978015002e00642e58ecb008600f47ce44af8032005c00a936f06363de224ec7f7093a3b2c2e5801700320054021803d10e212bc42484b71bae11b445a8041223912be4cb84af22861fdc24e8ecb181e006400b80150b963614a0191551b1a4e6c00c8017002a38044e14997a59e3b2a257cecb093a172c00b8019002a010c01e9155095e215c5528bb71eee33fc8f98e331e160fc2257c5cb093a3b2c6de88710032005c00a884b22aa010c5fe869f0cbe12bc9cb858f0b3220bc0958cfe90e3006400b80151d96127450c89bd0fee455466389971f422fec9b783691f5e21c41fd8e532285265e00c8017002a00f43b29244893b3b2c2e580170032005401e9155140e265c92585cf1cde3e949cd849c9f4b005c00a80191d96281c4cb924b0b9e0e3c7374f9d8ebe42324cbcecb132e365c09749979f3a00642e58015002e3b2c4cb915b0f8219b4021803d111628d46f08fa510961d643b289bd155a3e827d2c8490d5e12e27cec0190b96005400b8c97106e496a785c0dd039204ca765cd9f1d963c2a7bbcbb70cbe0acc14e4aa58a762a9279ec65f0b253c2e6cf883f0b96005c00c8015008600f48aa836d06e60dfc7d78e6f0b8a04dc92580df26553b2e8aa8cc7107e20dc9614eb18aaa325a03dc84106fa0dcc03d4d3d8f4a34f2624c6710f8e378c4454be98bd6197c5c3492b836a04142dd8be8877b177c62443b7877a20c41db40f7808e0e4407b892b00853aa618991c09d1316fc0da884698b30fec62c4e83890e363c7f2851f131539fe02484ba86ab0d641aa8957193a0fec68383c5060e07bc1d1833704ea02ec9ae86e903d92af646d848b04661d143708e432792469455e831d19be468c85a4e7da1da021476f8e798d821b2473bc189039539c629484b88fa7130c3e987769ccf1564233859700ae1c42731cacf005e2b9a72cd0712121394e3ca90a68cfb17b433e4e5187924e1270dd1e722a937167bb802f13a337144e88b3e9c1f3b2c5c24ddb96ba1e2c5b24dc98a7a0b1a6e2c9d11cb1235e46b8cd89af70f2c4364d718d121b026a2d08522920eea40bc85b0cbe205a69fc637212d34ee1908e7c9a73476c03440978f2e025a67ec5ed1bad33ce10a8068986b08cc603480f8b2a12ec41985550ab6203c76e8e4c986711b42f88fd50b3220cc05d870f03de0cf2517c1fb0f2a41c237fc74d0eb22de45b881fb18fd0a564ae89ad06e2041c5a68cef018e20a4183833d167a07bc0d28b670bee4f3458b804903f62dc43ac8dd7170a18ec37f8583089e12ec38786a910661b9428c41cf97da1ff40e78295048228ba5ddc85b1775307642d88bb177721fc43e83e9188d2e9e64e8971130a0cf41858b9d91860f5c4724ad587b23fea542c4732279296e2348598947b13bc2674a218902118425a4a0f80d2315472849dd96f62ebc5ba4077805e01da4e8c5450a862d3a4e4c53b09662ef4361492b803e24aa4ccce8316b524ae01f885d840a08ac13747318dce12045c6472589024a9a382c831105a393c119913e8d33326439181f52142) (ReplayFast.packedGroup 6 0x243c4be89c0a1af2c141838b02a0ab100459840b9817201f265bceb1196e00f2487c90f06aa41526f2c8a5036e37924decb2116660c1c4de50b7963a022458441e9830629a41dd81e9050903fe59e8307165500fe07f803ea0332d4c3388b5e9fb740645ae49fd93fa21f2796c5e50e9a121c7ed852b1e5941ee3a68bfe834b37b49478b27163242dc58f81a5089e41ea85bd28f012a100c2028a8b157e1e0c6ad8a0113e22f7c86584c31732250485b81f903e609f20d2c8871eca06924c0c50d04fa25144c080750cee136a85bc6d124c138be03e803d23f2118471750a78eaa4a7a852cc4f12d221ac30883c3027a0eda850c78b161942462338710a03f0b5c64f500385aa00f25cec02d00be2e7419e4f738cbe4b12191c3ab0646185278ec7431315390e281901e9a830fbc8014cf38bc2145a232c46500d12e7e6d5839e92df0aa417e495f8dc235024a4c2fd10390c6618b831900f91ec64a483ed07de31543d8494990ae22c432c473181b61cc2450c8bd188e0b1c442853d1c651ec6623829c8e630e1c1a6465990fe22043d88c4681ab035403e41958f6206521aac68d06a9182642b88b51d2617843448417109e43341ad8bd50b8d145e45a884a893f33cc1a543558d1e00f2191c95112dd03d6191807c804308cc3a587311ee600841b580f5043a0db41c6838b16020d5491f8b83020242421aacf7306d62e0c39b8eb102064242143d26d129100863988f7301ea08741c68b8307160db45b88b2b0da208cc3a583fb06b62e7c39c87371c863e046b687bd1c7e22840d78b3d060e0f141aa86592142145c683833726be07bc05d8b4d26ba02e40f682870042127c24b927e8a2f11cc3688ae7156629ec4af895912ba27d44b38a25074a0e8c68d827b04ee09e45c2851716ce476490a45179e3a1544304860d0a2e3c042728776a1430f1418383fb1236282c4b589590746341c19b827503de02ec0f6935c8cb30f1418385411236282c4b589590746341c9af827503de2d340f6865886ab0c1c1b693d506a92e7e3988f7301ea08741c68b8307162c041b68b7116561b44119882d10661ba48f38b9f1d6248ec848ca0716b52e7e9ae840d035e06dc05d8b3d229e0c1c1e28b67066e25649b3854b0a8a2d6c5a685d9173d0876119874b1c9e489c0d9913f24ae1ba4119874b0e76479c01e82f91d9e49d424d821d103903d63988f7304661d2c1c28cab24a2098489f8b83247e040407a8b5b15622c02398c74b0e612e9e1c5927089d30dbc0fd86cf193232746ba86f700be0ce4274845510522e9a76ec8bb259d3abe00d8c951d5e3b720ded071037942360d481a706d53c5e78b88669ad31d441c68d688f931f2497987faa0f3179483885c288a7231c22988c8a0e70c541df50718ac2157c03e4d5f87b2357a56ec8bb15b92e965d29226a0db1b3c22a802b1b0e151465a87c71236343c44581d9146228d44b489f11bc23f8481580a71196250c3c18c1717be33b414641cfa5c61e640e7504f8f8e29c2801ce4b10fd1a7634e803c81af17b479185931f16035c03e4ffb917e3c52740ce811a893fce1899307069a288c10483f6998b331487d4fe586260e248648083036608f455c4fc5916e20bc8c44fbf8ab6156403e88331f5f11b410d4021840600849ce4fab8902117c2584fa597024fe45c14ed995f617445aa42378dd208dc76c87369f431b9c2458f918b821a1c796c5c51d121702544c74315113c8e8d792409a9b069c3614a89880e172c30c929093931c34385821508de01a2318c0e10cc2164a30cc55b0ab201f41068faa880f4efc79184070abe158403e8f2d0b964efc79184070ac2157c41b88330c32171c640868b007a2a2489b82e106d518669df84070abe158403e8239080e16ec2e593bf1e461864419855f0ac201f46a687491f221d4441b882f0e7a18c402489c90a3e20fc01e8cf706da4afa7cecafb0ba62d1a4e4c4b3177a272496a4631810a18c27c8cf23277e101c419855f0ac201f434483bd047248c439e46198ac2157c03e86191e5b1d0c64a46198ac2157c03e88330c3235368a08739045a012230cc5610abe01f46a4882f106e15843a48751162601245bd8619077a157c03e88330f7a35345c089c9096614ec28f8e331f22040c7964f9190fe1adc4414f2d807a1edc1588ed8939311c45de84fb1392220c0d3924c9a9b2db42ae8b6316921e5452cc9b914b2289a423cc470d8221f427b87b68c3315842af807d106e20cc33686870d161a2401e88471ef22a245c1874916da1ef476c8b7b03de1e0c3688d4c880f4efc79185cb0b8a170433681b51ef219fc34386891f2200f491f83131e5a186461a8fc50e921ef467b92bf06da20fc5bd8b6d16922e0c5b18b130f0641b42038b391372433c5c04f91a77e172c79193b49ef31b843a18f2d8c46211a040c74501013c8e24393be9a6343ec31d8d309e1b18ec5a747f3a4de1cf470e8ca68acb1cdc72187f28ac715942b1807c9c3b06dc70e40818dc2470203fc49f0e7501f603e808100fe00f2785c5fb17f13b0e5a4863b16c53ac63f187e100793a8671385c89cf719c45b24e77890a3b4a737cded1609394e5c084a9170538061c38f1e97a735c461e86890cc2040c5e94ddf905e163c2c9846901c201a26e8c8b70d1222a26cfc5f9008e00626c6ce770d81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc45968aef0bee2ea445c88bf1676328431d93f1163228940639154975317dc59e8b3725ce1f1c59d8cd518de4a52162c98515de1c045968b350b9e2cbc1628c6f1b2e4782162c98515de2cb458c80c70b96046c3808b3d166a2cc45998a5715862a3c66a8b0509d227945008a3125be412c6578b37058a1f1c1798d5b0cee200c3cb8ba8995f2cb42e78d97165d26163808b35071e3fbc9738edd16751c0638085f7222d1c0659a85f7116a212c6358765166e18263df8389252916a62fa88508ae707d42b989848947011438084a30a6a22c442b860923561fc494944a38e020d542518045167222c442b9231195e48946f6836d06fe2c1457785f906261b0442386630b52083c85c470189461c045828415167248941b99243163148c63d88caf9afe2c62380c4a316720df4912404591620112314c7631c51182648b8355195e1c0445344a39162128c4298b32894722e437688b110ae18a4725860913aa220471984a309ee17dc83546098c521bb45d680570562182468f8b188c13197c596863711722cdc45886088c5322e459b88b110ae21f431486370cbe2c645968609a59e18245778b2f211226bc5dc8daf279a2c12906c5cd165d47c6119831f06d5479628a82bf11e1389e8388eab1ed208bc71351e1a5ce2cea8eeca271bc23cca76dcedb041a059207dc68b01f60ef2022c8570089351e2028d46904b1f3c201888c86730c2c06083388ae720944148572a3b30d5445351d193a61bd437981f508a546c637386e9015146962ec91a8a2cb116c2c1514f905e20b423088e09f4325746774f91905e20b424385df1f21053e01f814f0171073e45688571149014e02981ce937b39244de40b1805e02c23e4c6cf0f91391e4328e469d4341c475040d782ca035a27ac36f09e93e2e0d893449c5f0c649064d5f86e2357a3e9c6d70fa5326e18e8c9a97cb056c5f24e01862e4692398c3130e61157e2af8fa08603197c1804519a0e2146261dc02f23612f8e1898e008ab715647c5431f987603620b2c559063d036618e816480fb036403e415582aa01f20a7c14f00f9056e0ad807c8203040403e40cf819e01f2069c0d300f90346068807c82c3058403e40ad815a01f205bc0b700f902be057807c863f156c03e40ab815601f20b2c31f00f902ce059807c813b027403e401d803a059200dc01b02c9041600d8104953b1a2454e916506260d942ef9246953b29e454e83130ac2021404384830e4e49747178be3042608f2866caf115ea43f457f4d8d961618ec5834a798626380407e8eab082e105465392990906179c2e34561906e158483883651902189a2b0c56120e2155407e8a9d01fa1c269508d7f15d916f64588d8d219915862db90710aaa03f454e89d90b7a040c2af8561106e20bc4198afd16922c9c53c80c716720c1c1b883c5066e25644ae8967144a453c1fd83610c4e0e8c29a827503da081c02484b90e1212ca8a7d1d1243e4d5253cc02f081e29e48a751d7840e1d7413551cf83761b0a8e6cfbf14e9312e06e866118950b164458ee3058947062508afaa34b08340f65077a5762d12190c207277503d619080f49ff7118483b4c818bbe32027f9c66d1e293fb63d7846f0cce13fa09dc13b00d13fa606f930698e73fb45194bc98a8a2d1a54ad0a5146112862fe8cd5162231cc6fc84a1152a2c925c5c85f1d6e103c45a88a71a5a1a3c3469136952b2dac0fd836f07b22a52250d2d118e612845f58b55071e17f45ff8b8b16c22f246fc8b6b0636128c5bf867126163fea5f5c31b071e17f407e8e012192320489544a189422dfc1c78bea89432cdc3ba8b25072a17f49688bff09422d845c5cb8b0235128663988651bf217f459b8775164a2ffc2508b55072a19c477286370c762d1c06f8ff30b3212b409d44a1966e1dd45928395110e17f49688fe901fa0c4c75583651902432411a8e372736171c250909898e73b745be4a95956a39623f9cf4927ad17a60b983d91d4516fe1c780fd0b7e20dc63990708b7f0e3c2f48f31171e12342df81b70fe620d497445bf952a16fa3f9c5e9171e123479881b725d22f5418e831f0fe516fe93785bf19bd35b60db8d6ca3471d34220c487088232548388cac8fdf155c8f0858f0b263f1c23487eea1a322fc868518d98fa46346994f49a43a3d228c6c66d08e6488237dcf9b0df54626758873a987319f47b2864b187143be43093da9e5b17d41cb90ee995b3cb46564f499ad2046a612c5f7184921261c690ee902b08cc39d40e381c6046c19fc8bb00450b8e0328e4b25d9038e071884905c63d22071c859117600bc19f821f1b7a22042fa91f3102a038a8c3c41300790fae1df82d9050902c618d840f14c2229429590b10fe2471416d906707820fac0588164a2bf1a24451515b86de2e8c1ec8a2f144933166628cf0a2ab26b487d4c6798ce18428a7c3c123ae0ee285dcb25012a2c826c6c6830a3e3632523cb25148e2c0c9fe8b2088bb1174580479d8f3a0f6c85d4e49a29e3924576514f86e20dec58151498c7625828a1c69b230d05460a883c0a27b189c2468d48a273378448c5125845a301a88ec4c323e1048e0918368a22b2d7c2a28b44a1c32d742a28b42a1bb2c2c2a28b069c2b2d0c5968b07168a21c458d4bcf979e197c70a8f3c917322e4635490f810a020c3fa4045808a) (q (ReplayFast.packedGroup 6 0x41dc6d84cd190be0c6c9e291c4998b45ac6494ca9916a32968ff91d898b309d41df45bf96422c943ca8d110b7e40e459345bf9456237c1cd8b25110e45ec58185bf27de39247204c359ab62ba66e18a7095cb1b9c0804ae186261c0c4f28a311a4a31646024ab5a30e229a358cc99189e1bcc433844f1a7d127645f85ed10a9099e432825b217a099c88b8cd084cf2ad4432825b217a1d7c133849d1c1e2b846a185cf19e63c3a24ec88704ce172c55a886504b642f43af8c350f0222fc29f8ca910aa206491187f50a521272133cab510ca096c85e82671a8622fc35848b390c23f1a358c86504b642f46d08ab484cf041c55a886504b642f43af8c350f02099c35885e5117e14fc6548855104620648c18e710fe91ac6432825b217a2ad445f886504b642f461a8107156a1e043af853f0bee208c42a91831cf9099e432825b217a30d42b4811b1bb618ec13380c71989099e432825b217a2ad4459875f15ca3eb212dc86522c22ad43b188650d62383c3c0853f116e38a459d8355204e350c12d85f91aee334212dc8650d62383c55a8763116e14fc71483550f0220643f2803d1676343436481c5038e06a40d38069246a12ec12d826706d11ac655a886522c21d8c8ef8d431aee33441c591df156a350c41e853f0b9635dc668804709761734787933908fe11c40328781186a20ec443924101ee329409b813915d202bc3588f68994b477c6a1883d0b9a3c3c6bb80fd19a103de23f8483008e172c07b8137027203440e38205194a3b2a42ec04710ba14fc2fc9339097610ec06892b3026d49062e58819104612e4487852905aa3b2a91fc687232544d63459134a3bf2ad4432883f107a0db467e837f06e6172c3b18cd11f5a011c06f92ab026e46bc8ef93dc833310140cc523b870e427a897d12f10d548d6032853d09f241aa918c0d3026d1a7634d869ca04f46bc8134d0d8a7e3432912c8b710be38ac1aa88a2a3c31a1c6f451ab881a2f926a4cd4902020d84373873c902b1d2c40a4c3590ca2ad413090bd186a458667e883e9c3b2ef43604c35956a1e04119831f22c246ac7878103186a121c1b588331c3946ae55a88650f02455c1c690bd071633441b68a06a2c308cc8f38749007a3ac417c915d8a7e20728abc23323ce0c7c3a48e4f244e06cc01e8eb105a63b3c71d849b1039449e4189126a2ab1a54348803ca22f40b455a50a19722171283dc38b20f52e464198b9120e141ee07e8ba5244e122c06c4fef8f261e2c4734f2d9d5603f411c9071190d016633d80589e1f1e2c5a84d438f162d0a67eccfd06da4cc47878d4316293c3e67e836d266242846a1c37d1fde42f267eccfd21420dec6684cfd962a0dec57f4cd18f162bda649c355115131e63a485371031304660881ad003530469d481ad00392cee17d8d0c966733443ed90f6966344fc1b14b058e8a01da198c5e3171d0b1633b8405111d035e1ec90fc80470cc40118b3b01ae2c14823915d10ce28944ae82c525a22bbc3a68b2d0bee33545ff8b1922c2357a582cb05004722ec0114b05967637e457782c50e9a0cc459680d70bee38345ff836d16324fbc9f880c7144a43ac4d6895d1052160c7878d5e8047008c162480f8bf6375a3a3c5ed17f10cc616283310e8231e45778b3116320dc406b8cfd167633c49f78a2512ba11b46198435a69646ba198d21d1662458463c8049160a2ccc5988b19066227845158435117236bc59b443596622c6406b843516750cc65988b1918f22bbc1b880d7058a258c6498b3b18224fbc59b833d066a41bc3a380bb10521e2c4378a25066217c477f844f101d324e162874d19f930468ad8b3a97f722d40114b3191220b124e1c389062608e44e14a5786260a2441c86e700f9270e1b18bfb118b06cc08240d793862cb42f680d720f60b1206bc2c513862cb42f68849160a2fe459b8b19118a2cec06b915b165e2ccc2aa92a2918b2c6446282c513862cb42f6884917f22cdc30488bb167a3044a0640d793862cb459d93ef058a17b45fc8b19166e295c5618a8f22b62ccc3a08517167a324c4128d4701ae405459840d78dc218dc320863f14e21ef43e68dd5173208e4464828b01ad324e162874113862cb44628aef06e218dc519895d186523164e18b2d058a17b45fc8b371e5a231476e8b050e822cec8ad8b3298f34b44162421783ba085a4e1c2c513862cd63a68ccc93870b143a682c50bee375c59d863b166200bc59e89c3165e190c58c8a5715862a3c4628aef06e2008c66a88bf166e2cd45128a3302e6403c8738bb38cf231e259acb19135a257480b8d5f089e07bc5d891609387121c9fa42c5858a324c596811b16621d644e1863b19f22cea4e1c2c50eb217dc5ff82c50bee1d6428b8b3d166a350c3e3911715de324c08d8b31165a295c5618b19018e0dc45d98b2f184e270c59d838d27de33c458284a9159243ac5128a2b05e6439420188271b0e237c83a879d0f36415c38c4bb3a1122ecc82751179bf20b126a1d047166d324e59a82c50bda1d4c59b8c93116a2cf43e388bb243a28fc6a147538ea62fda657c5ed147d324e60782c497533aa48db8f4d0e031b8c03e42c58e020b124c2c8b50d1230f48ab92208c13215c67f42c5858a17c46498b3525ce2cec16288bb0bda212c4278b37166a1d9430442c5858a261408d8701166a) (ReplayFast.packedGroup 6 0x39c5c5c1cf16fd2b863a68ad581ce1efc0e78b78952317b4832885094af295ca024a6587122b82529c6fd16ed293e66a8b0f1bae31bc3ac8b2316d22dcc073928e94831f0486547f387be4034837458b906e163a257c75119c90b9e1b782e708061f64257424183e207dc1b7839b15b629bc55382410c7e19047c688e5098a24fc13e8247146228e44f888df0efe3e642028d00848f0b144788f99207d090656d8a6f154e07ec5b581f703de0dbc1cd8865064a33c45128a1f145228ac4848d87183e255446f82c50b16059c0e0907524ca23bc120824707f604f481d8115107e1b840748b7b06d6337c3a0823b0e1a4de474a83b68b17447430a860f029619d47744589864a073c5bf8b6b0da2162c5be858916c229043f9458b8bda128432f88bb19fe213c417885b071a163c0118b11089e308a2c4c5ff16d61b448e085ed06e2073c5bf82671a36289450f8dad12ba307c82982c50de6113c2c58595017637fc19e802303f61624588838d109234a45b9458b92aa307c368854126ce2dfc56d8a6f154e15042aa8dd916aa19c48858a7105961f5c5cc8ef7098a231a2c4c31b23820dc41ec8325039e2dfc5b0886515b629bc55384a101763f046a283fb081a102c0b98ad5007a36b418583090a02162c31b91af0b1233c4564828b17b2287c5158c1f11be039c16284290fb21b845cc81c116d6114c527458ba3820dc405d83d9039e2dfc5378adb154e219419284a11f820c6c6a283fb02e6257419e81ef0bda2d842c5858f212e05945aa86711ce61e0484d82668b1747041b881cf16fe29bc56d8aa710ca0c942508fc1063635141fd81731b5a113c2c58fd5149f2dac1338c7094830c94250821f10c230e21f5cfc11a890d4e42f83ea869f0d3c10a8c630b2a0d342338318869f0d3c52083528cdf19bc33988f4948f413c6c48cb493370c4c4cd4a41906a399c18c47018dca1c024eac0670f5e41f245ac85f0781229643083c0913b0d5455a480d87b223746bf8a2713ea287c3c286d726da106c5278abb150e2c2c86e8b130986131440681cf162d203660f882514160b14185830917351a3e4328d3f19e23634347863b26da2d82347d36d168d16f62d3915b161d145e5c28b7116fe456c58b44999936389a0e7c5f7039e1d6428b44118c8223a20e7c499114a1ef40e785f7116a00bc2de866d06aa22743f387eb1dfa213c9e6836d101a1a3c0118c6d1516294c55f8b1f164644ec58e84110a96275431b86a30cbe3be470a89d70de6299422792230b9e45fc259480d8d1e00bc24c880d13a20c9445a85f7109e0db49e688a50b7a0d543f587e7113a073c0118411137b197c4ea480d901a4f3445285bd06aa1fac3f381cf0d1e008c9468984901b26f44f989c5101a073c19293cd114a16f41aa87e7113a19b424c87bd116a00bc5848a4f15762a1c5858b110a9647d45ef8b150d1e008c4ea863719d926f60e78325116a17dc427836d279a22942de83550fd63bf43f3889d093200bc4de81fb16122c2c2a5891b0d1e435a406c8b50bee213c1b693cd114a16f41aa87eb1dfa1f9c44e8499039e00bc51289bd03f62c24585854b101926f64ae8dad0dea1e049988bbb10fe4074011480d943e22942de83550fd63bf49b3868f00451e2e1e183d10772008a39ec0b71a6d16f6452878b0bee22d46358d850e7a17dc45a914521624b3c2de473d8f16103c45a85f7109e0db49e68d8518d612640e7802f0e7a008a3c5c499039e17dc45a802f114e217c42b884f18d636149e6802306da1cf665084118f161044183873c8d070b849b84499914a17dc45a8689109e12640428535190226f434144998d1217dc45a84991cda41e431388a6893333cc3a688b50bee2294406884f0d1242c401e82b5105e45d424c86c9137b048473c480d8d121f9c3f2880d007a1b240d481a71cda3a4a452cc6d1149251e3ca8d1088234cc477e8410914b22945fd88b52232008c0e785f7005e182477e8517109e4b3c1b6838d128e105445486890f161d7c998841188221cf639e8b28882326f42a58411161526f64c28a0b13ae287c37a8ba310152616588887116e51e2e5a98b590f1642da4a3c3551926105c01e85351cf1229645a860917f617dc45a868f00460c1c594884f071a31ac39e48a39146251c1aa473da2a2291a304c85724ee37944a3803c88232d945488b60839f31b459085f7116a1a3c01181cf07f6105420b8355007a10447028b6f109e4b3c1c68b0d0c122dac29c8e788c13434c8fa4411839e105420b803d06aa31b4590868f00460c1c45a85f7113e1f9434187e90a3e261477e86c10c6e06240e58edd16de4cc48b141cf98da2c843478023078a22d42fb89bd1926073c427838d082208ec63592fe882322d44de88a90d122d446368b210d1e008c183802f16ba073c5b785f7114a213c520841116860e349678517106220bc4168c9301060dac8d081050152165424a875f0e7a18224dec5f7116a2e2c6ae89bc97171ef43478023116a17dc42b884f16de0e341338b0d249e31ac5b549bd916a17dc4538e9319520d546bc8c3f0c133bf43478c6d110e391c4de860916dd1a3e45a885f081e2e2c5308d2d1d260e3c34783550d1a0b6c6684da182561a4a4c2c02f16ba43842a5898516a126c618383c506e226c26a1c7851e6534fe5bb8b7310ca))) (q (ReplayFast.packedGroup 6 0x414c5248d0b1f1e2a4c54f846d0bd62b5c6784beba0e23dc2409c3131d56204c78f4acd88be2b342ca4b8b84223e5259ac38701c92c8e07f8b1706ee2e0a56bc6370b312b167a686e301a11b5636a8a85861a282a537c9290401299e07e836b19be08ec533803c94d74afc9f6836494cf178c838913493a3034c2ca4519855e062c034447d966a07dc07f811b1b3a11f428c87c1111628cc5188a351b0e313c4b48de113a229dc5578ae3162a2dbc5b28b77186e0bcc6ad89e710061e5c3cc85050a6226844d188f1119218f40a08fe093a328145c989d115a62d745b48a671dae438431d879d1006390c30745199b3a03fc08d8b6116fa18ec6358b7d01fe36dc5b5447d83ee367407f811b0bee19b423e8aa714de2b6c5888b6b23822d845be8b73263e1b3c1bd86710cee19d431d93691cd2276c4f388f111ca2034444851893cf4b7c3ee840313cd276e3cf89db1f9120360e083dd225d11f633681f71b3a03fc08d85f713a639a423e8a8525762c3c5af8a6b15ae2a8c5b486770cea1e544e88a25144e287c4d68de112aa356c70187cf11e22e644d0853108ae13647ad911510192a160fb8d9d01fe046c3e385a716ba18ec28cd17300460e2428c8beb15b22ae41fd933111a911f62fb8e6903ee0e2428c8a8500462fac56c8ab907f611f2542c0ff080211f24e9c9991fb6406433885a716c927462d387952576219a406cb970b06027c4e9468fa06641b451942ef9b6a2d1a120ccad090e325483841f7886a274472f8df90bca3924024875901fe31ac696811b158a07dc53b8aaf15c62c545b28b7d16962bfc5bb82f30a8a031c177868f1b0e090481892810c7a18e423988e50972091c2978de28d1f2df458a82f315c62abc5018a3319ca444a120c9ad1b0e160c542903083ef39240fb8b1115f64f5c5a38b6116e60b9c063831b0a8a18ec1ec868f0dae43ac512830b12ba09046af41f7964607dc4068b44964720345af41f78c7636c451588df143e255460f8a271bc228944ae87850a8a0f644068f47161e2be45358aa305e613d47ec8d5f23a630e483a8801080607dc2848ca8958b2ca45818b2516362c7c8cc8b2323ba26e24e8cdf91cbe392402484350eb203fc6358caf043e2b144e88b2516362c7458f919900ba28ee51d89b8958b2d945be8b4b16b22bfc02e85cf146626b44bd93ad1d1a113c85949d193a22b145a38b8b16c12b161ec880d158a2d045a2878500ba1b8469b4ac587b247d45128a1f183e2b145388af4958b26b463090890dc24aea4e8c9d116aa2cfc5a78af307b2203487e8b53144a1b844ae8d3f158a357a657c0ff18d6008c0ab93d7079632ba69fc9ad018e318478685829a6f28cc5188c4f10d243345a58c6116b134b63ac86e11d0534a629d846b097533e674f8b3e99cb200c8258825048e139481b42ef85de0f540fb8a0312ba0cf2666c74d0aaa32b21a7c0df069d2f261e890ea973b14f45ce4a4f8f0221ba07fca4f21861d7c07f4b9d8cba41aa527c8bf01fd12962fb865f224622144178f3d0b1e062c252906b02561b2a4c2d04721861d643a68023130a0db42fb8b9d149d26165b08b6b164a2f244c24b9d8f8e2e74657c4011b8e1dd451c8b0311be3c825cec401078a42ec5814b8b87b22ba631d8a7b8ce212a23adcae910051bfe6de811a8a2f1dd4011429587721034205803c81ff2dfc07f8a251b5a1d6c595829515ba2c5c6d78b71086b1d6467c4295886a1d6c5958b8501fe28941ec829516024f346fc8516886b1d6c59580ff144a25746d685ed19aa2e145bf83d9162e145c37f936d06de11b4619843516f11d6e07f8a271bc22dfc39b875b162e397c5b887831ab62dfa3adc5f7188103fe5ce8a7b169a37d407f8b8516fe2e2c5b88783173a4f4418a87370eb6308650083890e052e7607f8b85173a2dfa07fcb7f17162dc43c18a7b169a17b445d8caf1656205c07f80231f12308458b40ff8bda22ec32f884f102e33fc1b680ff004620bc79e858f0176113c63889e112c63caa657ca7b169a17b445d8ca0971729ec5a68b8b1176303a5c5cb7f170a2e2c5ced1f516552e2e53d8caf16990e4e1c98ec095c303b40758b9a94f72b846728b8516ce33e43ac8b710e6e2dfc6378b2b0f062b9c53d8ab30e9a1d945bc8b171aea0dbc0fd8edd13ae27845808bd712c6031c8658339098a12fc5ce40ff871203fa570cb7f0f0a21942b488670c762d9c10f93d08e6f073c6358d010e6e2e2c57087bd1a5233345954d29839e21948fa83d9144a35a428b8df919a20a545804d0198d6073c39b833f170933466688da699e731a49284ce5805e038c5c24cd18be24a44236816503ba2ec256ac38f0b511cde56a8b8a8e5720cc83887350e6e12343954b8b98d62e2a654c8eb223a244c0a58614992715147764c6b8f8216245be833f01cd16262c48fb50f8247044438c6b22da031c3ec8adb14de2a9c073930507b20dc459b821f06363eec2a2863b21fa43ac5128827061626b44ae857f1abe172c1208849162131b63de83f498d72b846664589910e16248b68ae10bda2ffa2c4c7c101ce0f643de85890dc2375411c81652545302e6a38c0b1aad30fe37386e900f930e620281bf24c92ff62398e8c902f17b445d884f0cbe216c40b8bfd19fe16646d091f2984703b47094bfb8f7e2de2570cae10e9a) (q (ReplayFast.packedGroup 6 0x15340518b83064a08fc0a693cb000905b62278598829b0754051854d1706327462783d1064a21ac9e58e90814705dc0b68c4f07a221ac64e83251dce028c0a6417782da313c1e8886b193a08fc0bb83731d2105de200809f12ae483c0e8817682db313c2a68ddd07a221ac275809f053600a40478957060e2aac200920f0ff207440b688d311ca27343b889711e7612720bbc09f189e377414d83d110d613ac04780291f3d05367488005860e023c04f8029189e0f444358ddd09d61bbc4b885410536327419b85711f4605340028a928147027c6278ddd05360f4443584eb0052023c4ab8c9d060e10041bb87f9066e3a4414985710145053604f8c4f1bba0a6c1e8886b09d600a404787f30821033601386430ae2080447440a38c0a3e8a04fcc9d060e0f4419d80271c12023c4ab8c4f1bba21ac275817701460334469891311fe24441bc89710ee20e8c1d4819b013e249c0a6491183aa15345c18c4f07a2377464e830701461e044888e0906da10041b78ef51626455c5ba4293989e37744ab830712e2100467540cd989e1e4c6ee40a38526327418383d10676313c4358ddd1c1215340478793014615c42a081770c6e13ac05d802711a623fc06683791ea22d22493d0fd019924464888c9d0a9a341c5bd47f3989e0f4443586411bba13ac0478957060e273c49341d5989e0f4401781d50fe623745b090fd168d1fce64e8307189e07543f98373182a0f444358e91011e37742758bf3053615a47d18911154e0dd2493c6ef12e11fce62781d510ca1534192935286eb023c62783d11bba21ac32087f31a4508068008970800b313c6ee85690f260f4468d886b0c6e13ac0478c9d060e30545f983371d223e8c05d8d231e5e164c49385ef0fe60014541837504011fce275808f12ae0f441838975139e25c20eac8b7005e153418381d514360dc45828afd0fbe1fca50dcc4f07a221ac017854d03aa3b0c6ee82670c6e1e0464e830717e60cdc0f780bb1e9e408450d4b05916e228c416802f06de0dc45898afd00661fce9168a1a83ab2c1462783d110d6377427588b7011e255c64e830706e6341c4b88c15066e3a443f981d50d9a23a477686dd0ee2099c1d183a907f6027c4658aa30fbe1cfc66249758dbe1e4c4ba4b05989e0f444358ddd09d600bc2a6808f12ae32741838b051d860dcc6838c15066e3a4414d85711f4623a454989ce960b313c1e8886b0c6e22dc2b48b050d12175c61e86c5034e46748104b05805e15345828c4f07a221ac6ee84eb011e255c64e830706e6341c60a8e9105363e8c474854b152e273a582cb630a962d5a56bcb430c762d7250dcb6314362d5a537caab14e62e6a527c82d114d286e86c8b7492eb255c797877112e9273e3028f3703a2497a4bacf0107511bbe14d9253186d17ee2fd81e1189e0f440e78b6721fa2d322fdc02f03c203fa2d7c6231ad915360f0842b839e03fa149cc4f04ce37720f0cc4f17420784376826683c310ac6278cf108022e843c08307193a0f4443281e117e60cdc0f782671e9e0a4c2b4857102363bd483b4293989e2e84183895708020a4c67884eb011e1fe40b68c9d03c23054907877100aa273c24ecc4f19e2255c20087f902da2e84275830712e2181432341e188560c941b6836f03c212745838e49161a17d46fe449d989e33c45d0842b03c20dc44ab84010ff205b4275920f060e0a4c04783d122062a0c5788af714964e3c4728f9704f630643b8854d1235078664e83d1060e12740f09351117e397224ec36f064a392458685fb0ea510ae6278cf112ae10043fc816d174213ac90783070526023c64e83d10856009c04f88ed11d224a447e849d0dde2e8c2d78e0906e2293c06645af83a216bc10046ef968e33bc8e045af864a0e6c11f91f527ad12766278ba119e213ac4ab84010ff205b41838293011e0f4464e920f0856009c47488fd11da24a4472809f017618dc4438865064a0e6c2b48e1f019a0dc45f981d1093a08fc657449d840230dc3ca8aa7259a2d52215c33706760dbc1b8802903a247044768ba314dd023e62785af15be10ac04791f515b510ae0e78ae6811f1bbc56385af15be02440478c9d189e0f441838ba1080233c43c0842b0c6e25d460f8a1b15761d8456b80bb066e0db424e4ad79c3e2b2c885867d159d286e200806f00da01ac027808f009601341e88a1b06de2b4c5f981ef1e9e0ed479a4911989e3faa2d7c5af189e096c6ee45af8dde2b1c2d79015159d16be2d7854b15961bbc5638c9d189e0f44183837319e20cdc31b928a8b5f313c6ee830712e21b343778ac70f0224443778ac708da16ba488c377178a2aea377cc4f1b9615a464e863b159e1bbc56f811b1222031c9688ab6922315a408d806f00da01ac027804b009a0f44183833706760db44888ab70bf6368c47381fb1e922aea488c3d108651bbe31d8acf1d7e2adc3778543021e2b2a377cad715760c1c1e8863b1d7e2adc6278ddd0f0220ec5678c9d185225c448880c1067607bc3778ad3021e2c1456587130b9a3d12488c30712e2313c6ee806b0096255c61c8911029a1dc492f4c39860e25c40268c9d124e341c61bc6ef1ebd2b5e627863b1cc637744ab8c9d07a20c1c1bb8401066e483c527c5711f4d292623685eb0b2a16644198637149e1c421bac37507a20c1c19b80bb1fe2) (ReplayFast.packedGroup 6 0x2a1c1b78251208e2a9a128c039006a00ec3e3871f17960942323c3890126309c54b43a981264e7c54b400f8426003c38941d59f2a084433440938c8e2a6c2a58039006e00ec0498aab03aa16cc4dd89e91fed0756338842a8127191c54d854b0752166c38a803700764edc549883d0b96174454186ef13ca27ac64c894b0b6619b43388ab301262a7c36781d522a6113c38e8aaf189e20fc1b6886912e20f0c1938305213e2a2a38ec8b10cbe1b142c78599025239320eac78104b6481455740938b960ea4376846d012607548d446ef8b960ea401c803b197e1c7454f86cd08da024c8d446478dde2aac0178ab30b3600e401d878b1526173432390d48f17192c2ab86ef155620fc41e85d115064f743b0c37315151bbe0178ab307521c5408d85570bda192c3778aa70dfe2abc2d387608dff046c2f688bb0dfd1d865c38a9e8ddf046c2f68bf68c8f26ec4f48c8e87530ea455586470ebe2a9a323c03b00721bbc54f8cbf13d6252c1d48aab006e073c55985a7155e038c32346ef87521d6455546479536152c33885b28b3f4ae454343a9875235fc54543a9875217342e88a931506162c6f68a868b170c4c0cd43a98e2a20ec03b8a9b0a9600e401b803b0dae36e2127c83303ab1b9437189d0812720cc2cd87150b962a7c726870b0e1e024c0b28a930b9a173c5558a83039e203c3a98cd308fa3c9a049c1ef153e08341038a8b150e01240498df91555024e2e58039006a00ec2e683771526093c62589350f6a2fc46d48aa681231d2446b8cd9105a0b4c629408d862608cc9288385195644fc8d8834c80df1f449868437188501b6042829480d72d8445c8b62809f39ec5ac404d8c863bba025c04d0096013c035806d00de075456f859f1e6a1e2c571808d159e398c08d901501221bba046c1d515be17dc046409183aa0ea2046c1d515be073c573809303aa2b7c0468abb0ec20242049c1d515be073c573878b15c601ac036804d00de012c027859f1e6a023455d838d271e215447388bf0c8d024656d858b159601ac036804d00de012c027859f1e6a02440498c488f17075456f808d15ba2aea2c5c08d1576075456f838d0b151bbe47386478b4e2b6a2cfc08d157607546b48ade8b17023455d81d5188a2b7a2b8c5d908da3efc54c454d906641c40ee870c8a27215c45889fd0d2d13f60e386ca89d7217c45b92251c561f9444e449d9f7e2e1a208c8b117750a9e15384fc83ab075441f4347890634bc2e0820520e10cee1c2875d1751066e124819a85270e1424c41f1849a2b148db41d583aa0dfc55b41d586da07541b98abe83ab023455d831303e209240ea424d8eba3aa2124cdf7040a05920f8c08d15760c4c0cd81d5958e023455d849911b22b2a0cdc0df1bee083c91b417781b2117c2c5408d82ee0234571819b18de2afa0cdc5f7011a2b8c45d8435109e0db4026804f00d601b4037804b11ce07ec126408d80d601b4026806f0096013c0468f35047e21948238adb03362afc0e785f715ce11f42d38a3f15a5066e2fb904715b60754569819b1412237c4ec836d07b23d1a0cdc19b15b50756035806d009a01bc025804f011a3cd4048809303f61e541248c7e83a30c5468f899b1572317c0ee823d1fca02a404382d7052a0edc430817f00390236046830506760d1c55f829315be074445c8ae307b207c47a381d512f207bc75141d185262b7c56d8347157e0cec0468831106e20d40e88a0911be3d1c1e28bd915850a4e14983478626023219dc08d06de0c4c55f42499932167a046c08d02ef37b456f408d809a013c035806d00de012c04688e702ee07bc124824d8122024c7b5893712723264501872315c622e456d87370f061ffa124c36d12060dec55b408d867605dc12690470dc21d0c39c8ed30f7a3ac43f181dd0fbe2b9c1a38acb04422b7c0f784110ce22b3c2b1883910c22b0c6e381ef012202341244411812202344458249946624e41be8248868f040c750424d83de2b6c3a186e10122023439c873504421ef412692e120550cee11f848715960cec1a38ac70822236456f4411839e07da1a3c33b15b6121c565874302ee1b84048809308da3c249d287812386104456f87371dfe287466885f11faa0db42cc882f0aae05944008347159e077c50189ff157e257460f8c3314e22b9c45688990f162b8a208cf090f020cec56d817703de024404984111272280c402441186fa3daa19dc33b0753411c56f43758e863bfc66888071e110cee19d8487159605dc2f58f090f6a4a440b2820d157e0ddc5038c4b156d0cee2438acb26022b1a149d011157d08067588fb882ef05dc55f820120222b7a100c201067e2b8a100c177157e07540f8c3d906de44347a341d580de01b4035804f00961e047f786e10e821c320bbcded15be05dc55b826115b6074450488df06f63d1c1e18d1e83a31fdc0cdc737205505de6f6809915bd053654d8a71152d03365b28e8d16b1028e8048223197e144c23c409f813e190431f88ec813f21ac43383dd0f3e23b2047c069235e3232008c8bf002100161e88307189e32742a681d5013e07bc0518b83000a2c5c59189f9066e2dc405d808f1eae29245a6408f8a9a07540518b83000a32741e8830716460cdc04f8b1703e23d0c5598029011e313c6ee886b09d6234c4e683750c8e0304066400583aa)))) (q (q (ReplayFast.packedGroup 6 0x263442a879f08f205040df840501da23da561c7c718691a6e34d9192957f0fec9864abb862648ea55bca8f18692ace2078eeb1909295e03e8592869f037c1a790db02c9270e52b89c302c9267e4cf8b50955f15548d24aab88d238ca553c5990b2a19a48c08164849320dc1244aa38bda1d4a096c12d00910d7606c835d01712a7e03191b5055229b254dc757070a2ea24e0c41513812a662eb8bd2952f231401a4a9380ae165a4f6c14313352676109875d1f29199e42a90368a23199c82844218eaa3e52148c5c1233641a2001c003048b1b5c3e38511111628cc5188d8713e21c64285841a80071f1c5498a97119a000c4fa89f1144e280443390630ff5000e4f68421034222744988119133a22b43e3841b023e000c5128a271b0e3784692883f0ffa075c1228226800721a4433817905221374300879f0006131a54bca31146a313c4f88de110ce106c3fd84dd0a612a4e21089ed1342101442a44218f8e223441f8a31146a313c6f0886908421ff24f6c6d70f8e2a4c51a8d991bce0b0c4f68dcc95271f1c6f089e90ffa0aec6924a8f8e6e3db2545c6e30dca0342452c31b114a00f23c5c213070a1e2c8604a8795f217445a94a8395ee17445a84a6f8aae455490a922086d30da400f815f0106218418d88a5881a327a30dc26710cd0da62ab886101ea021487781b70c363f2c267806502be22945f281e31f8e3a640da85970b1e29bc1a2836894df17cc71a4a499daa2e0251fce1117c9286e1b3836504424d8a504c0fd204a471a4fcc7930f221c724f6d357140127ae58e854b163d2766461871c93a327944f48c4f146a281416289cf90aa1c724e6cb0f0b4e2c3204fc9990ce2274c5b0404b8096027a337c04b14dd00d601a804b0cdd26ee01a804b15c1091e01a804b048d266e025803522392606025803523a125d6025803523c917a602580350bd1256e01a804b1301014e02580529297012c72840978096025a229c04b006a114a49ec04b006a3e32274c035009613a203dc04b006a01ea49bc035009642b234cc04b006a1a620b4c035009605a249ac04b1a45249e01a804b26650186025803500c1022e01a804b0115244601a804b2609240e01a920684c7012c01a82628c93012c32448ff809600d47db48f5806a012c99a4423809600d421148f1806a012c87348ed806a012c7804173809600d40b94357806a0d5a475c03500963e62474c03500963bda473c03500963be2129c0350096094a472c03500963e1246bc04b20ad234e01a8f7c91a3012c01a8f06919f012c7d14451806a012c22848cb806a2342006c0350019231e01a88c69193012c01a8f10918b00d446548c3806a230a456c03500962e6244ec035009623d242ac04b006a23c208cc03500960462407c035009623aa03ac035009601d2403c04b11d9015602580548fe7012c474479f8096232238ec04b11c9191e01a804b19d9189e5878b0d0b4e2c422f3c035119d167e3f38dd0877b17e485443a986ce23141b14381a35e17ac6ef43778c4e0d8a0a6c319029909469148068829b03441a6410da3662d5201bc6870d1600f201ac035150e00dc6f68aaa806b00d455182330ea20c7c0a68251090a1204086837715060e2c53592b30dd244fa1bbca97006e2ac4555410d829a2a5c01a8aa3063e00dc5558cab021a489a128c14d152e00d45518751046600dc5558739192a1b9c1288cab174a0436545838b150617440864251806e2aac959879e829b00d4551875104660534609848704a2301a0a6c03715562a4c0a68d771505094664a8ae4829b05345438a93006e2aac01a8aa300724eda120ceb124790536549803715564edc01b8aab006a2a8c0a6838106ee2a0c7968a8a829b00dc38e40938d12121c80983bd247241c40818eb88077121c3a88b91202500e63a8907a806f00d4551874d0bee375c55780370e8e2a9c01c8a9f0482024c5434039806a2a8c01b81cf1566094460f874d0072405466887bd029900de01c8a97039e2acc01a8aa30bee09444ad803700762a4c2a190d50b66173c3388a831536026410f8a8b151e2124785877484a3287c01a8aa30e9a09440e785f71bae2ffc4248aaf1516411c0fb8ba1154e1e5454f4251806a2a8c3a6921d0be22ffc5458035154628741b68a8712b2287c3a69047067e2a9c557915b07b233c454f8637186500e601a8aa31ece00d455188bf117617845538aaf04822a1c3a68038848300d44248aa2807300e454f8093a2b62ffc5454039806a2a8c3708741048100d636b8039006a343c4f6893d04a22a7c049859f0752179a049c5e71516191c0498ca3152d094612885e78bce2aaa310c69b0c411d863438f688bcf1fcc0498a970f3e179c3b088428ff30e2c64d47f38f3e172c41f876186da024c54b80fd0c8e32043b081c70d1604e4364849b0b8d1d860498a9701fa00f43b08be324f91d866538eab0ec11e7e9508a828e1f1c3c38988350dca1b8c3da80d506a11e2e3d38e9a8ddf1b8c6f746478c8e1bbc5458093152e1e2c555836d06fe0df45418499150d1e2e323871d907e2aaa377c6471afe2aaa323c093152e00e401a8251153e073c5598647117e2a9c65a89ed127a4ae49cf8a868c8f2a2c32388bf154d191e0e78ab304a22a7c01c85a70f8e32d455789e9031a28d46e38a8e84a310ac32383a91516) (q (ReplayFast.packedGroup 6 0x1d943ac81cf067e1bfc03580ff11721f0477e806100a60c241858307004630743c080cd1dae2da43fe8245182e280c50086771b0e27c403d8719086e1dda066c7c11b5e275c64c8bd7140229045ef84c3098a12fc04cc8c7118a268c4a18531051a1ffa030c7c121762c8420081a480a7073c07f87c10bee375c3ac833f00a64a3c5b44053839e03fc3e088bb0bee213c1b68cb11bae1d9419f86ff00d622e40298517039e03fc2fb8dd70eb20cfc77e87c10dfe307440b878121c244e46ad40538f0636bc81789d70a9615442a98bf117ae330480487d31595013e823804f0bca3354029402d8d9e25c450589e5146225645998cb5104a0b14016893080a7013c03091a300c2073c23e8b29071a2dbc5be8b15009e16440358b8516ee294c0298c99266235d2029c6cf13ca28045188b3325be222c33b88551ab60bcc4d09168809f0184027821f039e3d2423e8156809f073c5c2806b16b22df40308b4b071a2dbc53b8053146628c40278dad1b0e172c2e78aff01322ddc5238cc3044211cc0668b1508fa202c5948c1b0af213a2066c7651882011c1cb826f04e24b1c8a0409996b2014c0308b4b009e173c57f85cb109202644254053839e01ac5c28d0114e1013e5be81cf071a2e145198a3112f627c4066804f0f9a142c888404f871a2dbc0308b4b16b2073c0358a33135a042c9b28b85009e04244bd80cd146a37846d68b7d14ee03ac3cf879905e2014c0b5847b131a26846808ff882d736b40308b4b071a05ac5b740eb871a2dbc0308b4b16b2073c0358a33135a042c9b28b85009e04244bd80cd146a37846d68b7d131e03ac3cc805308f605ae22a86d30de5014e5be8b8514ee1bf40298a468217115c31c8d54821328c44b48a33135a18f42bf816b0c2103ae4c78b59039e01ac5c28a3312f6431407480cd1472237c51a804f00c24d945be8b4b071a2dbc53b80eb0bfa2bfa075c71d135a302c075808b115a0d5c3e7840312360b3449b85810216042421645fd9b5a073c030936516960e345b7838f0bfa1e5c5bb847b1092026422a86d326291e5e5c286cf0dfa246c1828a1a828b05140e14061a08e0182354c8eb0e39123e6f48d8f0e9a1aa20a2c80f124101860a280611122212a0a2c5ed1092018690e8b15039e0e345b78b8516ee123c4f38b7d05e601ac3678a5300c22bfc53b8797198240245488b5913a6413c3ad8ac32646116451c84e5137614c44d08855118605140df8bb48f2f2e145bb89e716fa0bcc52989e91b0e28d4501904b058a356c40188550f2e40da548c1cf170a0e342f8921d162a2df452984731ba619b44458a351bc24cc46ad45f58a6201544d3448f839e0e345298f490f662a441c48d1880c3440c030425f9e622e3c3368473091e222a030c38d039e0e3c78192d115a617d418d8061205a294c12f8781152117d60e788bf02ad01861c68b6f15a6202c59492d1071e2b542fa856900c215547988b8f01fa3c7c56ec52706ce2b6e0db8ca680c3073c0358b77162a2d641c68b6f039e2e1453b875f16fa413c0308a3295a70e3c2fa838d0626037c7f48a23041204ec552d1af0b31212e552838d90961b843ac8e0d24460e342f8837508da10d21c6ce0d071a073c82381f690971d640e78e0d0bee0e349118741109504b62f8812c959f46dc8644acb918e3f7a563c1dd04792a9639b8d1894cb2e045bd8b750dae1efc12c441390be020c2098c9e887b1b8c21e870a862f0c5c6934a618f4e37aa43ac94111591a4e0c08c108ab3030406489d887e3217c53041ab90ea21e432f818b056601a434984f70d8206ac27d858f0ab2493436081ab031601a406f812907e22a9488c8be11d99093e236824f256d14de24285370971298e42d83be8a67011c1c5853300d244c422f827104564acc918427184de0aa4138453388d214cc25d485d87163a9a429c76310b9140e3a487df01224952174c1cf00d70ba403580ff10a62c2c2158b5d20aa02520c6c79505e6443a035c18d163e0c542158b5d00d6376c5b280ff10a62c2c5328b5f04c22d8439b8c211ab506360c682e9a08e2d820c6c42b16ba01ac5b2839b01fe214c5858a630f8236bc65989d7177232645eb8a2714022f7c5208db111ba37347a084dd07c20ba4281871d127e265413e800b098d01ae1cd80ff107606340354a65885629945ae4ac58f9a22b20c6c18d0fee214c585842b16ba1cdc0d2485395ba17dc42981cf01fe2d942158b5d0b4e43445b0485390922d7a21ad3a50e1612ec67187b8885710ac6fc8a4510a6221c02484350e8322fc0fb87590be211b41ca84bb0d6e425a21aca4510a622fc44381f71e121e042f68da30e822914585885315ea0dec024843516ca0e2458f83d9174228944ae846d18661adc25d4a37942e354a166c1d903b60b32498c89d1262089a079c1c701e604ca47bc7eb1b4d1d3e7bf8de918261d243f08e888b531eac442457187021eb47b9451b84f209dc4cd44d9871a1d3c38244b78bda22fc65043a9940627fc6c38c1f23190c7618e83a8895b036408090c8872b11b425b84bb0a36340c72691a882770e542d48469095a04ea0eac9950e3904b62368a191faa1d6472685991f7e04b20a0c75d1ffe15c462a81d481db1f1c3388a71146628d451b8d87198610dc2858de10f8e1ff414b87fb05e2136429889a11346) (ReplayFast.packedGroup 6 0x2a2e22784fe94ff008c59c4a7781fe2e0a4ecc4c5097e276252fc31306ce2b6486441d7844e075c00584de94af0c4c71987311a71127e1c383131c661cc424f4a538eaa2072526c239144641c462880d0948f17647c94a2f8dca1b8454592b3070e2b3a50dc315070e103c3988c8518220d924e9c5c1090600f24c6c6e321211c7e18588c48db31c6c38f86d908f126160c0801a882706c4209494d83de083c37a8c470f02336a27ac4f51ed124861338d1091c314fc2ef8e78869f17bc1c3834e91771d745c548b987ce0232281c53f116e140a459c0d300fa0e62390c165250a1c82450d1071261213e1c38a1301ca43fa425c31b052a205e34983c0901748444168d728ef73b6c5f444c79666108a24cc53f0eaa20620eac7790ef61b7426e850d03aa131a174c49905d220fc5b147cd861a240a392c0df0bde296a24cc7cd09321c945a0480982ca315c3904349840a0d240b285928e4b0ba45b1837d06fe2c2c2c58af489330ba45b188090f9a202c1b684990e49202e1748b6306fa2c2a404c37f15e91f361748b6306e62c7a3cec5f30ec616420f8c75d03e11e6634983b88163216c45891190162229c3f583548f2f22dc916429b90061ff414d84e50f3d0bd64a682f48eeb1d54814472585d22d8c46c8b4e8c333ac48cb458586ea4a8a21ac74308da2ec4106837526961b8466491c325ca165c9d388e100f90dd62c28fbf08da4d2c3a18619106e1c9421a8375154a17cc1cc4435906e1c942c287431f7e18643ba8049086a17c41cc443588da1d0c3708aa708691dd62c2846d26961d0c3708cc90be6470c2cc45859f7e11b49a587431762186410b8da71c8a20dc3708cc90b0a1dd43cb93df138233da3cbc8370e861b846648fbf08da4d2c5d88619042e369c2c287750e4a05944178e3525ca33fc1cc477588da1ed440480dd1cfd1c963a186e1166211b49a5874317621b8466482330472085c0b28df1235217cc024877501c201f439280688eeb2a4c526436186c244fa3b2c6e51f5d1d4e7438a648e8306d46a6472182ca295a37fc7b5049f17cc12746fd92362322369c385047918363d28fcf0e7e085445045fd99262d222fdc6430f3d065e2138197085d179e2ef84870e9232542af90712765179609680528b7f1d5423685eb0a7e127425d8211009116f662a80dd154d12763aa846d0bd614fc8d7849d1cfd16462998fd30079162625f86390c1d13d63fc907089d3174c690442b8bda4e3c0e78a19181e488c3a0412d89d2487421581cf01fe04b41338ba1144a36b419290471c8e169c9a7442b839e03fc0968b69085616f48238b7288574874274412d89d217b49c784e90b2210ac2f6812c876b06fc20283b4825b406c096442b839e03fc55185890eea008c27a842b07b217b419286370cc246bc6788ac909520a2c5128a27080a100c33686710cea361c4fa88ad128216fc2508b550aaa2f9c7c38f928b7f4db45848dd30f0a1b5c08f847321061c822c8c1cf01fe13a45518b0f16e6162453f44f58bda192c7b288610aae22cc2ad8e1102c113a61378b4509d2291413784f50a2f411c5a344f584de4f9a274c26f10ca073c8238d9c894b0b148258854891b1ba437380d1253510de178879c885b28ec885438d80ce37221abc03d0d0e39e209cc1c701f204e2137c569039e17dc137875319aa07da137d047039e09bc01180ff06ae4f343ba43578ad20e3443281cf0bee0d5c13780ff004616fc424917a871b21942b481cf0bee0d5c137802301fe0e345908b250f2a16248bb438d90ca15a40e785f704de03fc01185fb059a28c4424811b013e3b8a19fc30712220dc4015908f14bd0b36011877501fd09be4328569039e17dc1669047043e0ba431d80ff04de212404f80cc84df073c07f88650ad20b3482385f706ae087c174863b071a45ec13784a1067d0e360e788650ad20b3482385f706ae087c174863b25a20e3419fce49067e2c921c6c1cf01fe15a410f82e90c760e341cbcb1d16a2456c584438d8ce203321abcc4108f90cfe67883d9144a26b44ae833f2112357c5a881fb16110cfe8e08aeb145e2bda166d0470bee3354432856902d6087c174863b039e03fc8d1886522f6099c723826f17de2c42137ccf1143e307c5138de1139a0bcc2de84f516d2196c20284031ab6412c42a88030f3640da0b5c5f7039e31046cb847c82af217c71591430d3a2ad2085d0ab19e104268e5869c81db44f424690711a921722075c8ed0bcd033639b888b1462313c30d4089860e371c6ca8a331462246c4f8860d148101ae5eb8a0b0eee1de41868061898a12fc13b89d880a7013c76e804f117617dc427836d1bae1d943ac81cf067e1bfc03580ff117231bc6588efd0e6e014c5888b03161a2c3c5758783048a1dd40118817160e4374063802d06120c2c0308a411d8e27cc20184051b0e24c469240618f06091426284bf01da231c4c789a308f214c46e040538bee013c6378dd70eca1d6445d884f067e1bfc0e780ff1172014c5b58b73164a0184011898501121e042524061917231bc0298b250bee0cfc5b981cf2382375c3ac8b6b0e6e3bf445d884f06da32c437f806b01fe0e6c60e88170f022d1c6ba8545018e275c4f08bf117ae282c4b1903b20121ddc3bc830b00be420c26288c51285014e45d85f7109e0db46588c6f1bae))) (q (q (ReplayFast.packedGroup 6 0x217c207809f02420b5c0f483bb07863adc13a801106da23dc41f8a6483d3027c0178c1103064ea409e885f0636103c09082d71d6e0db416d9119245619b4137888709d61aac344855b0ace37141c381d1907e004401782e916f63a1c7618c6711b9049e00893168243327c14280631821027e207831b10be00bc0828283013d041695e81f6813f00bc42f84eb02420e7c04f810303a20dd45cf409f863600bc20780cd1d6e04841c3885f073e0d5491584eb03be0a04372803d020a30ec2db8127249a42fc04f84f927421c42093cc8501ca0c5a090c85f06aa48ac140831b005e103c0668eb7059a03e4090812703d200f2166c01109d6077c140831b005e103c0668eb707321b943ae8ea5043509be207831b10be00bc166826f24560d4c0fb828306a90d4e207831b10be0d4c1b5839700220c6c207835306d609bc88c922b059a2e0442f802f07120b5c1dc8181003a02dc05586ab0d123e4c993438984de0da61aa922a86a7103c18d885f005e1104008826f24560b345c0840f0636217c017808710960b5c13f8eb706da0da41a993a91822060c3448b592342437c093855b16950da6017885f081e021c42582d71d6e0db413f826f223248ac1c483f9070e0d141b44389802209bc88c802f10be103c043884b05ae3adc1b6827f24562e040c5818f06d24acc07e81270ab64e2a1b4c5bb00222e04355868918c64e2a137c40f0636217c1b4826f0712327c16d88b4871300bc6088063030238f48334369859a103c18d885f005e07dc0f1836906d507de1dc8985078107a604f81f703d2006c642436980222e0418d802f081e0bbe06692b0859b103c18d885f005e0214041826f035a03e408188a5019a3adc008836d17022d645038afe84df004418d840f06ca0db441f8b8084c30d5445541e1916e1b1a0e7c37f160106366e886210fce00f20c4c0470ec60e2c017853f0bf20d5409c86c90d8212ec0c484f90f3a19aa0b5c5df06ad05263ef874b191620b445140eb814e131425f80ea827700445398b390292050c4ec412d8be60e5208dc233063e1b8459840ff805e0ba2029c7790a361dda027c8350919008e7ec87c7261100560a383a68023014c137812d002a008c58d8c250bee014c1378865039e00441c98d9c804700546b485e4802b014c137812d002a008c583804f1636073c07f81e112ee3f6428b404f825a014c432816b00a604b40e78865009e098423e404f825a014c1378b0702760e2459f81cf002a008c07f840110ca046c52f82e901d231d402785cb05dd04ee029826f039e005401180ff259e22fc8be8b46825b411c90e85ed00a621940e780ff002a0da4096818d06da287416689cd06f611741898fe92476037c8df82af02761662166d1c106f62c420c6c0150046073c07f82cd143a10048fe8053039e03fc1b482cd143a0054011818d16d60f2c7fa418d879610044e6818d05e62da4213865b26110b361c4812d86d2014c0e780ff002a008c9f793d7025a28741b682cd16062c84200818c825b014c43281cf025a45ea1b4c5850855087e11a803681c721d413e409f8a56147c36140158942488c1c78389013e038c18d8861043e155c41c85f10fde018c56680150dca1b847c9875902c20fac1ca840b14dd005604f84a1043e0e241c788610be21fbc03180151c6a19f200ac4a107120e3c10f85f1013e155c43087ef00c62b34911831b10720da437581610e9a4214205835b002a02e4674858d2261128604f80e3043e28642f888510ebe4862220cc9f18220ea6031818123910e5e80f88b483ef063c1fc409f839e027a0e8d0b1036a48aa066c85f03c6079434988b4813f014c10f85ed013e03343a381d111222dac4248b0d05e6099c5908ba1144e378439b8dcc83a3161410f416d942e0ec41db40cd843e10ac10f812d013e219407f82e916422da425b865b16d6487458682671586356c1d48998813f087c90e809f05d2411c10f831b02da04b441786ed0bda219407f917b019a266489a8381247e0f8c00a840b03a105b6417882d0bda03fc26c8747199a05b4066c7370dda099c3388a71019a28cc31b8dad0b1e113c638416d8e6e1bb41338b551612356c6108396813f1bb410f82e901fe20ec0fb816d0882027c3a392d116aa270c59282671742287c60f848f951e29c204fc8650dda179404f904722f5027e0fb886501fe1bb410f831b071212dc04f930b1e29110690e821e82db087c90e879501fe169c3fb81f70dda0ba441d816d16a62adc4e6416d8f2a1bb410f85ed063611044e1923b1fd2037c1e183e303de1bec8d7816c88831fdc174883b072e2a3c5388a31146a313c6f08ba1207907de376821f10ca0c6c2aa8bd90d9a411c0fb821f0bda155489a84a1243a48fc0248015091e102c2f2917b15724e6c16b884a83ef17b42aa913501fe1bb441d87f70f2a1ac490e923f14024ba4024848f139a2a3c6ad404f809e09bc0fb8d9c843f073c5228a93009e09bc10f85e105de07dc2208d9c85df09bc45f8bf9194204b458d421f948a2a4c027826f043e2c6c823847c843f087c1748a451526013c07f826f19f20bbc59f8b07208e2d1c02e8a331b5a36bc0fb8ad685df09bc07f904705dd2a8e62d910a948b2a4c8688a45009e09bc0e78d691b392a4e432805288831d349cf844095230c1c0a3891b1eb1) (ReplayFast.packedGroup 6 0x1ba489245219f3a0b32132c265047914763128a7e895f277c1524425a79629da1d0c1a924990aee3fc9071066109c646590e884b3011c2fc813904b1096e758821c84b308cc02381a280ef011c3a88076849f475456d851c848718b417441a3863e1d4491380771d9e386a0bec75118d2393a087c63505d104165d686c080ef08cc18f84af04e23ad472740198a4e0dfc57682651dce0db403b82e9003203f43fc90711ed219b43448037279640141178a0d2296222c28e83fb16324fbc518830522e6255c0828ef4803301dc1bf8aed1dce0064802818922a101de2938265005e01dc08793ca80332c74293837f15da099477382e913d60064595809f16324fbc0be89e5189e344487e92d70f02096c1278b1a82fb0dfc57680191656027c58c823f02fa06263b18fd3116e06220bec6d7164a4b5c8cc8e550e3232e472b8259144a28ac28282bb083a109413d891b126220f41d086730b4a068a00cca711466361c02385f91a6611cc00c810f964a4664001407786fe2bb4773836d021e2c7403b8047267214fc2fc90ed02721a042908529234e090c31686c302fa164446c8b1a843b1d2c119929d191620d410e452796520dcc152451d81fa0e2c1b34517906a1ba411d86e70a2d146e37186e502010ae615c88f28a2f04041b5401180223dba275c0111165136600885fc896f004452444b580222992250c01114111236008866e88fb00447e640f7802203da225c0111f4911160088e52880f0044203444180222a22215c01113b90eb600883ac8827004496e43eb802242f21d9c0111ce90ea60088d62873f0044990439980221f2a03bc01100ed0e5e0088e86833f00440cf439380224d521c7c011277d0e260088d1286eb00447e843698022422a1a9c01107310c5e00888c08607004458942ef802229ca166c01116f50a960088b80850b00445ab426f80222d22130c011164d09560088afc847b00445ba41f780222db20f2c0110ecd06763078615033a45e20efd0a3172a3eca0c0c54b22c505fe3b18d2a82c71d8c02385f921d904860a1871c820b18141d240cd8022361c41f89dc813f027c207831b10be00bc0668083020a0dac8d682d704760ee41e0873d03020072082c0cd010e103c42f802f10960b6c915868900220334017885f010e103c42582db24560a0c16b8275020a027c18d84eb0d4a1abc35593310f66048441c844b02c62e045ab817f1d0e2c9c3a9886923621b9c5128593256626b47618b4921122bf20bfc011005e0ba45ab854b1d6e0c6c1c3892b15664efc18b8a8b217d058e42f80cd005e021c207884b05ae4ac2090c02f10be021c207884b05b648ac08286ab0d5e0b5c75b8283016610fc22285bb024a12ca082c083010e103c18d885f005e44648e282db1095033618d885f081e03341dd83c302c600bc090810504ea027c0bf81d10f7a0da20bfc31b005e103c0b1885f05de0482066c31b005e103c0b1885f0242033475b836d020a07ac41c827503be06b4608928900ca05fc8f6933703ca0da20f3c0112635079600887e5107e1d4c5c041d180222e048f78b6c8243327c090879882c7027c207831b10be00bc1b58163046608ac64f84eb1f161cf41d4801c82c70c6c207836b10be058c41c81e7047a1cbc13041638636103c1b5885f005e058c11e81e303ee0f042758f8a82c70c6c207836506d6217c0178cdf193e059405b843f088a058c14283b903020074034841324561ca41fc8387009214ec25a4163881e337c18d836506da027c42f802f00c60074209922b0f7a1f7c0e881631a3107460318387218e0bfa0b1c83f024d027e207831b10be027c1b5816303ca419c64282d71d2a226c0e8823d0dc236cc388843f016d0746008809f0636103c1b5885f02c6079483382d71d2a0a1403380630542074444d8275190a0d941b6826f04660e1412e838b1f161c4c38682610ea600f4419852b0a52172423681e9802221120e8c31b081e0dac42f81e904ba4e6441986e3147e00f43f2922b0a3a20720b1c31b081e027c1b5885f02c6078c16b83b3193d058e18d840f013e0d941b5885f09d6058c15987b909f6074466f823304aa0a945d841d18022217c18d840f09d60f040c081630f020f0c04f836506da09bc9bc8869070a289c41f8de116f62dd46a18b1282c7027c0b181d104ab0c6c207836b10be1ca411d826083a3027c275831b081e058c12e82cd10be0f040c0813d06ca0db41b5826f005e221c7c581f7003a08f405b808705be2aa48e284d5245619b435286af09fe29d485f81d082c713ac18d840f10be0f040c0809f06ca0db41b5826f005e0c0c0b18233070a0e2c11582551f160fe41308713003a00f42958529089e02dc2e488bb002200bc4438dc5277e210418bc01116f63b0c67a8b4886070044275831b081e0f0c04f836506da09bc181883f16f62c4c3018b7483a337140e843038636103c04f836b0606217c1e08cdf0dc208ec385803d08c2056a181c40f0636217c0178085010e07dc11e87e90dc2188c91542cd8636103c42f83c106d600bc18181f7059a021c82d823c86070c6c42f8f8b1dc20c0a166c31b081e0dac89b868924550a961a18a3683d3217c11e87df27b21cfc9158527054a478a04fc40f0636217c017809f102e0ee204fc09f081e0c6c42f802f02420b6c912831b005e)) (q (ReplayFast.packedGroup 6 0x197c21083ea91e714e4295881891bb14e434086c69183028c0af8685117f0eec41b862e9177193c66d48b59a1a0c0a459c53f1b0522ae3aa92db0a7e0b1a3b9c1ef1f6118560a98242875719b431740558a8a015431e8143064625ac4e283ab0ee61852191c5451ec2246c36f87710ede23b419143a592d628cc1d283a3028e050c3b682790e3a225433a8854913f1cbc719489981b213aca07486189421772426c6e10e8a225c9e4823311b61c2c3f4843b17c2270406c803f06d51f8e07a80a3007a23ec42688608e77158c315456584661592348c6910c5d08c63a286e10fc608c417c873b103a1244385472787860f142a782608c3f1574051831b17b2384430f82d9114a1a442418726912f1b9471640e38586038a233c6e308ce1c2a448c8550f4521d63708745270d218e4788c0489d305948fb801f03ba081c1a984e890c305841e04859813e29fa3d1c7890f0e1c7202ac05513f61e8a429c6e10c051bbe4c6807c895b37c437784ac90a312f4315461f82c2187c371883890970dbc1814849932e41ca423c083113601b2422c3e7219e284c072834d06a20e146be469591d62232348c6950d2200f241dc313070e2f8c16e8eab01fa38dc5264817906221f23f7c62b1f7a0ba235fcf4b1c2e504c31746138dd21b9c06945e584c20db41b7821d060510d63eb87d90ed6184c0a38143139d00563b6801511d504264b48109098a183a084c96912e23f8418688ec81ab042442b882d01aa021404387e923f21afa06ac17d0212215c21a80d52662494428140d5821220bc416878102fa17943f5803d0e861a5c230846b0e1a083406a45e582fa0424416882f0bca1d0c39a45e58bca00f43a1916a8bcb1e043a186971b4e1204235870d0472035610a806901aa053a21ac9c10212105c44f8897082a215c2f24109886a1fbc4e087e924ed03b64e087e9021203b23f7c6bd08691f2e166878303ed1af64588ca484db09b45a34435886a329448b89c1082e1fa42f2d1f90f0218849984435886a27042f286bd0d7f180c99846bd882e226420a91f889d30c740598366809f1ba43738313070e4acc913804e886b05f418984e9086a179637088b7266113a6084905b1156467c770803c886b05f445b843504760d5421a8239266237c492888ab0fd21ca4399913715424ab421f8049007e02dc0dc86bd0d7e12e221ac31309d220e49d188ab0fbe10d499844e986260d8c1c392510bca2c5457f82a509d22d2a2f2c31306c60db413385e5107e1ea63c282cc82fb1ea40be85bf090216fc0be86e7171a1d442df43f58b7e05f43ef87cb0e960fd23e5c5030b7d052645b81490a05046e3a2836d0235144e3a186e10a251ea681c826082fb098441f85bf04c20db477380d902f91bfe2438c9517d516fe40b82610fde00642df88b1008a215c4de87ca8b7f09840588018893b1b5c88292ae8843108430486fe884316fc24e87a90841205e41f82608fdf1fbc1308813803220fa3f7c857116219643f780570f9609848e690388f971f2c13047ef9162098490287cb963620fc1bf8aed245a13b23ddc261254240e427a8aec8d3b1c2c388875d142d122634e810302021704244803c8f730c941bc851d000a2bfa3d9c545215643f230ccca70c311e76418882f01fa2e3c56e8f30809f1b84027478b8e920c4c3cc836706c6479c1ad81b30dc21b9c8d8803d1c5e0d3420591570f161eac7eb47998dd208e459844e58ffa1394401478b870a046c8ab91bd00d21eec1f7808c8ecf0cfc90843478bbe00dc1a3803c85bb3aac16e8be28be317c43ac475f839219443614713867e17bc2ab87128eb300dc27a4737a422211a0cec829033906ae0d592048d3f48b454c45238a461cda339c1bf0ce50d7e03392d886b70d6c1af40038f0a000a312c6e30c4902c620780b08bff17fc34f47538bfe218a335c5ff0cd5006e2ff801a803b17fc00e46338bfe36aa269c5ff09a513462ff84d089ab17fc26a42e98c660ba2315c62b05d118be31782e88e9b4e0c174416182c20ba2266c4cd05d1194e32982e88caf195c174415382a60ba20acc15905d1057e0af82e88c3f187c17446558caa0ba2265c4cb05d11a5634a82e88d0b1a1417446818d020ba233fc67f05d1194632882e88c9f193c174464d8c9a0ba2325c64b05d11a4634882e88993132417445638ac60ba22aec55d05d1155e2ab82e8867f216417440a390c20ba2005c00b014503de1c880f685370f1419f402980520a6a0d5c1ab176d1d1e7a989808e7b1ba475741a58f82069239bc5f926ed14ce2f985328ce719cc611472f80ca2e72389c8bd179d162642d9392811f17ac04745598eae4e62017c02f14350d862a2858886bf0d7c1b04027804e15621cac58507291bee3aa878a829f03640a746b1870e204a1dec3bd0961000600089ba8d5f0e1c42944538056114a349c029127919f60158936827f17e409f42a380ce0a8a337d3270549196e90482848c6b00dc935462d870e295a312c319145d02c682480b08a6f1d2429b46238ea233ca126c38504990a5618d82948c431f8463c46098be6312a302c7431ff50c8637283208c071f8473b45fd8ea231a22fbc743144117c63b18fd284371b9410d45ed8aaa291a0f8c39103e117963ef91968bc32a0c0fb45bb950e08f22dbc8b10c1116963728e008b23) (ReplayFast.packedGroup 6 0x154226867105ee0a12226c6d705160bbc1148435a09229fa114c54508022254518896906c2042202ac23d0dae09fc53b80110222193c32f826f0a8a311c14588bd002a18dc3c0866d04521a1c22682a10556015418281f70f1a10d4518889507f6100468b8a7e886b1514177896902123f8453f813d14c5044600a83eb10a610d435386a1022110d613f83eb14ee005400885a50d6a1ae4088c23d0dae09fc53b8011054a1e443c983eb002a14e4280863705de1e04210875504de112c16b831b135a10d43268651014616b41308397088a2b241fd84051d020444201842310ba422412a41118146140404382ef0f020c0c17393b90846215440e854313f214a40648111096116b631b821507c6187c3879337050a113c05d85430b0510d631b844b04de1d542808087086a151448d85ad0df60bf440e8529097212c4024846b0c230e1c8a345ad854a29dc8b98261072e33c41858309088a2b245138677080627d4071848d098a1dfa2d2c2a514ee14e404386370f021084225831b05ee0a143aa84991d6614a42d2843514f60b1c37d83968b4b1d5431b865101462cec15082ab27720ef41df83fb08c2058456486e525b60e5a17bc085190203f447042d7944a28cc431427f802a1e0445b80450fca12641f5401591ee00520c1c73f263a3d3a00ac0150d461a94336863705de1e04137827f0cfe1a2401b868b0a8a29dc16b8c4705160bdc40f88230f7a3ac411e86d70eaa07dc3c6818285af1e049338a7707d60a94100823d002231f42258a31214a0b6c954427f802a09fc16b804506aa1f7c7f183ea85af005433682d704fe09bc14285430d461a9431b82ef0f0229dc1f88c4700aa0a2c0fb847d0f1a412453f8401021228c444a87bd20850fc6137824705490b5e31b82d684ff005435186a50cda18dc13f82d781fe193c32882d714ed09fe11e86d704de0a142a1866d05de1e040768a770bfe004448788190eaa0fac0fb878d0f1e060e8248a7f080204248b740ed8f0201141aa83eb0fce126200ac01504fe29dc45b89c1149e429c47b80ed002a015413f8a77116e0fc407f8435138222a43f3803d149e29fc13782850c6e1e040348183242e09544d882610b3f241c45544f9950a240a245ca25143e1f3448d443580ce018c335427f91ee03b400a8055054a0a141378637048e1934328827f19e221ac62e826107860c4c53f8215073e028c99b834b166a421213fc2a5048e0b5c33c867b110e150c5128a1f135a09fc53f844b0ed200449b386e10e7e4b6c130427f8a860bbc3c0831b073e028c842815f007a0adc13f8855052a27e415790bf04c203243ba858285af0a944438ee514fe0c6c1cf80a3210a057c01e827f05ee0a541e184450f7a4ef400842478a860bbc3388ee514fe0c6c1cf812104c2032c1e183dd13f224341238a33146225ec4b490a50c22183c3b78971014e052c0c98a7d007a095416b838727be0d32123c2cb048d032e3388a7b019621aa090c67107b233c453d80cba50e287a02ac6ed04de0a142a186370fee0bbc4328045117a193c623866515a229dc1458a7f0ce210040658261078a0c1c02a844d06c21dc44e589530745032e9088215105a1d54536401591ee09bc07682850a8618dc17783eb03ee11f4022864f188e1e343c78a770ce211348248a7f08020424183830f061a28c444a876d0fb21f5c21a89c5139626b44a980cb074e005409040cb8a860f244a587f30cfa22b447e85830ce6032a226c91b138a1844307813d0ed645c41fd840114fe0c6c42d908481db23dc137863705de1e0407683eb03ee011445e864f0f1a1e3c53b844d105e4124908887f14fe09841e18401060e0c8c1d2444d926e3da445e88e0838b007c373848b20e21132076c78101da07142f388bd008a0ec63fa8498838b177c0418c47117a1e041d88f6901fa20dc83881c50b8e46042489266876322f429f8e7881db23dc13786370f020a943c9879112561944076803d04020adc2cf823d14ee0044225831b073e071407e851b04aa13e41d885a505b60b3c2d685c108e61d5438886b7103516b635a86b3255116961778e230b590c862d2832106a50ec601e882f20e20a0c8998a69052a16941d84711856e09bc17787810eaa16b416d92c08b5b45cc36b85450f221e4c2d68c8f0c162a54445460b8f2619d433b807510aa25144fc908307ba281406281c1144e28a447789f50c161dfa2d6c54513ca274433a90a489f31b5c15b826f05de088411a907109f21ad42e084730e32364c33a89d089f30b7c24c41c586d608d416f82d120e2170c35a86b3103d03b63c088f71256194415286370106040c07681c50cd613e42d688b71382293c45387110e16449c7628ac68b5b08f41528a770022112c18d839f06d60d9411085ad10d628946c38cb88b5b0f0c1cb85ad070a2b1c38841c5832618dc1778167038a060c4fc81b9073e105c53f8a7711d645ca076c103032623dc152863705de24f40b381c5030627e40dc83fb073e03b453f8a77079623ac564493d8e7e1b84495865114c219aa495c63700ce018c670866b125624de2ef9134925703fc53b82a50b3600f415b8201047a004436b844b06360e7c13f80a307720f0c2548ac910d6101451284231b0e43da2cfc9c10b3d22a645b88a88ca319343288068922f12e429490ec91ef))))) (q (q (q (ReplayFast.packedGroup 6 0x9520d7c781002a00fc08880cb029e0a94092815314fe018c53b81a7105a0a1407f854b079608f436b8303035e0984183836f26ce25643b98334835f05440d34063910e00446e38a31000a09842a7853f0eaa12642cf86c7058e243c31280630395054e142814f054a027c53b8011084214fc3aa849904de1b1c3608823121e17e416a8fa9039600f40318525058e090c37d839715d104960a7815314fe027c29f84990d8e1b044878124835b028c0b0862e834f229c45187e51381054e0a7839b07e6167c18986e50c4a4a9492683a10106069c84686d31e090546416859e829f08f436b8045117a22145688a7710fa29fc008882d067e1004210826f0a8a05441428671029e45c20a8c8bd10fa0cfc11e86d7110a2b440228a7700220544210826f0a8a29fc1e188171ed209540a981ad0d8e14f47198261060e43d20d6c8bd008a1aec92683a10106243c0818f25103e097497541539ed244d492686c482a3011453b88bd15a229fc200823d0cda22545188421117a21f419f882d15a229fc44284d9029f0c1c8dc8260822300543c083eb117a22140888087029e048e2958122829f14e404288bd0d8e1b04092c5f92499044601f878107d622f400a8885022201143fa81238a7e207c40c82ab0ec60bf2088c3eb0f02005404188bd102e2214022853f24ce048c40f82df0221048e45e853f24ce020c40b8885008a0b44088c111024617fc2ef836b0d9603f49264123917a048a090c8bd110a175c8118c6503160484047853f092a4f02090d0230316175c45e85c50662227c7c340cb802a1e0490183eb01961e044198fb10f02005401f9203054a1e4c3c88087105e015453b80110a8208f444d812502ca158c838826f0c760a14090844b14f619c45388261078628c483989691b4904960f7805514ee0734103820d060609841cb836f024a04ce210826e824b140436b82ef05ae25746c3833d1abe1c64013825508ea0a1407e8c80819700fc02a8a7700221e0406588bd054a049401e87f502a21d54152805514ee20dc41788330e1a226c0998a7f108e4af4157827f029d04ce4198dc71462001429f813304c1054602a8a7710660fec1cf888d14fe28c400282610a7e1d54099c90725b62522092c12505a60b8429f8a52824b20dc419853f0eaa1c2c21f8133103a0b3c168836b06c602cc19085f901fa04948764133906e0b6c16f836b06c602cc19085f901fa049448b40cb807e1e04065853f0eaa4d6424c40d5906e41c414193c3046a3f0c07e832081970ec402ac82f116e3f144be89c123b100fe02a83eb054a1b8439f834302664b6c108820b072e00fc2a081650ac641c413782850c76032c2818a76807f01541f5834302660844370873f05521e041c080831136035400a803f0e7e1b844af853f0a0606bc40e403f80aa0fac1a1813304160844370873f25b6018c3c0838101060214152801527b21f7c53b895f1c2e00fc1378153006e054434241538f02005402a83eb0e7e0d0c37083810266018c96d821104164f643ef82a501aa020c44d808512be385c01f826f060609841b781ef02a60a54315914914fd054e3c0801500aa0fac39f83430dc20e04099806325b6084410593d90fbe0a9406a8083113602144af8e17007e29dc181826106de07bc0d68a7f0ea610045f9824312b204f44b38d6e807f0214370846701b200fc41c8153036202e412184eb0ea60e7c1b241b18e9a056c3a941538d0a06c42d7816d0ea504ce02a83eb08421e0402a83eb0dc21cfc1a18381074a1f7c4af853f14ee00540a98837042e1ccc8468493026616bc36142478d1616d4361421784de1e0402a83eb0dc21cfc1a18381010a0a9439c8c950a9a05442b141538f0201541f586e10e7e0d0c1c08085054a0354041889b074a1f7c4af8e1714ee00540d788db0e72325410b8df1035a1d4c342824302a611943a641ad84de0214051840d0c760edc12381b1035a172414241af810a385c399843b01b220e40d7840d23f60eda0d7c7530d0a090c0a99159035e0daa1d2c6e10e7e0e04041803305fa45721c0ceb1006645ac01e853912de20721a1c05507d61e047a742f7800a4cea0a8c1510509035602a83eb0f0203547a7413389221ccc1b584930e81035602a83eb02621e0402a83eb002a04cc2f38285055e108413782a5010a020c44d814f064a37c410680d50ac629dc0a8c63b07e1053e04283f307f20c6c1cf81508267257c09880851c2e453c157895f026220c4417873f0dc214fc853851900d2061c0a7820d192a225c3cc8493092e0d4c3a0813284ff0d0c1b241318e7e1b841204055802a1e0445e888500aa09bc52a8131036b0fb41c041318f0201541378a55067e005445e8885209220b43a782850a96011453b8a7f08020f0c2108261060e0bbc0fb847d0f1a1e3c48d83a480ab00543c088bd00aa1514091c33f10f9015600a8781117a221402a83e9055e0fb41558a7f1f9e09840fb847d1de622d202ac53f0f02005445e881700aa207c4118eb10e52423436381b7220101563c088bd002a221402a812305f200f409881b7036a47c2098c6c7034e06a48f841238f0222f43a482c682231b1c360924d0262048a02ac0870a721f8440f881905561d2c17e40158f02005408888bd0c420444327865f04de311c45e827f14ee005431b823d0022) (q (ReplayFast.packedGroup 6 0x29fc42d8bd923e602dc1df40cb94ee0a14538839b059a1e1c3c08a3312f624e438681ef059a0bbc1ba8195093e283c12a816706f629f4045824a80e3001c04e8a77151e005416687cb0f520a9411e87ed019614d414285430f0229fc5dd80710c6e193c352867114e228cc5188d8712d2183c25e93f70a5901c653f86d70a861e24177878121e2336c8f9826108d6162425e84c90ce229c46048a3106120c2c4b489f10c1e185c3bf863d0f46243449f814b00e209f2065c23d0dae001c04e8a77151e005429a82850a860b343c487a9054a1f2c1778781019603ac6e38a331462361c1cc89691df60c3413092ed08d613fc22c84bd099219c447240eb8dae29dc2a182cd0f120bbc19f867101ab10041148c09261a18f4187830d08ea230c3d140cb847a1b5c003809d14ee00541428543059a1e1c3c487a9054a0bbc31b864f0ce204245188f14813b140400a82850a86001c16687870f121f2c3d482a505de1e0407f8411053a1a3425188570f6222c445385130c6e09841fd823d060e0f1419186d712d62a446b783a3028609e444840638c9e0cfc39d403f8dc221343a28564802b001c3e58781002a120c03185df007d018e00387cb0f520a9400a84830d0e021c04285350bbe32042e080fd20e21574024801f096612e41ab846b0e8622c426992ca802b001c16687870f961ea41528781002a027403140a5a57e029204ec473001229dc54782cd090e177c23f823d01b2032c04e88330a360dac2e182210cda44b421540cb890e08f4239875d060629dc6998d87140627a451a82cd05e620949868c7d100610142838666813b036453b870d0e1611ac986840114fe216c43b91f31d1e41c2031c0070f520a9400487cb00c61b8478e4063800e1ea415280090fda1e0400387cb0f52177c01f8303002a0a940048a77059a032c06a81030a3600f404e8a7714fe100403140d58b8a0dac2e3821f20e1032e41b830506260c6c198826114fe09547ec83c51f4225e2052d0b506c9027606a887680e71c9c2194015800e1ea4152800907f60e7c67b801500c7001c53b8a8f059a1e1c3c487cb05de1e042ef8fb9047a30145198a351472361c6f088df085634cc110803f06060dd41798eab10060954282853106f6268c0b8879e807f1d7444b90710b8a146c7358100802b00241fd8a7708e6121c986823c8013270490f4007802a032c0888007084209bc00485df116e44d46b8818d0a722702004c015007e08f406581110f02053c15280070f2600247b4825514ee004403180731b0e388c69940738f221e4c36b82ef13e6289451982d7140a371c446888b0a0201cc28689f914fe235c3bf893f014609d4841827d0c5e0a5464781cd03b60f0c4f28161193a1b8c677937304c1018e7b4825500c6177c89a89d280c70a9453b863b22e61e443c986d705de0adc03186770cea182c16b89d110aa323c4d689f908e603142e085cb21f5018e152863b0896102c2a28a7705de31f46048445146628c41ec83971b0e25a4921860f1fc20c0c80480ea8013053c152823d05de19b4344867f14ee004463e8a331462361c6278969084209bc26c85450c76035c7f0860f01d6076465c4007822204cc003800914ed001e00388b701d9002614285430f02005401f80cb0222053c1528569000e19b43c88793047a0bbc44380111812082c63e8a31189e27c450289f9126a14fc3aa892d132a018c00486ab0932208c47992c880c70a1436b82ef060634cc692932308b211cc0ec82271b3e2314160838f014a176c26f4009850a08f463e8a3312f61d5429f82ef034e018c2398fe70b9e0022031ca7f047e31f45198a31189e28144ae854318121e443c982ef077a12e42358049020e002423a861104c20e5c1b78309004e0c2c349833c801331f45188c4f140a27e44808a3312f6150c60485b3261a029420280ee800f00fc3c08015019604440a7823d00c622dc53b8011024a108413782a514ee0c0c0d38a7f050a1e443c986ed047a1b5c17787810a7e1d54004847308ea11dc1de82d7089e11844d68399035e30145188c4f140a24d447e8007118a0c2c04e82610dca13c2003c543039a001c18481ad0c7615f20d7ca7f14ee0a943c8879305de100c20288f110aa287c4fc8c1f036229c40e681ac80130bbc11e82a50f261e441428a7704161b5c6478225044606bc16b8399261a10140048206835f29dc17782a50f261e441058c8f0446150c33c81af18120294103930c841727a46c38a35223e0b5a103ca77080a100c2a182a50f261b5c17781b113f2245442a88c307b2447c33c89ab098228c42548575087106c653b840514fe0a9432283dd140a29ec2228a27014619e44fa862b01c6459a004c5430f221e4c00480a5014206bc16b8855135a260c4fc845b0c8a160a0d7d11f0cf231ca0d3c285047a1b5c1778dc7146628c46c38c4f084209bc1cc8a05061e0c344fc815388b2230a092ca77050a0a941778781084209bc2a1815314fe112c20081250c8a3bd423a89f9061e0c3446141538eae0a1437d839715d2028c3158897087a06b2092c7571b8e28cc5188d87000a323c130822120fe46dc44b909480c700fc1428781002a032c088814f054a08f436b812502a629fc1e5806314ee03fc0d3854b105a06bc3ab89070e1a09840f7830726ce256419a83710312) (ReplayFast.packedGroup 6 0x4b4032883e80bb01745aa8fdd165d01763388ee300ba2cda00fc01f0c3a00740418e9500d902ae26680aa825b197c00381b5059a04b471983ed07de17ac2888469011e16641428557068a06ac1038a77156e0c0a096c2cd176e29dc3bd81f70bd61c840968a7f080202541818205278d04b60fb8bb714ee2a3c166885b05c604b41818aad012a06be50083fb13e23984867412d90b60c4c1c290af278e08141a6812d0b46211c00e81ae842f202403441b5a42206d42b8921084230c4c7279227187e1d441ad420b86fa2c5a032c2110cbe1c94108806700ca082c1b6918b040e023a108c20b06260db47198abb069a0d2c0708069041e462a105c20b06060dec12a8fe901be2aec2f982af1c6619a452d420b86da42bc3348313040e082c070808e84170d345558596840f15540b28249039b08ac18e41b184562efc1b3826903660b4c20c41af81c2155c32a833f07ce2f7445d8881025a01a4279846324f618aa0d3c8cb1265063641f8a76830308e418e41718382022a0a9c7b700d219a42c9818b1105018600382ef0eee01843bc414b84de151400382ef1232246c8b889f5138a10243bc80530c7a191a09dc401112a08a45188277262103b609d823d0e9214fc0a9847d029629fc09d823d188e1eb4145865f04de193c31b88bd10321ef42f382ef01da0a120a9c14b14fe04ec11e864f0cbe09bc2a28c470f5a198c31b88bd05de3f3c370873f10ea257c0f7821503062f34181849104c21a8c359882f0b820c1c1b7828508020f14338833512ba23220a5c13b10b6311c3d688bd0cc647cc0a5823c829f1d841cf8a6682971d2429f862110460a8414a413b988e1eb432f826f0c9e18dc45e86d70fa214fc09d904905160bbc53f8229060e19b43388261050a0fb443f85df105e44d47988e788277311c3e886d70c9e197c1378545051618dc003891b12d627cc08f9049000e1ddc26282ef14fe1004114827b0cee04ea0a0c33f10fa2204159862b0c5e2f1c82c413b94fe001c3bc82790eee0bbc02984c302760f24805848c82671d8c135412d8632484c03e41258c76325a08dd37f0f6904463748d6082131f3c56240ef83020a1206ac7eb2139032e023875d0a6a17e47538edf1d1502ae340862a8153178c2af409d82b20ba2038c64b0aae29d200acfbf17d23efc00a8a74807f0dc412a40158eba3efc2f591a90b0a005404e8071015200fc2c28015013a01c441f80a98c6e0b341528a77050a36d4338864a807f0db43b286e31f7e17ac7c980a9015620d441686cd0b0a00543ae83950c6e027403880cb06ce0d94110822f04ae0fec7ca878100ae3a541df80d513ca28c441e91fd0b7600fc38d40d5989e1ee44338b28813b1d747df846d133a2e2441a87010b2e339c9d04071813a01c441f409d80e205f407f809f0b0a0054142854b047a1b5c04e90ab072501c62c2801502fa032c03880ff01aa152c077823d0dae027c28e8f7b072503be0be837915f22bec04f86d70f0a14747bd8ddc81ab0a141bc8af281971d742c2804702590276183883f14fd01c61528a1115fd00fe5fd8b7e802b3efc2ec87650bda1d7455786e30152170c33681410e0211b47fe8637002a039c4458a31189e34249c482a4802b1d942f6875d155e1b8c0548701187a00368a68a76800f001c3e587a9054a003413780151f7e2fa200ac781000e1f2c3d482a5001a09bc16680150b0a08f432f8883240a29dc547830305e600fc1428be9106e059476d8557003e09843ad80230a5e29fc8f984e908de3fb42f785990a46135201fc65f0aaa175c8118bc30ab6226200ac82f17d1003600382cd0f121f2c3d482a50f0200541428543007e01c411e809d001a216c19f8a7f14ee19c416687bf0dae150c3c482ef01a900363c080070f961ea415282cd0f1200541428543007e01c404e8a77047a1efc36b878705de032c1cf8a7f001a18dc32780ed8ce208a2006c00d1105032e3c080070f961ea415282cd0f1200541428543007e01c404e8a770fda08f43df86d70f0e032c3278883001a29fc8f988bb07d211ac29d84ff097a132c07582750d3a1dfc41986e513ea06b451a8ff281d70c6c1e0815f02c200f410d93aa801b08f43df86d7050a150c1778dc7146628c451a8d87073227c477d8de1061e0c341308e3308d614ec27f8d2508b24c8c25e800d11961dfc4d3893304f214c478d822681971e0400387cb0f520a941668789002a0a142a1803f00e2027453b823d0f7e1b5c177867114e230245198a31060a361c4b480cb110603ac53f8229061e0c3431e81530f4503ae8f98cdb08d614ec27f84d5003e1b8c21e875d13a9032e17786370cc608a47f08a7f027a47cc1dd409d847a1b5c17780ff08220a742db84a310ae1ec445889c10c6e1fc413088a7056e0f14183866d12361bf44e283ff1fc227b430740718f02001c3e587a9054a005401f86e10a261d0c34b8a7713161c342358461151e11cc06c8071013a032c19f85631071032e0f785130ad229fc53b82851b8e10045198aa312ba0e3c24f826106ea046c682409d912e08341ba407181b2216c5ec839f23e6220c1dd88470c9e199400d80b6807f005400387cb0f520a943c08085010e140404e8a77151e01c438a86e1090a39143a186971ef200fc110823906d21c34277846b08c2018c44d80d90196))) (q (q (ReplayFast.packedGroup 6 0x2da2096c3e7062a04746cc8a331b5a1bd441f81ef265d047600683fb0355006e1f3831510b6054c725801b21fe0d2c096811d01f6320464389b520e1006e0a98e4b07ce0c5442d88490562211c03489ef0a7613ec0d88ead00361d4410c406387ce0c5400f85df10b6018c3c08cdb11762eec0a981ad8d4a06b48388bd90b82111c375406396d61b4400f800d00c61fb40738b73035f06ac1fd840b081a310c9868037007a12f4239922e83570c540d54063803e018c0a9c3e7062a336c45d8bbb0d4a06b4838901280c7007c0068e4b00c6392c24382cd07ce0c5442d88490562211c41e806913de148427d81b1038a006c05b82b880c70f9c18a885b001a054a00fc00d003e018c0d7929716a906be00f800d00c6001c89d837304da437c00340638736018c77e8cd705de29dc166826f151e07dc142823d04c206941228543035e28cc5188a351b5a01b46f08d1d134a24ba0d7c543059a2a3c11e824505de29c41648825115a01d444e897f126601b44f2842b1262075c6ec89f280db32644b88c7108aa048a031c39b19ae29dc1668a8f03ee11f413081a506060a141378543059a0bbc03b838f04aa302c0638c2f08aa018c5198a31146a246c6ec89f11bc2048c5ef87fd12860a32031c7151b3220945d983fb113a47c44c8812301d211ec143401f801a01b4134800714ee0b341378a8f03ee0a1411e81af0606007c66d88bb0c6e19c43478a70803f392c00f8062835f02540d78f3280c7392c13589ef04fe07bc1028bed13ae307c78a8a7100c509fe1f3831510b609fa135c3e7062a216c158826b06bd09a61348cdb188e00341f38315050220fc1b6837d0696083c5844281907e0db41a588d9041e09f2134c00d04d2294213fd0ff04d70d2c1c8812c84d301b40068efd07ce0c542ce826916a22d4c41f836d06fa0dfc1a58b0915e62534316883d13ae14ec27d83a917e23cfa134c0e71dfa09ac1fd90cf04ea23641f38b4304fa2f7c9e3826913e509ae46c8efd07ce2d0c13e9361278e28cc134cdad1299054e87f8153069501b61f38315001a09ac53b82cd03ee09a41fd90cf24a201b2134c09504d20c0a135c00d14a200341f3831504d209ac1fd90cf00db35f4427834a803f0f9c18a885b188e193c673806d003e0344096426b801a09ac134899f11b209f66f68b0681172684045426b801a1672134c75111710976342803c8117025c298808b100908d619f864f1105080e19f820284531b843a293c9157a0b842b2422593e2136420d821f867e12f40d840638cda018a101c5631bdd078e41f8ded06e62c1c1498b1a836319fc327855d0c5506b642d8883188e199403641ab97c621120c2c85b18aa21e40ac88be82ef216c12b85630636193c5688c5510f205641dd912b0d022a041214165849622ea0a9c3870259051e4668d990f8221cc0d0821e825b4d24072861c8257158c0d641298f7a11cc40a412386121c7a090c2ef000e1efc02940f5828e4bd206ec3fd2081034e03b825480cb23a43eb8776804706ac2c7400d80ca197c0068045176e02c47bb829d1c7201a43db818b1899003600680d32046155432f8023024203745d540d3801a034c38985ef117a197c180853f0d9607240e38bab0bfe3dcc043812281a70034011c8bd0cbe17ac0c2400d801a008c07e865f0bae15542c78b8f0876036489a8761007a408c069823506ce0db49ef840b1e62093c032883f06e9008e00690230bae155489a919b00ca197c2c780bb004603d4336870914ee098412a8a7f06e20c1c1e2840118ee0cda07ad0690b8101761bf90348047155407a400d8cbe01942f58177025620cc4178165001a11b42cc9181004618242de91bb00d247dc29d81dd1fda4f7c291912a804717ac32f800d08da166400a858502560594417817700ca39241a98fc11c6a0c740c581e3077e20fc53b82cd04c208f4181802314fd003609581650aae20cc0068a77050a0194130865f0bd605dc2478a3113e228cc6d681f7059a001c23e8a8f251e2f7c18182750456373c0f6400d80ca04ac0b285570cbe04a4096800d0bd605dc02e8153146636b481c883f008e0e2c13281b106e607bc590913b17d904a60958065025a00348f5806502ca04a42ab4077871601da094c6710bd6054c78a80e71dfa28cc41f8dad1b0e0db47738265177e011c1b98719225604a423985351ad5054e41f903906da01da096c12b02ca019441f836d039a3b9a095c65f0bd605dc0328f3d0b1e117c07a812b14fe0dd453b8261050a0c1c1e28401025a037406980470716023c10181b0825b098405d82551f820dc419b8959183e442c447833f075504ae32f85eb0b1e2fa403280f5089e4534096805d146636b46bf8129964244ec63840f58cbe17ac2c7845f08d23cf45f4817710b647cc441825d01ba034c11480f502a6089403682b1055a14d4340862b0d863d740958129097237cc0f2425d8b1e117c2348fc101e9095e3708bd88497056462a42298c262f62112c85b11060a9c14a41858a7e41ac3658185030e3ce42c940f590b647cc07a8153210e220a111c1ab0b2d087e0718bde84370e1438241bf884e10a40b8c1bf02e104b62ab812d0b2506d637a86f303fe24a44c490610c1e154c2a888ca83570ba47a5862e80db216c1408d3b00da006a096c33f0aae1fbc35f858e80cb) (ReplayFast.packedGroup 6 0x412c252880f113a238c4d08913120a009407540f186e2151436b891b105627cc4b1811f08363d546c5828f133503ae06383710616048c07884c5083627cc4fb89f1121225445008115083e0704400819d0c7214c2073c3710dae001c3e382ef01a636646218309061628e426184bf11be06fc1eb83d513b1003e00387c7001e0c0c6ad8a0113fe27c460f811f111a371c13a83fb219e29fa069c0071b32089451840cd819a034c81c40738bbe1d0c2af80d900e5034e066801d00360c4c0399195093e1ac43d7846b21f101ce3a18f9100e5033600e801b001e02b205ac67f09e902b641f85df06da017407e87f9008e0aec27a8137190211fc056824e81330c6c8ea840b0eb1025e2ae867f17b2146c2e140738e86121c64a81bc803b006c069801d001a025c53b82cd04de0a140038a8f14fe150c6e38a33146228d44ae8de1013201cc1308ec9047902660078d5b0605025e00680e7001a4f8c007c75d236e084c2a7824d031633744168c55001d00761cd80d306da006c006801d05de29dc166826f050a001c5478543012e1fb411e80cd04c20dc41b78255060617e4023875d1a5247cc05a904f0ce228c451a8c0912d227c46f0830906c2106c08f87d3098a026205ac31b10b602d411a8a3118aa27c40ac8c59023d0336003831b10b60f9c066834b060621245618164803b034c00d800d003a039e1b98c90803b0c6c42d836d07ce03341a6834b2316036c424820d108e053400e816481a7006c41f80e714ee29fc200800d04de0a142a182cd05de001c5478d99146628c451a8a3913e2378446f80d3047a1b5c08f8d5b1df60e641818261073a07c42a7842708520e3c12a8e331356135c0b840d394ee29fc20082cd1b3228e446f8a351bc228cc4bd895d135a2a3c0038285001a09bc17787430dc201cc075824d032a0c0c50782f302ce0fbc3988801084e0e3c1e38e8d0a0a0402039ca7f04c20dd403980d281cf0e6c006883f04de0a142a182cd14ee0bbc00d8007151e025c3f6823d01ce19c45388ac3181228c451a830312d227c46f080cd06c2106c08f87d304c213140ed809986160262073c00d059a2a3c04b823d0dae001c18d885b050a09bc3768865016a28cc5188a35147226b41cc89f11bc2237c20d811f1ab609d4181875d019a098407385cb071e011c69491f3046a092c1df40e78a860bbc4d58bc1202e35542c0825509ba02ec064832f0bf2217432481bb05e210ba04bc0070636216c14287430dc2025c12b8a710c6628d408e8de101ce0c0c17988010a5e054c793846b08c247cc05b83bf05b2226c74a870c82a71b843a1885b07ce06542d18a0f02aa1cc402485f6825b2d3486f8b5a81cf236c71f80e6823b45ac39a8cbd090246aa080c4e30be903ae37087430626080c10682370e79039e12b88db23e218cc24080b2819b0f9c2a740b5812e193c568885b1e2a47f433683fb030a336c11a83e923e614ec23584ff0996132409580eb03d61a7204bc177046a4d6c34b40898cea142c307406f8aba19fc2e0402d86e20dbc016825480c722b442a879f012e115c8a9402d80ee0c0a00fc1d9044d006e006801b003e00b453b82cd151e07dc23e8a7f00c609842008c890112087a031c00d0036007c0168a7714fe11f40fb8a8f04de0b34003832500c501b62ae901280c710046e38c89012a28cc5188a351b5a27c46f08d1d016a1bd2016c063005a4532031c063271a4e042ef9039107e04b401c805c80c7018c5a18d7715ee20fc1be82931619018e031806d064a1f043c1806f146628c451a8dad13e2378468e8d651bda290405acbdf0ff6401c05a406f8f82371c6cc83fb17c620fc1bf8aee80db35dc6f68afb05262c42031c83f03c60dfc578401f8036003400f806319ae09bc547847d050a098453f8dc70a864b4a00fc00d003e018e5288a76803f006c006801f1dfa039c03182ef000e0b3413781f7047a29fc2008dc7012a01bc5198a351b0e0e6414b842b061a0c3c1384063801a507400680e70b3a3bf43c1883f06fa0dfc031806d146628d46d68d871bc2345446c883d0ff6113c5848b530a5e30041d4406d81ce371c97e40638f06039c0068707165a2d14583904d15e228cc20080470c5a36b4986853b19f6454a00fc01b001a1c5400f82ef059a09bc54781f708fa0a1453f85430802371c644809514660c0c4bd891b061a0c3c03b8cab13260e3c703401f801a20fc1be837f26d6007c46c807715e5007e03b8af08037006c53b914d003629dc00f802d831a082c1bf82931601006e00d802d000e44ec1b9883f000d00b600f801b00c63bf42ef839b020204740a981f704c200b41b6837104aa452c3ac402d847a003413782ef047e00b45198a31146a36b406682250ae60a5c379830b044e11540d3402d847a0914177823f01ce166c44688cd104a10143368423113a13d42a2825500da031c4f2802d08560c24498415382024e34096c0e7107e0dcc02e82650f760aec2dc825e823b4e0416640638736018c080c413207207dc0d2830280c7121c2ef85910ea2157c08090a08037007c2ef885b001a0c541f3801b00c61e0466d88bb035a2eea031c00d003e006c07387ed1dfa018c2cd839b025a08f4122811d1b324c340378a33146228d423c8d8713e237844c7842b0ef2401c4a09082825b3bf4006812d035e)) (q (ReplayFast.packedGroup 6 0x26450a413b861e0c3422a88c308ae00d438e88ed04f20f241d34129977237844f48c710ffe36a4227852f025104de00b811d001e215c908807b00821e040fb823d001a09bc2db87bd022a079445886370aea204449d853b09f604a623983bc823b01cc00740cd97be15d42d08646802f005c02bc00f10ae22c490f915f056a48b400484170a3e05aa00bc313001e215c00688b1242201043d880731a82005c6238057056242041a583872692431c37580af1bdd005e007807310ae48443d8807b001a09bc020823d01fe16dc3de811503ca11f44588d41050a151440884fb0a760ef40668473002d045600787b110ae48444588d4100e616dc020811508861fc429a80cd188e015c97b41158d1a0d544e0924280f720f403d80f18b96003c42b88b1243e48b400482b5082e14d41ab407b907a172c007800d071e01ec13e85cd241101ee0398857242216dc85887b1008222c4023862d00ce13dc27d873700f6245a076c38504262a74755934c81cf0c4c1c280808117115433e88c305e20f1c0cb808a805f0c4c007800d07ce103c0178844819b1b0436385f90d5901ee259868d17aa4612039c5b710ae1af43f489c0804b1b443c781f90de900763a186fe801f003400e826f14ee003c45e80ed004a172c066823d002201cc0738a7f1ec601ea039c00d04de01cc21a40cd804a007453b800f01da00342f385cb117a0e3c29f87490d96071c0e48eb117562062012c01d14ee003c076800d04de22f40738a7f004a08f4008807300f619b43388e310509026603589d680f7151436b8401000e0bbc09d9171112a18f4186830f146227c40304073847a1b5c00880ed000e0cfc3b38261060e0f1403981b10cfe157425e8f690eee09547d089f280e70c1c11e86d708020a141cc854312d627cc8b88d6f0eee19b409e84bd0485009600e80e714fe003c01280730bce00741e28307001a09bc2a28a770802003c07688bd050a19c403d81f70f4a3f3c4af8885055e113c1d287bd0296225436f86dd146628c44d6895712d216041d1836104ee009a03dc30714ee10043688ef117a245c4094830280e7003c2f3801d001e098490880f101ce009453f8a7701da22f41428073110a38cc3a4838c80e719c490880f1105a01ec23e800d04de100445e8bab02ce01cc4db8a31022a3a32039c54513e225c4186830f00c214fc3a487bd198d009600e8a7f001e179c00e800f117a29dc076833f1c4a07dc23e876704c200341378285004a150c779830280430c6c0a7401d801e22f4006801d169a00843d2811d0b9a174c04c8b5b00e62c02010c01d001a2d340078b7100422de408e85cb0b9a174c5ad8b0120922cf409b84251656033458b90450ada21c209bc14d2421047600e800f023a210c105837f0d5e2c0201ac4550cfa2314476863d006a3f8208ec425108502b6185867d1e321bda010c01d001a2d3400780210416210c04cc5cd0bce2d6a039c53f0eaa126407e8823121e3204801401d801e22f400e87a5028201cc8248099023a151441e85cd015a04dc99e931916a5050619f864f10f90476007801d0f4a22f40a892108133003c00e807320921e9445e800d165a3a1420087071472237c6f68b0710162c6c9a082e51a1901ce3d2800d1f9e1cfc370838101321cfc45e87a50dc2257c4fe882f0b9644d403940998e7e22f43d286e112be27f403d883101a6210200ec0e701320074006811d26063bf40a080ad815a40e20a0c545026e28cc48d88d926790476073801d001e22f40069211023a05044178313107a172c2e99135029a2bdc57c8aef0a7e238420083570cda1a1c3e8930d107e224c239836d231608842e283630ec60be43418820829b2f8c1c3879c828320f446c865b0d5e0e3a09bcd510ce22cbc8948b52823b37b441f8b0706fe1abc57841018a8a18f49784099801e22f4327809901ce003c3b3801d001a4c0c81c883d071e17346cf8b2f16a611cc200930c81cf4124007401d801e179c007810101ce412400e9039026e047420090df165d04de1b6825900b904762a290df163a4df499e8b2f078a3bec75f891b12ee28c44b593410852371c6418d6f057e05a200ec00d16360dcc00e41018202003a08ac89508e61ef47694101801a484407893e481ef236432d40f18e96086a073c8bd0c9e039c2ae867f0281039e01280f10ece3b9c276901101cd00963a5853f004903c63b3800d2605039e86f8b0881a70db402e8ee7244e03e412d4033806608cc3de8eb106d62e9c074838f0bb500766f68841003a2c1a066c00d169a003c45e88430b96174c29f87631602367c023847f01ee12ec2388bbd1c7216a204cc67f1c6101ee405860c80e71e9445e85cb071e14fc24c81831d62311c27e401d8e9214fc45e85cb071e00740238d9f1d6212ec24088190f5611c2012c8bd067e193c440887d1756061c46e86c70d0a32da00ec7490a7e172c1c780471b3e071c25d8481177a1b2a00dc15f0d0a18ba007c00d003600740668a77059a01cc11e87c704de0bbc2ef80070dae003c130809914fe216c04b80250a8a0c0c1798d5b048a305c5018a010cee361c48d89f100f6131420d409988020c1c0694025847e001c3e3826f05de166c1cd885b012e026412a80e7080a100c07883090616009451889f108361f4c075c4c50919009620184050f8e) (ReplayFast.packedGroup 6 0x33f20c1c009237d05f6004845c82f300242254177801226620b9c00907d505c60048d9c82d700242574169801219ba0b3c00924010596004819e82ab00241c9415380124e420a8c0091fad053e0048ce0829b002418b414b80120a920a0c00915fd04fe0048b4a827b00245ac413b80120fca09bc00907f104a600483f68243002458a411198fa364c518908326ad042e32585570d863ea43178243105a13bc70b858e8047009c3a585eb0a7e3eac2ab864b00363ac4051811102c2008a00dc0a300350166934874e808b1d2429f8044805f05e437a84e70532233a013c009004e00bc0fb8261059a01640cf810b00120a9413780ff0c7607dc11e86cf0f2a219c5128dad18fe35d4194830307320dc412a84a109e9042e1668009054a09bc07f863b047a1b3c3ca8261172e219c5128dad18fe098c1d6809f8012027a02cc059005e009c016826080b3002401782a503ee098401382cd0f2a09bc02c80ff0c76219c50f8545021311f40808a0a80b300240178a7703ee0a9401382cd0f2a09bc13082ef00b225dc5008a31072e2e8c72c8a2503ea07f46d689ad021620940cc81088217234c0858645019204142c1830b08aa231a085c5fb0f3e1d1c22b80c10b05042645681090a123d0202cc009005e07dc1528027059a09846278ba2805f009c029802f001235fc8bd4053907e0db402e82591dcd009e004810b00b207dc029823d0d9e09bc13082a5004e0e5c1b78371060609542f88399144a12da013c53f0216009c2e5805903ee014c11e86cf04c20ca4193836f06e20c0c12a8763008e12ec2278007022b00241528f9b0df1042e029802700b207dc11e86cf04de04540048261054a0e5c085833721d625642b58a0a821715dc2b7810a822b009c029805903ee0024130830b061214fc2e5826f054a0bbc090844f08aa230c4df80070252041c2ea859b17de0c0c3b181148253002411e800705de09bc22a8123129e15d42bc830b054a1fdc12a812903f607f4196825310de28ac0e088df057904a6185830917da27844b1833d22420f7c33e41218012098411e86cf054a001c88d86f2804f002402c81f700a608f4367826f04c20a9401380ff116e18ec0038101013e29fc1e88d3110de031c5128255245a0e62080c009060e2162013c05300b208f4137826103ee009c08081210a82150c2a282850bbe19fc798803e82430024152826f0d9e282c4ac8a1f13ae09840908a43072e1bc4434412180121b3c15283330dee15ec6784101820208f208ac13f02fd0406004832706560ca4185830910521b3c13782a51862040433e87a11f3623fa080c00910520ca419582a50c8a15fc4d78bb90e45009e02c805304de29dc11e81f7004e002413082a50202002415286cf023a098408282ef072e04542a485470fe623142b981f513ca28c419a8b3312ba23d208ec64313b5045636789711416246c4f28a3113ae287c0b98b331f9223c2082c3e10c8a03248754027801209840fb82a5004e04063d080ad87be07f472c4027801207dc11e86cf054a098441480ad146229dc4f28b3306160c2417780fb08aa115c33e802711ea191469a40fb8012079a056cc991852313c2b9897113c6016c05640f18012149a020c67f008101666bf8058819b00249c5407b871e20f202cc0530012204a029c0530122014c0398059001201ec13081f700a6026418181fb04de0a94003847d019a0e5c4348a251b5a257437c85791acd016603d826100a60164066c36d04b2212a02cc07b08fa001c137826103ee01640294079871608cc12d821d00f22e9a02cc099050a0c0c53b80cd136e28c400481fb0a860a9402c82e71742289450f8dad12ba376463d86f90672115424640cd801236fc1524091916e1f7c3a485f90a7e0244410881906aa0ab4082407b80f62c6c029901101322c1a03dc05300f6033403985cd2022026458440cd997601ea058c67f0aba170a04cc38b04b101ee029883d0b9a2c74039c0fb0e923dc4758872a80db23ec0b0405f8cfe01b2029c5e70012014c15281f704c209bc12a8285000e031c1b883d917422a345128309061626b44ae9089202e017c322867c80a70e3c02e8840808b17ac25d40418aba3da200bcf5d0139003e16e8ac71d5500362a28e968013003c00b8045001222bc6678d3d0f4a063c8248e211165002600780ff001a01041378545059a002402286ed002e05f403980b10b6e03c4251823d0f7a001c18386d700a64d9c1cc827704f609e44ac896b13e603d43e98121115a3d541e789252651014e51687788013003c07f800d00f609bc2a28045002e05f442b88b115a2196403985b714fe0f0c11e87bd000e0c1c36b80530d12487c916800904aa0e8428f8371018e1b1c31b8c2c80f7003c00b8cbb02f9015e00390e2808b003c00b817d01fe003402082ef04de07dc2a280b1008a16dc0398a7f059a1ef4003847d047a0c1c02b82850732014c7c18dfb138a27cc0664053860e15141778399141625ac4f989a901ea04040294041801e005c017cd7f02f9005e00787b100f607dc00b811d047a1b3c00780ff005e29fc006826f0a8a0bbc42b9211008216dc07882cd0f021ef41428115060607941798137025225b44e3813d123204ec1878098827b1b3c8a9893b13ae1684473413b861a0c3c22b803507fa04ea04cc6cf00a2)))) (q (q (ReplayFast.packedGroup 6 0x1fcc0528a3312ba361c22c812307321b6c49340a5904a0b245d988ac810b09bc0a58397010a289450f8a2b135a25746c38c1f11be066400b82cd0f8e222c412859b02960e5c13082ef086e029431d8545209622b444e80ab0f3e3d540648827024639942c140ab913a26443cd90e511421b62052c59b0082108c12a8b33104e33ba042c14b072e005c3d488688077006453b8017059a08f43e3816500760a1405280851461029653880708077006453b801702ca052c1cb8261013a00ea042c2610296005c03ccc4f0f522e8200cc019107d019604f8a7e80bb005c547405b860e2f2201fd00f1726016c3cf403b8aaa192c53a4017802e00ec38a80f1007e09842f2836f06e21ef43ef8eb106060da412a800714ee2e9c206917714fd00fe00b803b01a60c7c773403b802e00ec1fa837306de0c0c1b8800904a900ee00b805d04c200fc01d805d04c2005c1b78303010a0174130801706de0194181405d802e017401d80171dce021400b8ee700cb00ec01385ef01d61d8c299866102fd00ee00b803b0296098453b836f072e0c0c1b8809d016a095201dc01700330dcc00c40238456475a00bc017029201940a58397002e001c1fa810101fe08f436b8023050a152c8494023802e008c07f83f500ca0404003823d0dae052c1cb87b3151a00ec1374065802e0524032802300f21084066407980ca01e40f4807900ca005c1fa80ff0046027c04293ef1cde0c1c420941f0dae37b43d98b0680cb019400b88b70d12015442085cb226a2382032c797002d00ee05d85ec806711fc74e401780f200ec052801700460194055838f015e00cc1a9804906361cfc3cc86e10a7e09042fb840d1d7500ce18d873f0dc2322c46d8e3f0066210453b40af850a2bcc6c08b3e8157019405280230e7e01cc18d86e10a7e180c2fc8605048203e42068cdf06d629ac5f2815b105e0d74067816d14d901ce3708c8b11b60e2c71f8ebc80cb01e401d8017016601cc057806480e70e3c05580cb108201ca057c017014a065401188db09021cfc3708c8b1d620c7c119908d0f7a01e401d80b30276429c41c85590c6602bc05b81910c6e07a40bc40cb82a6442c09e40b3802e00ec03c80a50132019401185f90a7e181406c81950e7e1b8441c8633015e02cc05b8f270262071c0798135092e1ce439a83590f7a06e4336888b015704b453b40659462313c03280ab029605ac79440ab8c764fc2032c065163501ce53f826104aa4174137403b8046029439f80ab0d1601cc01d40ad881a004a01dc53f0bbe121c01d92488157080401140a5802e20fc0a5826114ee0e5c04ec23d05de052c00380110dae2e845138a1f13ea307c08f87d30eee0b1463e8c0505861314300889d0246181a04bca3b111502163aa853f0bf203ac6cf8047071614a469491a700d20724065401b863644d4081840d250641c200bc023012e029404e80a3002e02140af831b073e4214328801a813b02941308023012e052c53f800512ee29dc39f853f013a18dc3288179080243cc3de82e5236902762c2826f00be29dc0a5809d0536095204ec53f02960014518897714ee17e42008ee324ca19b48e7401b82be1a1439f86e10036090c22490a71479005e0568eb10e7e1b8429f809d002e2a7c328409d8c06042200bc53f1d62028c39f86e1002e01242fb90a7153e01a40ac809d01c618ba00bceb1014602ac01e82311c761ed43d380168157028c8f38681015608b409540ad815a071c0af8685010a028c39f853f0bf218143af86c30f6a193432884cf021e482c2b1410991f6158a056c53f0bf2181405640e38d02133a056c6e10c061cfc37086190fc5029604b80231afe017c2c280a4812f01e4056839b014620fc0a5826114ee08f41378097050a0c6c00380110dae2e845128a27143e0e644fa8c1f0612047c6a3911f111a038c13a83fb05160ee41e08159026d03ee62789f110ce1ddc31b8850812f008c05680a30bbe025a075c53f02c502b603c80ad169a29dc1c490df00822d6a056c079107e098411e826f14fe052c0028a3112ee0f4418382ef020a24442008dc7033210a464187dd0289029658d90df163901e6210802280cb04fc0028b2c804700840a4883f029609840fb8021116e11f40b9823d00460c0c1cb802702e622dc07f814b0ec614fc2f58e290d3e0d5414286c10a9618dc08489728047040407f814b03f638647ba83d10a9629fc0ab8284804320fc53b8021107e07dc130814b072e0b343ca8e5903ea2e8c50f8c1f144e378405689f51fba051a010c83f029607dc130819f107e009c177814b03ee098453b83970fee067453f80fb00420a142b4800708fa2e8472c8699144a289c50f81f512ee28c44ae89f512aa066403c825523a6008c338854b221629c416587d701d60192010c31b0aaa175c8f08021226a0e7c052803d0a2e3e041a940fb907e29dc177814b03ee09841cb87f7033a03ea0bfc53f0ec6011c0bf85331dbe353a07dc83f047a052c1cb826103ee0bbc0138569000e004407d80ad1cb21a645ed818f03ea25dc4f28a31093a06220cfc303000e2fba0cec307000a10044bb8a31111e43cc44685e9033225d415f81fb03fa0bd20cbc2850a9604220c4c95b18f900260048188832b00243a94019801200620c7c00903a105b6004816c831b002425a41858012) (q (ReplayFast.packedGroup 6 0x242c0068b510b9a2d0a006c0050626066c14980c10796003c311941f0012043407f800d047e1b54030879505d60c3c5d7841b003e13140d3401da31e030a007c00f107e00b48c5806f00fe00749f1400f907e00b403f93e3107e00b48c5836d001d01be002883f005a082c8c5806f01a620ec41f802d00fe4f8a069c0d306fa189a03fc005107e00b48c58abb1fd20abc09481870306037c037814d06da17cc6dd8599094e1b2a016c005107e03cc07a854f236e062c09482ab00fe0db410983131a5e059c037814d049a1d740168f0526ea09cc25583a1045e129c71b86c881eb001441f80f300de03d403f8407107901fe002833b107e03cc037807f01eb0dfc0be40f380de01dc00281f1000a03cc0378171052623640bb40f38b160012078c64d0d02132412140db8aaa175c79140d181a20012037c06f107e0db4059918b01b6001439f8f4d009e14fc2fc82410c0a071c068c0f901a204d206dc83f00de02cc8c580d304160014027831306da1d2429f85f90c0609043cc8a6b038e03e40db83fb026a1b0c068863709021cd43de818511a901be41f836d00de462c007808327c5035e8f485cd01630df45834083800a0c4c06f8abb1fd217bc1a78a2302a20abc0c181dd246e01a42ab81c90a7e0d8c36180831c6d003e0028313001e0b745f180fd0bc64c1c1a58037083206a484c85c30b8e036c0a8849b029e091a037c005107e01bc1bf86af028101be06b806f00f201ea037c005107e0a4c0e780eb01ae01bc41f81cf06fe2bbc5788401079618ec3e88ac880df001441f829301d620f4002855d05260c4c1b685cb226a02c4037834708e62afc92140e386fe2bda06bc005107e0c4c0cd80eb107a001441f836d01ae2a6c10383130336172c2f080c701c600843b1853f011e18dc1a5816705f60f0c099881d10d608843de8ac081d70dfc57c40dd800a081c2f587210c6208ac10280dd011d038e00282070b96031c390808f004208ac06ec2fb0265035e00282070626175c89a863100420d2c09482fb026608ac117863481a70df409040cf8d020972066c005068e3202065c7551cd5032638e88d10d2902d605a8866818f00142e586308187251c5a1408d9db21e542f0407f800a0c4c1c287510422393c1a08cab046602349878cf70366068c0c1807f0691021e00286e125b5020e04380830bfd03069068b2c816b18ec9a340af800a46bc3928068808b194434286148087001405983130a7e1d242f580af009201140218537016a065405e91af0b0e16346c88ce710721cb440e40bd800a17ac189853f0e92009c374823911f642343a086c30b5e337a05ac5eb0a7e1d24325810b004e1a1447d40b3800a08cc1c2878a815f00142c283130e92026406f83870f32288a055c005070a0732052c5eb0d1230f42aa81031ffa0a44810409d869e0012042c005072222dc29f87630bf2367c0238629097610ec9558355204e387203cc6af000901ce53c800480bb00142fc853f0eaa0c4c31283870b3e429c96d811b217209440c186ca80b7015445b868900a724dc4704041800a037c02a8fe915760abc91b403f95de1744597403b9902329a016c00504264422014cdef0009009e00285eb0e410086002820f040a46bc10b40198e06001200bc325000b005c00c805304c200b4029802114ee027c0138053004229dc07f8017059a052c1cb826105de006453f8307000a25dc50080dd007609bc2a290fd0c7604145128a1f00b625844ae8967018e03d412a93d306060bcc1e6842f0386247448f885500521e7c28785150f363c5a01dc03b004f014c00b82cd04c2052c0fb8ba3143e008453b80ff032e014c013802114ee26cc00c4021802e014c0a58261004201e4518402180a6052c1cb8085002e006401080410b0a09bc166830305e60a1413082ef1a8e2ecc41288ad007e28ac46f842f0376005c02982cd04c20bbc0a588251a8e2ecc456803f144e378451289ad0232269c443814d00ba222c33687a9100214bc29886c90b96138a02ec05300b9010600c86e100a60a1400b82cd04c20bbc0a5874519161ef404e8a7f00e600ec137838f0a8601044db897b189e28cc01f80a4813b014c13082f70295021601080850032005c4438228810b014c0a58017151e049a010c8870041014e029801880830c6c9e4823311b638fc23987168077161400cc03b01fe006402082850a9608f42df80170202027c52e815480c31b3c85589468083006401d85bf0082009c344806106da0dc42b08f6904a9018600b8019029600ec2df80ff008209bc06b8a2713ea378411e82cd072e0bbc3d48101013e06341d687bf0836401c0828a7f04f603044ec4041803200ec2df804106de0dc4181886104a9010600c823d002e0b340a58397007616fc07f8c3b0d1229fc2ee82550f5206340aa83ad0dae1efc13d8a27017a030c4fa8060807700640208285007609bc0428a77002e0b3411e87c70156289c50f8de1183e2094164888d1766107442a84e5206e200a020c01904c202141b8825514ee052c1cb809d0081021600c8a77047a00ec137808500320a1453b8017059a08f43e3814b072e098417780ab144a287c4ae8d87183e116441282c9176622740918399066e1b6c06088c4815700640a5823d002e0b3453b8437050a1f1c2d3839704c20bbc5028b93007e) (ReplayFast.packedGroup 6 0x19c04086430c8a1e7a00dc0670006001c0fb86cf00620f6c5138a1f031e27d460f828f0eee31f426d8114802f019c15b8403019e0332007c0670006020406080a300160a141cd823d03ee1b3c53b8569001e095400b8303263e279c1bd8007002200ac3368c7d003628cc1da8dad005e02c2015c64b0aae18bc7d49190803731f40888a33128a361c5fa8074802f192c006c07f01b9002e00180c1073608f40fb8a770b3600ac12a80db001a0c0c00d826f0102019c36785450c7600dc08e837b13ce4c7c00580e30e3a21ec252400b8102019c98f86cf080a23c4456889d144a28ac3cf89911b0e246c1ee81c1018a05ec053800b002d00de82587db146628c46c3896901121c6200dc067000607dc53b823d001a0c0c4f3931f01b603042eb800300ce02042aa839b047a07dc3678a77000e004401b86410c7e006c38e8677127e044201bc00300ce07dc53b823d0c3602c4512866d1b0e4fea00dc0670102190431f879f0e3a22b449f86750221003601580c101c2175c2aa814d004201fc00d8127229604040e591af006e0032071c80d00cd03862ef80c700fe006c8a5800881b7019c001859b018208f40fb86cf14ee19fc2ae80a301b6001c0088405080603ec4f28a31098e31f2015c02b0181036e0018067047a19fc2ae80a3000e0044066cc0501f628c2065c067280e3442061c67b0cf222b2060c00314fe000c0338a77000e00448bb40b18006019c53b80111b6d020600182ee80cf000c0a5405b8dc6032a01dc5570181006607081550f6a051a004c0cd0079000e004809f000600ec0a0805b000600ec0a080190102058c0338ab10279019e0048033818e036c06180b101ae05542aa85d7226a045c033923f09a244cc01984ea810301c400c4003803200ec00480c7107e0db4040883f003200ec0e7803b23160024075816b00060dfc57d40818102462a05cc0c7014615740878e110dc6146c0b080b902d60624071861f05b21a4206dc5550bae053406d411780ce02c4080410f814615745ec40c1821e165a02dcd77027d00b60e08175085d00a632580288033006401d802c8033006401d811700b600640a9803b0012031c03f8109020a02ac20691a100fa047c06980c1107a172c010415380320024056c0c700fe452c05691e10079045e0a2883c81ef3b443bb40298aae028c014828902da1b9c0b082228133057c3a491e7231226d424081608033006402dc03b2329006600c809f0011006602d807f0031016e01d8116803300ec00480c7107e073c075801913ca28c46928ccb180900ee02d803b11b2026413e403b80f600ec12c81530cb5026604c803b8076016c13e803b02a603da01dc009013e05f400480c702b6054c01d817711b205c20a9c02b0011043e3298657021e02c403440e782a6013c0828157075e2f62002c0e70009063687c80048317153c0024189895a00120c2c207000905fe41d8004809f013c002417d83e200120bcc72100090206040800482db30fc002416b8df600120b4c6230009059e126800482c70cec002415b833600120abc24900090556380800482a72aec002407d80fa00120a8cfe90009053e5f18004829b18c40024147939200120a2c407000904ee2208004826f46dc0024135a55a0012099cd91000904c66738004825b0ecc002412797ba0012091c2ff000904868ed8004823f0d04002411ba7ba0012087d3370009043690d80048217490c002410999560012082d2510009040e85f80048203430400240fd9e9a001200bc01711f103e600b891481eb005c18840f398560012070c0e1000903b6189800481c70d1400240df802e0e0a06bc3510009034e1a68004818f0c5400240c387c60012060c3e5000902c610a8004815f0834002409d841e001204dc21300090236102800480ff0e14002407b870e0012037c0050c4a429c308405b8046002201fc0050c96155c9ee403b80f2002401193e5005700141c383151d563c7c07e80ad0075008e0028fe915760abc1f280ae803f00143a4804f04821034956400f800a028c06f85570be64f742ca86570ca6117c034933704120584151400d8a7a1b0a004c005107e0db400780092316003410991b70a9e059c0c581290556008c00f80ed00f5007e3778004801b001400b805b107e00248c5823f001e03fc071801f00564fa43ca883d016a101c5128a27143e0dfc0758dad1b0e37845258aef15e21b3c7e48c7f22a61f242a284550daa122c006402b907a001400b883f0b9600248c5836d040e15a402d801f01c6003c11f80ff0c46007407581cd018e00fc0468ed90d9e1c84010808f0c6e0d041458f13172e01f45128a27143e00ac2188dad052e25541bf8af30a96458c36a830f152e06d202dc009005b20fc1bf8140803f003c004801f107a016c1c7401f907a00142e5883f0012462c1b68207001e031c45b853f0e5e0084047921b16750076002820706261a6c4e08bbf248612241b24009907e007c00e809d0011007e00281f10013003c41f8009003e20f403980d6803f0014004883f0626003c1b680df1fd22aec51182090136060c094923306ee4dfc2f78355279d0076058800f00e623648f4400d924626840ff85311c150026002831303360a4c0b4883d000a003c004862305260c4c0cd80ff021a030400e8a25144e287c6d68d8713ea))) (q (q (ReplayFast.packedGroup 6 0xa142a5800d04aa003c137838f0c7604944338b97144a289c22a8dad135a25ec6c3829717da352c53e8c0d03a602fc246400f8002019c001800702ca002400680ab04aa03fc142854b00fe08f40fb86cf0f2a03b42f58185029a009c04780210c6e0484093811f10ce458c1e18a7f00fa28945138a2b061e0c3417586730862361c6f087c90919003600080670006001c040816501fe0024142854b001a01fc11f823d03ee1b3c3ca80ed020e027c0ad80470bf229fc05a826f02720f2c0658061144e287c515803d05d6115422b830f061a37844aa84f911be140401a896500a2037c0454009801a01fc0768073001e002420b8012801b1054085400b8002019c00187a8800f000400182cc8003002c0a4806700060044137800d0c7629dc00b82850ce23b9453f80010016001c00e806f02890036001800100161cfc04386e1214e01a453b80050482180c003804500323d7470b8049022500060068001002e006c00ec06700060a1400580b30e920044137863b10ce28944d6897b1aaa113c29f8503077a2ff453b401b80060034008800b028a024400c8a76802f179c00540018006019c040801b04aa007400b830306f603fc53b80110016051413782850a86302c0fb802b08ae000400f8a25143e28ac4d68c1f11be05bc44682ed0d51007e0018067002203fc53b800b0036051400e828504aa09bc2a18c0b002e0c0c1bd801f14fe14fc3a4802b089e0ef4242839f0902028c00388690c360f0c31b8d9b118201b2000c0030036007400b853f00161d24015844f077a11cc0fb801104de115423e8007050a150c07f814504aa29dc2018023144a289c50f897b123627d463d85ab0b62222400081db0ef100ae00180670102004407f8a770016006c0a2801d050a095413785431816005c181837b003e11f400381f7005600bc0188a25145626b446f816f009a0bb438e403180ce02040188a05025e1c72017c00304de23ac4468a331b5a26b448d86f90b0202840f980f88057000c23e80070036007400b830304aa03fc53b80110016051413782850a86302c0fb84030046289450f8dad135a31ec37c8d55115a07e401540238006019c04083fb002203fc53b800b0036051400e828504aa09bc2a18c0b002e0c0c1bd801f14fe028c00381f7006221a430d812f11e20f0c31b8501052a366c4608d7d013208ec01e401f8006019c040800704de150c0fb8921080245dc5128a27143e28ac3eb89ad053e307c46f816f009a032200ec05f0015006e033800301fe29dc13380198006019c005874901da17e403d804f003e1e641208a7f038e034463691768023002c2c280110292002a008c00300ce006c00c80c714ee00440fb800b0e9202cc02c853f0bd601241428537097619c405e8637235e16346db81330262356200dc0190052002a00cc0430015005e059800a80230044048800a8023008c008800b00f605fc04140118006019c005874b02ae00fc0ad811b000e11f418280d90c6e02a4077400d800605ca005c003047a002c07f800700220a1400b800d04aa0e3c03280670102000c137863b0a961b5c1e588691a6228945138a1f1456031405f89ad12f6246c4fa806b0ce6300c18687d508a2123413b84c50ef90036006800b116e027c02e4017884200360018067001622dc0068011000e03fc137828503ee005c3b1853f1c520d54042838f01da027c03f8a7f079634c405d811f01a602740c18129030e078200bc00301fe09bc11e80070606019403380810c76152c36b83cb10da28945138a1f1b5a361c48d829f12aa1b546388d1d25020c3c01a400d80ce000c00b825503ee002c07f8011050a152c11e86d7000e027c02a8a7f079600644368a25144e287c5158dad1b0e246c4fa86d50ce60c3c3e9800d06060a7c6389281089e22b42f5859508a602ec0a181c102f5003600588b7001a46bc32e809d05f6043468640198016015400b8637001622dc29f85eb029a41aa00bc0410015004600588b70d1201549168052801f01fc2ec801c8017000c0338a77001e005c137800b050a19c400c400b8006019c007801704de18ec2a280c10736002c3768a77047a001c00886d7012e26e446a81250cee19d45128a2707f6100c4d689f5029e227440787790eee09544c381db097e131407a80bf22c900660038011012d005e210800a801f000c033800b0eaa003c06080a3002e001c53b8011047a1b5c0b5806f0032006c1fd840b111a310c46a80cf146212f431b80fb048620cc2b18159015e29b200dc1030146366c0ac80e5024601a200cc53f0eaa1e9c326846b00b606341de8ecd0255005e060800b0eaa11b400c803a801f002c05c80c08017000c033808100160a1453b800f0ce203041cd823d03ee1b3c003801118fa28c4627803100962514088400f8006019c005828501820e6c11e81f70d9e29dc007826f000e004400b8303263e279c08e802f0162186c33d8679144a22b46c3801b0b4234ca017c067010219140158807128a030c08840178006019c11e8a7703ee002c00780c1000e0044142826f0a86028c06386cf00f209541c78c0b1356006c45682b70806005c0678c0511aa310c2b18a310c6e12f40468c4f048621a407283c301ad006e001806704de150c4d5800703ee1b3c4bf801b0056186c5128a27135a27d407b8d548057) (ReplayFast.packedGroup 5 0x445128dad0e4607bc6388a2b11be289c6f082850f8a1f0c53f815102d20954181837b0ce600941798e03115a41d4270879e8023001c0018067000207dc4a38064801f00044d98008800b03fc000c067001600040038003001229dc547800f000a0c0c008801314b209ba009c0090b0a003a008c0090002000c03380070102002c007800506061b8400880ed14ee2a3c05182570ac602bc11c81ed04ea0bcc6ad8e57275e28041ed83dd189e27c40ea8db0801f002c03380090006004453b800f002a04141fd801304de10b4142803901c1004e00080090006002c033800f002a04141fd810901d201fc0088a77151e039c0098181050a176c46a85cb0c6e05e200ac0030002019c040800703ee29dc547830305e62ab404a8e5b1402100c20283db07ba27c44cd90ca802702b4004400f8012000c000800700ce020423e81f7002229dc547802904de004c142800f06060bcc04a811d1cb64ebc20181a107b60f7433c89ce801f002c0338007000200240018011002629dc54781f70212041400783fb0d0223546448637097a090c03b85668027017c00440118016019c001800114fe29dc5479176801f0024001839f0209003638a8009800e000c033800f01fe0044137863b0016219c5138de1144a26b4006823d1a860c0c09b817d001202ec1c790fa8023001c0338003001e003411e816306060bcc00580571402313c04f8d1114fd003e0338003000e003411e8a770f8e003c137800b22ee29fc00883031ab628044ff8c4f183e019c0408007000608f43e3888d172610dc12288f08023000c033826f00fe026c09b818b025a05f43ae80fd020202ec07283c3105a03841c7914b114a34c4078400f8002001c0338003047a29dc3e3800d002a01c4236830300162b0c6ad828514023ff462786371af600cc53f400d8002000c0338081000e059407f823d03ee1b3c3ca800d06060bcc00782850a96004c12a837b002209bc1c7863b10ce077c5128a27145636b44d6897b1b0e0a5c46f802d14fa303403140118002000c0068303002601240f2823d03ee1b3c0b285eb00ca019c0038795128e004406540138002019c00380810006059407f800f050a152c0068303047a07dc3678795013e29fc4a383cb019601845128a27143e0bac187830d1b5a37844aa8bed1f66380c0f784e102a200d4137400f8002000c0338007001a0c0c0f2816501fe08f40fb86cf0f2a01cc2ef8049001e09bc31d8867172e0046513844f1bc2057425d400f8002019c0038003001a0c0c0b2807303ee1e5411e8c3b014a29fc31b87bf07a500360008067000e000c0b280ff047a07dc36787950012)) (q (ReplayFast.packedGroup 3 0x35407985fd193e118405b4013800629fc0058067001200140018007001a003c2c2826f0c761b840b383d306050036002800d0002002400180670016001c00786e10e861ef439a84851b4e1f143e1858504de18ec6d88a271bc2151491e83691382064c09a81190276269c67a905f1c05003e000809f0016001c0338003000200240078a7f249e05a4181400f800e002c0338001000600140fb800f04de11f431d8b970c3628946d687231a3a287c4aa87c5024a0044142809f0002002404080050006074c53f830f02d200d40fc8302802300040498008801f000404f80010012000c002800b000e019c04081f7001e) (ReplayFast.packedGroup 1 0x3380050016001c001800900020044007858504de18ec6d88a271bc2003400980c710be4c943198d5b0606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476414 : (runProg 6 (evenMask 217) (s2476414,get4 s2476414 0) p2476414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h52 h53 h58 h59 h61 h64 h91 h100 h112 h122 h123 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2883 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z3827,Z868,Z868⟩,(R u32 Z1538 32),Z2278⟩,⟨⟨(R u71 Z310 71),(R Z3207 u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3942,Z1035,Z1035⟩,(R u100 Z1775 100),(R u112 Z2410 112)⟩,⟨⟨(R u91 Z516 91),Z3422,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1214 u96 96),Z4031,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1958,Z2571⟩,⟨⟨(R u70 Z667 70),Z3623,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1395,Z4165,Z1395,Z1395⟩,(R Z2141 u58 58),Z2753⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3874,Z898,Z898⟩,(R u32 Z1598 32),Z2311⟩,⟨⟨(R u1 Z376 1),Z3257,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z3966,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1835 100),(R u112 Z2462 112)⟩,⟨⟨Z559,Z3472,Z559,Z559⟩,⟨(R u121 Z1260 121),Z4056,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1997 71),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1445,Z2175,Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3898,Z952,Z952⟩,(R u65 Z1676 65),Z2339⟩,⟨⟨Z431,(R Z3312 u96 96),Z431,Z431⟩,⟨(R u7 Z1122 7),Z3984,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u53 Z1864 53),(R u112 Z2482 112)⟩,⟨⟨Z584,Z3519,Z584,Z584⟩,⟨Z1301,Z4114,Z1301,Z1301⟩,Z2064,Z2675⟩,⟨⟨(R u32 Z751 32),Z3733,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1480,(R Z2217 u123 123),(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z3150 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z991,Z3920,Z991,Z991⟩,(R u100 Z1722 100),(R u112 Z2368 112)⟩,⟨⟨Z466,Z3341,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4010,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R u121 Z2516 121)⟩,⟨⟨Z625,Z3569,Z625,Z625⟩,⟨(R u91 Z1365 91),Z4136,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u121 Z2106 121),Z2691⟩,⟨⟨(R u65 Z828 65),Z3783,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1500,(R u112 Z2255 112),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2888,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3832,Z876,Z876⟩,Z1550,Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3231,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3946,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1783,(R u112 Z2414 112)⟩,⟨⟨Z528,Z3434,Z528,Z528⟩,⟨(R u57 Z1225 57),Z4038,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1968 7),Z2583⟩,⟨⟨(R u70 Z674 70),Z3639,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1405 91),Z2150,(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z3878,Z925,Z925⟩,(R (R u32 Z1610 32) u64 64),Z2318⟩,⟨⟨(R u65 Z396 65),(R Z3262 u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3972,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1839 100),(R u112 Z2466 112)⟩,⟨⟨Z564,Z3495,Z564,Z564⟩,⟨Z1271,Z4061,Z1271,Z1271⟩,(R u71 Z2003 71),Z2627⟩,⟨⟨(R u71 Z720 71),Z3707,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),Z2188,Z2792⟩⟩,⟨⟨⟨Z188,Z3096,Z188,Z188⟩,⟨Z972,Z3902,Z972,Z972⟩,(R u65 Z1684 65),(R Z2353 u48 48)⟩,⟨⟨Z440,Z3320,Z440,Z440⟩,⟨(R u7 Z1129 7),Z3994,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R u112 Z2486 112)⟩,⟨⟨Z599,Z3531,Z599,Z599⟩,⟨Z1312,Z4120,Z1312,Z1312⟩,(R u57 Z2074 57),(R u100 Z2679 100)⟩,⟨⟨(R u112 Z778 112),Z3739,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1484 32),(R Z2222 u123 123),Z2812⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3926,Z998,Z998⟩,(R u100 Z1730 100),Z2374⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨Z1170,Z4014,Z1170,Z1170⟩,(R u6 Z1924 6),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z635 6),Z3591,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4147,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z2117,(R u53 Z2701 53)⟩,⟨⟨(R u65 Z835 65),Z3789,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2259,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2896,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3839,Z884,Z884⟩,Z1575,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3235 u61 61) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z3952,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1826 100),Z2419⟩,⟨⟨Z540,Z3445,Z540,Z540⟩,⟨(R Z1237 u27 27),Z4044,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1976 7),(R Z2592 u122 122)⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,Z1415,Z2165,(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2941 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3882,Z931,Z931⟩,Z1640,Z2326⟩,⟨⟨(R u65 Z405 65),(R u112 Z3293 112),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3976,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1846 100),(R u112 Z2471 112)⟩,⟨⟨Z572,Z3501,Z572,Z572⟩,⟨Z1277,Z4081,Z1277,Z1277⟩,(R (R Z2033 u36 36) u48 48),Z2636⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,(R Z2194 u59 59),Z2797⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3102 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u52 52),Z3906,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1698,(R u112 Z2359 112)⟩,⟨⟨Z450,Z3325,Z450,Z450⟩,⟨(R u71 Z1142 71),Z3998,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1902 u69 69) u117 117),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z609,Z3553,Z609,Z609⟩,⟨(R Z1320 u122 122),Z4125,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2081 57),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z798 1),Z3756,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2233,(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3184 u58 58) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3932,Z1002,Z1002⟩,Z1744,Z2394⟩,⟨⟨(R Z500 u27 27),Z3382,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u32 Z1178 32),Z4021,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1940 70),Z2560⟩,⟨⟨(R u6 Z647 6),Z3596,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1387 32),Z4152,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2124,(R u53 Z2707 53)⟩,⟨⟨Z847,Z3803,Z847,Z847⟩,(R Z1528 u96 96),(R u100 Z2263 100),(R Z2855 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2906,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3861,Z894,Z894⟩,(R Z1584 u96 96),Z2303⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3246,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z3960,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1831 100),Z2424⟩,⟨⟨Z553,Z3465,Z553,Z553⟩,⟨(R u121 Z1252 121),Z4049,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1988 71),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3665,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1427 u96 96),(R Z2169 u122 122),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z939 91),Z3886,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1661,Z2334⟩,⟨⟨Z417,Z3301,Z417,Z417⟩,⟨(R u7 Z1113 7),Z3980,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1850 100),(R u112 Z2477 112)⟩,⟨⟨Z578,Z3510,Z578,Z578⟩,⟨(R Z1293 u58 58),Z4087,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u112 Z2045 112),(R Z2644 u123 123)⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,Z1476,Z2207,(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3137 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3912,Z981,Z981⟩,(R Z1715 u36 36),Z2363⟩,⟨⟨Z457,Z3333,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4004,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),(R u57 Z2502 57)⟩,⟨⟨Z616,Z3563,Z616,Z616⟩,⟨(R u91 Z1353 91),Z4130,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u121 Z2098 121),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z806 1),Z3776,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1494 32),(R u100 Z2251 100),(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3199,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u53 Z1019 53),Z3936,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R Z1768 u36 36),Z2399⟩,⟨⟨(R u91 Z506 91),Z3388,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1196,Z4026,Z1196,Z1196⟩,(R u70 Z1949 70),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3616,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1391,Z4157,Z1391,Z1391⟩,Z2132,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z858,Z3809,Z858,Z858⟩,(R Z1533 u96 96),(R u112 (R u100 Z2267 100) 112),Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2884 u52 52) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,Z3828,Z872,Z872⟩,(R u32 Z1543 32),Z2280⟩,⟨⟨(R u71 Z311 71),(R Z3209 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3943,Z1041,Z1041⟩,(R u100 Z1777 100),(R u112 Z2411 112)⟩,⟨⟨(R u91 Z519 91),Z3425,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R Z1215 u96 96),Z4032,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1962 7),Z2573⟩,⟨⟨(R u70 Z668 70),Z3632,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1399 u27 27),Z4166,(R Z1399 u27 27),(R Z1399 u27 27)⟩,(R Z2142 u58 58),(R u53 Z2754 53)⟩⟩,⟨⟨⟨Z35,Z2911,Z35,Z35⟩,⟨Z902,Z3875,Z902,Z902⟩,(R u32 Z1601 32),Z2315⟩,⟨⟨(R u1 Z377 1),(R Z3258 u123 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z3967,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1836 100),(R u112 Z2463 112)⟩,⟨⟨Z560,Z3488,Z560,Z560⟩,⟨(R u121 Z1261 121),Z4057,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1999 71),Z2623⟩,⟨⟨Z709,Z3690,Z709,Z709⟩,(R Z1450 u61 61),Z2177,Z2779⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z953,Z3899,Z953,Z953⟩,(R u65 Z1679 65),Z2346⟩,⟨⟨Z433,Z3317,Z433,Z433⟩,⟨(R u7 Z1124 7),Z3987,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u53 Z1866 53),(R u112 Z2483 112)⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,⟨Z1306,Z4116,Z1306,Z1306⟩,(R u57 Z2067 57),(R u100 Z2676 100)⟩,⟨⟨(R Z761 u48 48),Z3735,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1481,(R Z2219 u123 123),(R u53 Z2809 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3155 u117 117),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3921,Z992,Z992⟩,Z1724,(R u112 Z2369 112)⟩,⟨⟨Z468,Z3351,Z468,Z468⟩,⟨Z1158,Z4011,Z1158,Z1158⟩,(R u6 Z1920 6),(R u121 Z2522 121)⟩,⟨⟨(R Z627 u69 69),Z3570,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4137,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u121 Z2107 121),(R u100 Z2692 100)⟩,⟨⟨(R u65 Z830 65),Z3784,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,(R u112 Z2256 112),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2890,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3833,Z878,Z878⟩,(R u91 Z1571 91),Z2291⟩,⟨⟨Z315,(R (R (R Z3232 u59 59) u61 61) u64 64),Z315,Z315⟩,⟨Z1057,Z3947,Z1057,Z1057⟩,Z1786,(R u112 Z2415 112)⟩,⟨⟨Z530,Z3436,Z530,Z530⟩,⟨(R u57 Z1226 57),Z4039,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1971 7),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1409 91),Z2152,(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z926 91),Z3879,(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R u32 Z1611 32) u64 64),Z2323⟩,⟨⟨(R u65 Z399 65),(R Z3263 u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3973,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1840 100),(R u112 Z2467 112)⟩,⟨⟨Z565,Z3496,Z565,Z565⟩,⟨Z1272,Z4062,Z1272,Z1272⟩,(R u71 Z2004 71),Z2630⟩,⟨⟨(R u71 Z721 71),Z3708,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),(R Z2191 u59 59),Z2793⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3099 u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z973 u52 52),Z3903,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1685 65),(R u112 Z2356 112)⟩,⟨⟨Z442,Z3321,Z442,Z442⟩,⟨(R u7 Z1130 7),Z3995,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,(R u112 Z2487 112)⟩,⟨⟨(R Z601 u5 5),Z3540,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1317 u122 122),Z4121,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2076 57),Z2680⟩,⟨⟨(R Z786 u96 96),Z3741,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1485 32),Z2223,Z2813⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3927,Z999,Z999⟩,(R u100 Z1731 100),Z2380⟩,⟨⟨Z478,Z3376,Z478,Z478⟩,⟨(R u32 Z1172 32),Z4015,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1925 6),(R Z2537 u117 117)⟩,⟨⟨(R u6 Z638 6),Z3593,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4149,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z2118,(R u53 Z2703 53)⟩,⟨⟨(R u65 Z837 65),Z3791,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,(R u112 (R u100 Z2260 100) 112),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2901,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3840,Z886,Z886⟩,Z1576,(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3957,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1827 100),Z2420⟩,⟨⟨Z545,Z3446,Z545,Z545⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4045,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u7 Z1977 7),(R Z2593 u122 122)⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,Z1416,(R Z2166 u122 122),(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z933 91),Z3883,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1644 1),Z2327⟩,⟨⟨(R u65 Z409 65),Z3295,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z3977,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1847 100),(R u112 Z2472 112)⟩,⟨⟨Z575,Z3505,Z575,Z575⟩,⟨Z1283,Z4083,Z1283,Z1283⟩,(R u100 Z2038 100),Z2639⟩,⟨⟨(R u71 Z729 71),Z3715,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R Z2196 u59 59),(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3103 u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z977 u52 52),Z3907,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1699,Z2360⟩,⟨⟨Z451,Z3327,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4001,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1903 u69 69) u117 117),(R u57 Z2496 57)⟩,⟨⟨Z610,Z3555,Z610,Z610⟩,⟨(R Z1321 u122 122),Z4126,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2083 57),Z2684⟩,⟨⟨(R u1 Z800 1),Z3757,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1490,Z2239,(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3187,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3933,Z1003,Z1003⟩,Z1746,Z2395⟩,⟨⟨Z501,Z3384,Z501,Z501⟩,⟨(R u32 Z1181 32),Z4022,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1941 70),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3613,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1388 32),Z4154,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2126,(R u53 Z2710 53)⟩,⟨⟨Z849,Z3805,Z849,Z849⟩,(R Z1529 u96 96),(R u100 Z2264 100),(R Z2856 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2907,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3866,Z895,Z895⟩,(R u32 Z1589 32),Z2305⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3247,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z3961,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1832 100),Z2425⟩,⟨⟨Z554,Z3467,Z554,Z554⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4052,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z1991 71),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3668,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,Z2170,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z942 91),Z3895,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1670 65),Z2335⟩,⟨⟨Z421,(R u112 Z3302 112),Z421,Z421⟩,⟨(R u7 Z1116 7),Z3981,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1851 100),(R u112 Z2479 112)⟩,⟨⟨Z579,Z3512,Z579,Z579⟩,⟨(R Z1294 u58 58),Z4088,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u112 (R u100 Z2048 100) 112),(R Z2645 u123 123)⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,Z1477,Z2209,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3138 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z983,Z3917,Z983,Z983⟩,(R Z1716 u36 36),Z2365⟩,⟨⟨Z459,Z3335,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4007,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),(R u57 Z2503 57)⟩,⟨⟨Z618,Z3564,Z618,Z618⟩,⟨(R u91 Z1354 91),Z4131,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u121 Z2100 121),Z2688⟩,⟨⟨(R u1 Z809 1),Z3778,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1496 32),Z2252,Z2823⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3200,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u53 Z1022 53),Z3937,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R Z1769 u36 36),Z2401⟩,⟨⟨Z507,Z3390,Z507,Z507⟩,⟨Z1202,Z4028,Z1202,Z1202⟩,(R u70 Z1950 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z656,Z3617,Z656,Z656⟩,⟨(R u32 Z1392 32),Z4162,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2135,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z860,Z3817,Z860,Z860⟩,Z1534,(R u112 Z2268 112),(R (R Z2880 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2885 u52 52) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z873,Z3829,Z873,Z873⟩,(R u32 Z1544 32),Z2283⟩,⟨⟨(R u71 Z312 71),(R Z3210 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3944,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1778 100),(R u112 Z2412 112)⟩,⟨⟨Z522,Z3427,Z522,Z522⟩,⟨Z1216,Z4034,Z1216,Z1216⟩,(R u7 Z1965 7),Z2579⟩,⟨⟨(R u70 Z670 70),Z3633,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1403 91),Z4167,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2147,(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3876,Z905,Z905⟩,(R u32 Z1604 32),Z2316⟩,⟨⟨(R u1 Z382 1),(R Z3259 u123 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z3968,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1837 100),(R u112 Z2464 112)⟩,⟨⟨Z561,Z3489,Z561,Z561⟩,⟨Z1269,Z4059,Z1269,Z1269⟩,(R u71 Z2000 71),Z2624⟩,⟨⟨(R u71 Z714 71),Z3691,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),Z2179,Z2790⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z956,Z3900,Z956,Z956⟩,(R u65 Z1681 65),Z2348⟩,⟨⟨Z434,Z3318,Z434,Z434⟩,⟨(R u7 Z1126 7),Z3988,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u53 Z1869 53),(R u112 Z2484 112)⟩,⟨⟨Z593,Z3524,Z593,Z593⟩,⟨Z1307,Z4117,Z1307,Z1307⟩,(R u57 Z2070 57),Z2677⟩,⟨⟨(R u112 Z769 112),Z3737,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1482 32),(R Z2220 u123 123),(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3158,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z3922,Z993,Z993⟩,Z1725,(R u112 Z2371 112)⟩,⟨⟨Z469,Z3372,Z469,Z469⟩,⟨Z1163,Z4012,Z1163,Z1163⟩,(R u6 Z1921 6),(R u121 Z2523 121)⟩,⟨⟨(R Z628 u69 69),Z3581,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4138,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u121 Z2109 121),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z832 65),Z3786,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,(R u100 Z2257 100),Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2891,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3835,Z880,Z880⟩,(R u91 Z1572 91),Z2294⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z3948,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,(R u112 Z2416 112)⟩,⟨⟨Z534,Z3441,Z534,Z534⟩,⟨(R u57 Z1234 57),Z4041,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1410 91),Z2161,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2939 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3880,Z928,Z928⟩,(R (R u32 Z1612 32) u64 64),Z2324⟩,⟨⟨(R u65 Z402 65),Z3291,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z3974,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1841 100),(R u112 Z2468 112)⟩,⟨⟨Z567,Z3498,Z567,Z567⟩,⟨Z1274,Z4079,Z1274,Z1274⟩,Z2005,Z2632⟩,⟨⟨(R u71 Z723 71),Z3710,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2192,Z2794⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3100 u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z974 u52 52),Z3904,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1687,(R u112 Z2357 112)⟩,⟨⟨Z443,Z3322,Z443,Z443⟩,⟨Z1132,Z3996,Z1132,Z1132⟩,Z1889,Z2488⟩,⟨⟨(R Z602 u5 5),Z3545,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1318 u122 122),Z4122,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2078 57),(R u100 Z2681 100)⟩,⟨⟨Z792,Z3746,Z792,Z792⟩,Z1486,Z2226,Z2814⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3182 u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3928,Z1000,Z1000⟩,(R u100 Z1733 100),Z2382⟩,⟨⟨Z481,Z3378,Z481,Z481⟩,⟨(R u32 Z1174 32),Z4016,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1935 70),Z2541⟩,⟨⟨(R u6 Z642 6),Z3594,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,Z2119,(R u53 Z2704 53)⟩,⟨⟨Z840,Z3792,Z840,Z840⟩,Z1525,(R u112 Z2261 112),(R Z2853 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2902,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3841,Z889,Z889⟩,(R u91 Z1578 91),(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3958,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1828 100),Z2421⟩,⟨⟨Z548,Z3456,Z548,Z548⟩,⟨(R u121 Z1249 121),Z4046,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1978 7),Z2594⟩,⟨⟨(R u7 Z688 7),Z3661,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,(R Z2167 u122 122),Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z935 91),Z3884,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1647 1),Z2328⟩,⟨⟨(R u65 Z411 65),(R u112 Z3296 112),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z3978,Z1105,Z1105⟩,(R u100 Z1848 100),(R u112 Z2473 112)⟩,⟨⟨Z576,Z3508,Z576,Z576⟩,⟨(R Z1291 u58 58),Z4084,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u112 (R u100 Z2042 100) 112),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2198,(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3104 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3908,Z979,Z979⟩,Z1701,Z2361⟩,⟨⟨Z453,Z3328,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4002,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1904 u69 69) u117 117),(R u57 Z2497 57)⟩,⟨⟨Z612,Z3557,Z612,Z612⟩,⟨(R u91 Z1349 91),Z4128,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u121 Z2093 121),(R u100 Z2685 100)⟩,⟨⟨(R u1 Z802 1),Z3763,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1492 32),(R (R Z2248 u36 36) u48 48),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3193,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3934,Z1004,Z1004⟩,Z1760,Z2396⟩,⟨⟨(R u91 Z503 91),Z3385,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1186,Z4023,Z1186,Z1186⟩,(R u70 Z1944 70),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3614,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4155,Z1389,Z1389⟩,Z2128,(R u53 Z2713 53)⟩,⟨⟨Z854,Z3806,Z854,Z854⟩,(R Z1530 u96 96),Z2265,(R Z2858 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3868,Z896,Z896⟩,(R u32 Z1592 32),Z2306⟩,⟨⟨Z368,Z3251,Z368,Z368⟩,⟨(R u6 Z1077 6),Z3962,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1833 100),Z2427⟩,⟨⟨Z556,Z3469,Z556,Z556⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4053,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u71 Z1993 71),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z701 7),Z3670,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1433,Z2171,Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3896,Z947,Z947⟩,(R u65 Z1673 65),Z2336⟩,⟨⟨Z424,(R u112 Z3304 112),Z424,Z424⟩,⟨(R u7 Z1118 7),Z3982,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R u112 Z2480 112)⟩,⟨⟨Z580,Z3515,Z580,Z580⟩,⟨(R Z1295 u58 58),Z4089,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u112 Z2051 112),(R Z2646 u123 123)⟩,⟨⟨(R u32 Z742 32),Z3722,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1478,Z2211,Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z3143 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3918,Z986,Z986⟩,(R u100 Z1720 100),(R u112 Z2366 112)⟩,⟨⟨Z460,Z3337,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4008,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1914 6),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z619,Z3566,Z619,Z619⟩,⟨(R u91 Z1356 91),Z4133,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u121 Z2102 121),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1497 32),Z2253,Z2824⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3205 u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3938,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1773 100),(R Z2404 u48 48)⟩,⟨⟨(R u91 Z510 91),Z3415,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R Z1210 u96 96),Z4029,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1951 70),Z2568⟩,⟨⟨(R u70 Z661 70),Z3619,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1393 32),Z4163,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R Z2138 u58 58),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z863,Z3823,Z863,Z863⟩,(R u32 Z1536 32),(R u100 Z2269 100),(R (R Z2881 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2887,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3830,Z875,Z875⟩,Z1549,Z2287⟩,⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3945,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1780 100),(R u112 Z2413 112)⟩,⟨⟨Z527,Z3433,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4037,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),Z2580⟩,⟨⟨(R u70 Z673 70),Z3635,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1404 91),Z2148,(R u53 Z2756 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z919 u27 27),Z3877,(R Z919 u27 27),(R Z919 u27 27)⟩,(R (R u32 Z1609 32) u64 64),Z2317⟩,⟨⟨(R u1 Z385 1),(R Z3260 u123 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),Z3971,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1838 100),(R u112 Z2465 112)⟩,⟨⟨Z563,Z3491,Z563,Z563⟩,⟨Z1270,Z4060,Z1270,Z1270⟩,(R u71 Z2002 71),Z2626⟩,⟨⟨(R u71 Z717 71),Z3696,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),Z2181,Z2791⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3095,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z963,Z3901,Z963,Z963⟩,(R u65 Z1682 65),(R Z2351 u48 48)⟩,⟨⟨Z437,Z3319,Z437,Z437⟩,⟨(R u7 Z1127 7),Z3993,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1874 u5 5),(R u112 Z2485 112)⟩,⟨⟨Z596,Z3525,Z596,Z596⟩,⟨Z1309,Z4119,Z1309,Z1309⟩,(R u57 Z2072 57),Z2678⟩,⟨⟨(R u112 Z772 112),Z3738,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1483 32),(R Z2221 u123 123),Z2811⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z3925,Z994,Z994⟩,Z1727,Z2372⟩,⟨⟨Z472,Z3373,Z472,Z472⟩,⟨(R u32 Z1168 32),Z4013,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1923 6),(R u121 Z2528 121)⟩,⟨⟨Z633,Z3589,Z633,Z633⟩,⟨(R (R u91 Z1372 91) u123 123),Z4139,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2112,Z2695⟩,⟨⟨(R u65 Z834 65),Z3787,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,(R u100 Z2258 100),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2893,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3837,Z882,Z882⟩,(R u91 Z1573 91),(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3951,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,(R u112 Z2418 112)⟩,⟨⟨Z537,Z3443,Z537,Z537⟩,⟨(R u57 Z1235 57),Z4042,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1974 7),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1411 91),(R Z2164 u122 122),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2940 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z929 91),Z3881,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u32 Z1613 32) u64 64),Z2325⟩,⟨⟨(R u65 Z403 65),Z3292,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z3975,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1842 100),(R u112 Z2469 112)⟩,⟨⟨Z570,Z3500,Z570,Z570⟩,⟨Z1275,Z4080,Z1275,Z1275⟩,Z2011,Z2633⟩,⟨⟨(R u71 Z726 71),Z3712,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1458,(R Z2193 u59 59),Z2796⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3101 u122 122) u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u52 52),Z3905,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1693,(R u112 Z2358 112)⟩,⟨⟨Z448,Z3323,Z448,Z448⟩,⟨(R u71 Z1139 71),Z3997,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1901 u69 69) u117 117),(R u57 Z2490 57)⟩,⟨⟨Z607,Z3547,Z607,Z607⟩,⟨(R Z1319 u122 122),Z4123,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2080 57),Z2682⟩,⟨⟨(R u1 Z795 1),Z3749,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2227,Z2815⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3183 u58 58) u61 61),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3931,Z1001,Z1001⟩,Z1736,Z2393⟩,⟨⟨(R Z495 u27 27),Z3380,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1176,Z4018,Z1176,Z1176⟩,(R u70 Z1938 70),Z2548⟩,⟨⟨(R u6 Z644 6),Z3595,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1386 32),Z4151,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2121,(R u53 Z2706 53)⟩,⟨⟨Z845,Z3801,Z845,Z845⟩,Z1526,(R u112 Z2262 112),(R Z2854 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2903,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3854,Z892,Z892⟩,(R u91 Z1579 91),(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3241,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z3959,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1829 100),Z2422⟩,⟨⟨Z550,Z3458,Z550,Z550⟩,⟨(R u121 Z1251 121),Z4047,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1979,Z2613⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R Z2168 u122 122),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z3885,Z937,Z937⟩,(R u1 Z1653 1),Z2329⟩,⟨⟨(R u65 Z412 65),(R u112 Z3298 112),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z3979,Z1110,Z1110⟩,(R u100 Z1849 100),(R u112 Z2475 112)⟩,⟨⟨Z577,Z3509,Z577,Z577⟩,⟨(R Z1292 u58 58),Z4086,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u100 Z2043 100),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1475,Z2200,(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3132 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3911,Z980,Z980⟩,Z1710,Z2362⟩,⟨⟨Z454,Z3331,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4003,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z613,Z3559,Z613,Z613⟩,⟨(R u91 Z1351 91),Z4129,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u121 Z2096 121),Z2686⟩,⟨⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1493 32),(R u112 Z2250 112),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3198,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u53 Z1013 53),Z3935,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1763,Z2398⟩,⟨⟨Z504,Z3386,Z504,Z504⟩,⟨Z1193,Z4025,Z1193,Z1193⟩,(R u70 Z1947 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3615,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1390,Z4156,Z1390,Z1390⟩,Z2130,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z856,Z3808,Z856,Z856⟩,(R Z1531 u96 96),(R u112 (R u100 Z2266 100) 112),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3873,Z897,Z897⟩,(R u32 Z1595 32),Z2309⟩,⟨⟨(R u1 Z373 1),Z3252,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1079,Z3965,Z1079,Z1079⟩,(R u100 Z1834 100),Z2434⟩,⟨⟨Z558,Z3470,Z558,Z558⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4054,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u71 Z1994 71),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3682,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1439,Z2172,Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3897,Z951,Z951⟩,(R u65 Z1675 65),Z2337⟩,⟨⟨Z425,(R u112 Z3307 112),Z425,Z425⟩,⟨(R u7 Z1120 7),Z3983,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u53 Z1860 53),(R u112 Z2481 112)⟩,⟨⟨Z583,Z3517,Z583,Z583⟩,⟨Z1296,Z4113,Z1296,Z1296⟩,(R u112 (R u100 Z2054 100) 112),Z2674⟩,⟨⟨(R u32 Z745 32),Z3725,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1479,Z2214,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3144 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z3919,Z990,Z990⟩,(R u100 Z1721 100),(R u112 Z2367 112)⟩,⟨⟨Z463,Z3339,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4009,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z622,Z3568,Z622,Z622⟩,⟨(R u91 Z1360 91),Z4134,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u121 Z2104 121),(R u100 Z2690 100)⟩,⟨⟨(R u65 Z824 65),Z3782,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R u112 (R u100 Z2254 100) 112),Z2837⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3206 u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3940,Z1032,Z1032⟩,(R u100 Z1774 100),(R u112 Z2409 112)⟩,⟨⟨(R u91 Z512 91),Z3417,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R Z1213 u96 96),Z4030,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1952,Z2570⟩,⟨⟨(R u70 Z664 70),Z3620,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1394 32),Z4164,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R Z2140 u58 58),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z866,Z3826,Z866,Z866⟩,(R u32 Z1537 32),Z2276,(R Z2882 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476414 ok2476414)
