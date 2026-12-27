import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2449711 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 123156577386536) (lf 11745435815) (lf 11745435815)) (lf 97926681079912863791333380) (lf 52232909938767)) (node (node (lf 1695889) (lf 3522875) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 138553766936676) (lf 3288719403) (lf 3288719403)) (lf 1053962173398221003) (lf 15772459235)) (node (node (lf 14563942551) (lf 3195245) (lf 14563942551) (lf 14563942551)) (lf 846777897163456660) (lf 6107586579) (lf 13429788191944442740780)) (node (node (lf 10805829783) (lf 17046683653) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 15101272279) (lf 8120901689))) (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 792726454291169416) (lf 139650057355316) (lf 792726454291169416) (lf 792726454291169416)) (lf 5839052867) (lf 122610245099727)) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 15906480325) (lf 129757741859012)) (node (node (lf 50031738740763) (lf 3539321) (lf 50031738740763) (lf 50031738740763)) (lf 1405189058262892584) (lf 12544182333624451366932) (lf 139104127590573)) (node (node (lf 15100813471) (lf 14362001415) (lf 15100813471) (lf 15100813471)) (lf 8523341855) (lf 52232909905995) (lf 141304224653501))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 114912455614661) (lf 1585320401457315920)) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 14966989007) (lf 8121000009)) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 12617996333166656897046) (lf 140203773485231)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 4094107681) (lf 990912328639266970) (lf 141304358953183))) (node (node (node (lf 1417349) (lf 3260721) (lf 1417349) (lf 1417349)) (node (lf 7315267629) (lf 136353804124246) (lf 7315267629) (lf 7315267629)) (lf 58829979639883) (lf 9445746397716005191888)) (node (node (lf 7822230220957683957892) (lf 3408225) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638579221) (lf 14027448521) (lf 131407411962027)) (node (node (lf 12684894365) (lf 14227767301) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 66526426882133) (lf 679987)) (node (node (lf 99517413499043) (lf 15301640209) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 139103053717709) (lf 17249067233)))) (node (node (node (node (lf 548871) (lf 3195149) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 138549740404776) (lf 3288670247) (lf 3288670247)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 1433759) (lf 3408193) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 139653681234026) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 15772442787)) (node (node (lf 14564139169) (lf 3359091) (lf 14564139169) (lf 14564139169)) (lf 12013854871) (lf 14295916691) (lf 15906726061)) (node (node (lf 12819095707) (lf 1105937) (lf 12819095707) (lf 12819095707)) (lf 139100905971885) (lf 123709622493385) (lf 140754200477912))) (node (node (node (lf 172037) (lf 3293461) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 140202699612319)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 5436465227) (lf 129757741613220)) (node (node (lf 10404369013426501148690) (lf 3391869) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1515689) (lf 121510330785941) (lf 7449960527)) (node (node (lf 2617548835) (lf 15033171975) (lf 2617548835) (lf 2617548835)) (lf 12819325103) (lf 1558297154224275482) (lf 140754468831420))) (node (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361715875) (lf 117661971955796) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614601) (lf 1585320401054597152)) (node (node (lf 10182836931262867980292) (lf 3490135) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1482931) (lf 16040714443) (lf 1925227)) (node (node (lf 2214830107) (lf 1106053) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 122610110881991) (lf 17248919761)) (node (node (lf 15235113123) (lf 12482723857) (lf 15235113123) (lf 15235113123)) (lf 1441185969645944864) (lf 139103322218715) (lf 140204310388927))) (node (node (node (lf 1679533) (lf 3277107) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 125358956118106) (lf 11879686315) (lf 11879686315)) (lf 12175328519692063703115) (lf 9445746397715736690848)) (node (node (lf 10671546515) (lf 3391845) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608782356) (lf 15101206733) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 14630469637) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 53332287332425) (lf 2023603)) (node (node (lf 125905692598437) (lf 16643981329) (lf 125905692598437) (lf 125905692598437)) (lf 14161600707) (lf 9298154428528259072156) (lf 17249018081)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326221) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751766537) (lf 116560312827956) (lf 2751766537) (lf 2751766537)) (lf 125907840344261) (lf 123710025195727)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (lf 91277957943850287122169894) (lf 14027432139) (lf 7315693637)) (node (node (lf 972878684649324680) (lf 3539315) (lf 972878684649324680) (lf 972878684649324680)) (lf 1107986675349635222) (lf 14698569923) (lf 139104127639757)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 1135011022429913244) (lf 14564368585) (lf 140754200232120))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 58827026554915) (lf 136351925076026) (lf 58827026554915) (lf 58827026554915)) (lf 963880284776317062) (lf 8265145767599913156766)) (node (node (lf 10134659219) (lf 3260753) (lf 10134659219) (lf 10134659219)) (lf 11215841098488869093392) (lf 5302214727) (lf 7449894983)) (node (node (lf 102814874558611) (lf 3506557) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 990910679573217476) (lf 8523735119)) (node (node (lf 3422871587) (lf 15704342535) (lf 3422871587) (lf 3422871587)) (lf 140200551866527) (lf 122610379350227) (lf 2089087))) (node (node (node (lf 368669) (lf 3244331) (lf 368669) (lf 368669)) (node (lf 1053937981860438178) (lf 128657088397396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 936859236700815496) (lf 141302345490641)) (node (node (lf 14295408787) (lf 3391835) (lf 14295408787) (lf 14295408787)) (lf 1532083) (lf 8781650092566125297862) (lf 59930565173291)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 8191327264458147414166) (lf 140753462198480)) (node (node (lf 55528894275619) (lf 14227767313) (lf 55528894275619) (lf 55528894275619)) (lf 4765294659) (lf 121510733455517) (lf 1153061708849987774))) (node (node (node (lf 647185) (lf 3506485) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 7181475939)) (node (node (lf 14429708439) (lf 3424615) (lf 14429708439) (lf 14429708439)) (lf 103915996995749) (lf 5839167571) (lf 68726792478821)) (node (node (lf 4228128799) (lf 15301640197) (lf 4228128799) (lf 4228128799)) (lf 4094074925) (lf 12691792317210438565960) (lf 135255098540210)) (node (node (lf 8412490009117514285188) (lf 17046683665) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1613893) (lf 53332690034767) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 125356405981236) (lf 101716705222823) (lf 101716705222823)) (lf 8412634141899923931268) (lf 140202833862871)) (node (node (lf 1187977) (lf 3227973) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 14027432133) (lf 130307497681093)) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (lf 3825639465) (lf 48933972369429) (lf 15906676909)) (node (node (lf 6509830173) (lf 13422362631) (lf 6509830173) (lf 6509830173)) (lf 4228341807) (lf 16711950553) (lf 25502392380))) (node (node (node (lf 188423) (lf 3244315) (lf 188423) (lf 188423)) (node (lf 10994736874783114616866) (lf 117661166649416) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 48933166964805) (lf 9371950412022486253726)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 7449731143) (lf 827433)) (node (node (lf 120407194820755) (lf 3408255) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487979) (lf 990910679573102740) (lf 16040943791)) (node (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 4228358201) (lf 121510733373595) (lf 210015244501054))) (node (node (node (lf 1286289) (lf 3522861) (lf 1286289) (lf 1286289)) (node (lf 3288703019) (lf 119861129461846) (lf 3288703019) (lf 3288703019)) (lf 1663051) (lf 141302345474265)) (node (node (lf 12147990677) (lf 3277151) (lf 12147990677) (lf 12147990677)) (lf 12550824083) (lf 12396576851988690042896) (lf 13355938164705535475754)) (node (node (lf 10537361557) (lf 12482723845) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 9076798001593970114710) (lf 140753461969072)) (node (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 6644359235) (lf 139103322218709) (lf 17249067261))) (node (node (node (lf 647215) (lf 3359035) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 129207314800843) (lf 811075)) (node (node (lf 14429642899) (lf 3391851) (lf 14429642899) (lf 14429642899)) (lf 846777897163571364) (lf 6107619411) (lf 68726792478765)) (node (node (lf 6375596059) (lf 16643981317) (lf 6375596059) (lf 6375596059)) (lf 8389107741) (lf 136903762043093) (lf 17114783959)) (node (node (lf 3154452519) (lf 109962437656616) (lf 3154452519) (lf 3154452519)) (lf 46734412161093) (lf 69825498701911) (lf 3326211))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 125355600674856) (lf 11745419427) (lf 11745419427)) (lf 112713432342723) (lf 69825364451415)) (node (node (lf 1302663) (lf 3277119) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 1679437) (lf 15369789635)) (node (node (lf 12416376969) (lf 3342701) (lf 12416376969) (lf 12416376969)) (lf 12819308711) (lf 14430150867) (lf 15906726117)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 136903762043081) (lf 206716306915384))) (node (node (node (lf 1597603) (lf 3195157) (lf 1597603) (lf 1597603)) (node (lf 828755251310133384) (lf 109963645616186) (lf 828755251310133384) (lf 828755251310133384)) (lf 5839118407) (lf 140202699612375)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 15906611405) (lf 129757741858980)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (lf 12416622761) (lf 1531270608053633044) (lf 9298226494919463764140)) (node (node (lf 15100813469) (lf 14362402902) (lf 15100813469) (lf 15100813469)) (lf 69823216705583) (lf 52232909905947) (lf 141304224522429))) (node (node (node (lf 1368199) (lf 3359011) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 136352864600136) (lf 129204227498147) (lf 129204227498147)) (lf 119310502125765) (lf 1585320401457315872)) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 16040730831) (lf 8120999977)) (node (node (lf 981886983952629915) (lf 57349) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455804051482) (lf 12617969311018801217558) (lf 1144045712696787118)) (node (node (lf 12013854883) (lf 11275477032) (lf 12013854883) (lf 12013854883)) (lf 4094042145) (lf 999919527894007962) (lf 141304358887647))) (node (node (node (lf 1679493) (lf 3309873) (lf 1679493) (lf 1679493)) (node (lf 4094009381) (lf 138552827412566) (lf 4094009381) (lf 4094009381)) (lf 58829979607107) (lf 8302034753247350751392)) (node (node (lf 1237015) (lf 3440993) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 15101206735) (lf 131407411765419)) (node (node (lf 14832378013) (lf 14228168788) (lf 14832378013) (lf 14832378013)) (lf 4094124061) (lf 53332287348809) (lf 203416228479026)) (node (node (lf 125905692565667) (lf 15302008932) (lf 125905692565667) (lf 125905692565667)) (lf 14161584323) (lf 139103053717661) (lf 17249050873)))) (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 139649252048936) (lf 3825541159) (lf 3825541159)) (lf 125907840311491) (lf 69825364418591)) (node (node (lf 1695903) (lf 3440961) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 138555109113976) (lf 7449468971) (lf 7449468971)) (lf 5436448837) (lf 1053967672365564066)) (node (node (lf 828750302433935496) (lf 3391859) (lf 828750302433935496) (lf 828750302433935496)) (lf 855785096216887446) (lf 14698602707) (lf 139104127639781)) (node (node (lf 14966579355) (lf 1187975) (lf 14966579355) (lf 14966579355)) (lf 139100905971869) (lf 136904298930389) (lf 140754200477880))) (node (node (node (lf 303109) (lf 3326229) (lf 303109) (lf 303109)) (node (lf 32438747504683) (lf 123157785346106) (lf 32438747504683) (lf 32438747504683)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 3422740499) (lf 3178833) (lf 3422740499) (lf 3422740499)) (lf 26941189365801) (lf 5436465223) (lf 909411)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (lf 16711622825) (lf 117112149942421) (lf 7449960495)) (node (node (lf 2885984291) (lf 15033491552) (lf 2885984291) (lf 2885984291)) (lf 12819325087) (lf 1558297154224209946) (lf 140754468700348))) (node (node (node (lf 237585) (lf 3309863) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 119860995244116) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013061) (lf 123710025212121)) (node (node (lf 10182981046450943836164) (lf 3178841) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12550840499) (lf 14966972615) (lf 61030211084363)) (node (node (lf 1946378261) (lf 1187845) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 122609976631447) (lf 17248919729)) (node (node (lf 8338730055520019054755) (lf 12483436602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441185969377509408) (lf 123709890977949) (lf 140203773386943))) (node (node (node (lf 918828892453732484) (lf 3375413) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 1237139) (lf 3424613) (lf 1237139) (lf 1237139)) (lf 11363446580124630417428) (lf 15101206729) (lf 1062978719843958954)) (node (node (lf 1302559) (lf 14630821978) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 66526963769429) (lf 1859795)) (node (node (lf 125906229469349) (lf 16644186232) (lf 125906229469349) (lf 125906229469349)) (lf 15235342531) (lf 9298167940976408625308) (lf 1157564759124410592)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 117659824472116) (lf 97318121824421) (lf 97318121824421)) (lf 125908377215173) (lf 140202833862875)) (node (node (lf 270353) (lf 3391811) (lf 270353) (lf 270353)) (lf 11879702699) (lf 13758980293) (lf 7315693605)) (node (node (lf 972878685320429704) (lf 3252619) (lf 972878685320429704) (lf 972878685320429704)) (lf 1107989974287171734) (lf 14698569875) (lf 139104127639725)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429847708) (lf 16711885013) (lf 2072701))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 138550948364346) (lf 58827831894059) (lf 58827831894059)) (lf 963883583311200390) (lf 9371954918371161194654)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (lf 11879702701) (lf 6375989323) (lf 1612349146315407398)) (node (node (lf 120407060603027) (lf 3539325) (lf 120407060603027) (lf 120407060603027)) (lf 16711622837) (lf 990910679573217428) (lf 8523735087)) (node (node (lf 3422904355) (lf 15704580202) (lf 3422904355) (lf 3422904355)) (lf 17114325167) (lf 122610379350219) (lf 69826438225983))) (node (node (node (lf 630813) (lf 3260715) (lf 630813) (lf 630813)) (node (lf 1053944579064430763) (lf 136353669906516) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 972888033719779464) (lf 123710025113761)) (node (node (lf 99516339626131) (lf 3440987) (lf 99516339626131) (lf 99516339626131)) (lf 1466531) (lf 1712209) (lf 59930564976683)) (node (node (lf 4093878293) (lf 11275378728) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 9076798002144061571222) (lf 140753462198448)) (node (node (lf 29140078370853) (lf 14228267092) (lf 29140078370853) (lf 29140078370853)) (lf 5033730115) (lf 139103053766861) (lf 1153061708313116862))) (node (node (node (lf 647175) (lf 3522869) (lf 647175) (lf 647175)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 129207314784459) (lf 6778806339)) (node (node (lf 1761431) (lf 3457383) (lf 1761431) (lf 1761431)) (lf 103916265447589) (lf 6107603027) (lf 59930565189709)) (node (node (lf 6375612447) (lf 15301910628) (lf 6375612447) (lf 6375612447)) (lf 4094074909) (lf 12691900403601495457864) (lf 17114800375)) (node (node (lf 8412526040113556504708) (lf 17046839422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734143692867) (lf 69825498701915) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 128654940913716) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172895966150788) (lf 123710025162911)) (node (node (lf 1319057) (lf 3342661) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 14832771277) (lf 130307497681061)) (node (node (lf 50029859676187) (lf 3449251) (lf 50029859676187) (lf 50029859676187)) (lf 8120639541) (lf 46734814781461) (lf 16980484301)) (node (node (lf 10625756950164884652048) (lf 13422878792) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4228341791) (lf 16711885001) (lf 208915598770236))) (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (node (lf 10994736881380318609451) (lf 119860189937736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 48933703852103) (lf 1843297)) (node (node (lf 12013723795) (lf 3473749) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 7449862223) (lf 991305)) (node (node (lf 120409073901723) (lf 3441023) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 1761367) (lf 17114718415)) (node (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (lf 4228358177) (lf 999920078253867210) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3440943) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 123159664394326) (lf 3020251173) (lf 3020251173)) (lf 50032947060803) (lf 141302345474209)) (node (node (lf 14295474325) (lf 3318163) (lf 14295474325) (lf 14295474325)) (lf 1482805) (lf 114912858317001) (lf 13355938164155175485482)) (node (node (lf 12684861595) (lf 12483338298) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 1777753) (lf 140753327751344)) (node (node (lf 88255274378863047984037892) (lf 14630920282) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644392003) (lf 123709890928797) (lf 141304359002337))) (node (node (node (lf 9961593105864873607174) (lf 3391803) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 139653010145376) (lf 15906349229) (lf 15906349229)) (lf 129207314768067) (lf 811043)) (node (node (lf 14429708439) (lf 3441003) (lf 14429708439) (lf 14429708439)) (lf 846777897163571348) (lf 5839151171) (lf 68726792429645)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 14564384981) (lf 2089207)) (node (node (lf 10846892702916925472774) (lf 116559507521576) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55531042054213) (lf 53332690001951) (lf 3350935))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 783718705347707014) (lf 128654135607336) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111478853827) (lf 69825364451407)) (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (lf 5436448843) (lf 15369789603)) (node (node (lf 14564139159) (lf 3285391) (lf 14564139159) (lf 14564139159)) (lf 12819308695) (lf 14698586323) (lf 16980484331)) (node (node (lf 14966595743) (lf 139271) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 14564384969) (lf 136905775325369))) (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099802173576) (lf 116560715481146) (lf 828759099802173576) (lf 828759099802173576)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 1812111379) (lf 3244363) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 8707854109071898132676) (lf 125909249589412)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515701) (lf 1531272257522401300) (lf 1957999)) (node (node (lf 1008894837821505680) (lf 14630469639) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 69823216705567) (lf 50033349713947) (lf 139104127525053))) (node (node (node (lf 1630343) (lf 3178789) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 138551887888456) (lf 129205167038635) (lf 129205167038635)) (lf 110514274869385) (lf 1585320401457250336)) (node (node (lf 46732801122323) (lf 3424599) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 13893198023) (lf 8120770601)) (node (node (lf 981886983818403986) (lf 1105925) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584834534455803985946) (lf 12617996333166656798742) (lf 17248936173)) (node (node (lf 15235080355) (lf 12080021521) (lf 15235080355) (lf 15235080355)) (lf 1441185969646010416) (lf 123709890978005) (lf 141304358756543))) (node (node (node (lf 1417373) (lf 3162419) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 139652339056726) (lf 7315365933) (lf 7315365933)) (lf 12175256455500821782594) (lf 9445746397716005191840)) (node (node (lf 1252017190627065862) (lf 3490145) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 33538661834773) (lf 123709085556937) (lf 1071986469458690250)) (node (node (lf 12684861589) (lf 14362001413) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 66526963769431) (lf 2023651)) (node (node (lf 125906229436579) (lf 15704342545) (lf 125906229436579) (lf 125906229436579)) (lf 15235326147) (lf 8265136760400524181660) (lf 141304224751841)))) (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 102266661453876) (lf 3288670245) (lf 3288670245)) (lf 125908377182403) (lf 105784551419033653416149022)) (node (node (lf 1695919) (lf 3506497) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (lf 7315529805) (lf 1876069)) (node (node (lf 972865490509791368) (lf 3424627) (lf 972865490509791368) (lf 972865490509791368)) (lf 1107989974287270054) (lf 14430134467) (lf 130307900350669)) (node (node (lf 12819095703) (lf 11274616839) (lf 12819095703) (lf 12819095703)) (lf 851282596235411612) (lf 15101272277) (lf 1153058410315055288))) (node (node (node (lf 565253) (lf 3162391) (lf 565253) (lf 565253)) (node (lf 58827026571307) (lf 125356808634426) (lf 58827026571307) (lf 58827026571307)) (lf 118211393151171) (lf 140202699579551)) (node (node (lf 3422773267) (lf 3211601) (lf 3422773267) (lf 3422773267)) (lf 3288719401) (lf 6376005711) (lf 811079)) (node (node (lf 102815008792731) (lf 3441021) (lf 102815008792731) (lf 102815008792731)) (lf 2039993) (lf 121510599237829) (lf 69826438324303)) (node (node (lf 6644080675) (lf 15301640199) (lf 6644080675) (lf 6644080675)) (lf 17114325179) (lf 1558295504352788506) (lf 139104060407996))) (node (node (node (lf 368657) (lf 3162411) (lf 368657) (lf 368657)) (node (lf 129205167022243) (lf 123159530176596) (lf 129205167022243) (lf 129205167022243)) (lf 972891882211819716) (lf 123710025212113)) (node (node (lf 10537312403) (lf 3227993) (lf 10537312403) (lf 10537312403)) (lf 12148170915) (lf 16040714439) (lf 61030211084331)) (node (node (lf 4093878299) (lf 1089553) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 122609976533143) (lf 15906513073)) (node (node (lf 1351717) (lf 13422362641) (lf 1351717) (lf 1351717)) (lf 1441184869865881632) (lf 121510733455565) (lf 1153061708850118878))) (node (node (node (lf 253969) (lf 3391797) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 129206509478091) (lf 1859683)) (node (node (lf 14429642899) (lf 3359079) (lf 14429642899) (lf 14429642899)) (lf 11363464594523139899412) (lf 8265082710607389065360) (lf 1071985919098699946)) (node (node (lf 2214846491) (lf 15033171973) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 66526426865737) (lf 1859763)) (node (node (lf 125906229502117) (lf 16912449553) (lf 125906229502117) (lf 125906229502117)) (lf 14161633475) (lf 1826911) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 119858847760436) (lf 101716168335525) (lf 101716168335525)) (lf 125908377247941) (lf 123710025195679)) (node (node (lf 401425) (lf 3178821) (lf 401425) (lf 401425)) (lf 11879702695) (lf 14832738507) (lf 59930162274341)) (node (node (lf 972878685320413320) (lf 3375481) (lf 972878685320413320) (lf 972878685320413320)) (lf 1107989973884518550) (lf 8043744303020015894674) (lf 16980484325)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 1135011022027194524) (lf 136904298930377) (lf 25502392428))) (node (node (node (lf 1613957) (lf 3162395) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 139650460008506) (lf 58827831861283) (lf 58827831861283)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 12013707411) (lf 3375445) (lf 12013707411) (lf 12013707411)) (lf 11879702697) (lf 7449731147) (lf 991333)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 16711622825) (lf 972894631594852500) (lf 17114718443)) (node (node (lf 6644129827) (lf 16643981319) (lf 6644129827) (lf 6644129827)) (lf 17114325151) (lf 122610379350171) (lf 210015244632158))) (node (node (node (lf 630829) (lf 3309867) (lf 630829) (lf 630829)) (node (lf 1053944579064422562) (lf 138552693194836) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 972891882211819656) (lf 141302345490593)) (node (node (lf 117108525670547) (lf 3490139) (lf 117108525670547) (lf 117108525670547)) (lf 1466515) (lf 53331750412361) (lf 61030076801067)) (node (node (lf 10478020867438799962132) (lf 12080021509) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 855787295844221082) (lf 9076770979996205891734) (lf 130857723101360)) (node (node (lf 55528357437477) (lf 14362001425) (lf 55528357437477) (lf 55528357437477)) (lf 6644342851) (lf 139103053766813) (lf 1148553160883421374))) (node (node (node (lf 385055) (lf 3211577) (lf 385055) (lf 385055)) (node (lf 15906250925) (lf 128657893703776) (lf 15906250925) (lf 15906250925)) (lf 120410416439491) (lf 6778806307)) (node (node (lf 10671546515) (lf 3228009) (lf 10671546515) (lf 10671546515)) (lf 103916265447573) (lf 5704933443) (lf 59930565189677)) (node (node (lf 2080595991) (lf 15704342533) (lf 2080595991) (lf 2080595991)) (lf 8389107765) (lf 123709622509781) (lf 16712130775)) (node (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (lf 46734412128323) (lf 53332690034719) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 136351522422836) (lf 97318121808009) (lf 97318121808009)) (lf 1630279) (lf 140202833862863)) (node (node (lf 1450129) (lf 3227975) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 15906513101) (lf 125909316706469)) (node (node (lf 50029725442067) (lf 3473785) (lf 50029725442067) (lf 50029725442067)) (lf 66524279119913) (lf 1531272257522516036) (lf 16980484269)) (node (node (lf 10805829789) (lf 14227767303) (lf 10805829789) (lf 10805829789)) (lf 8523341883) (lf 9150593986187843240136) (lf 208915598770236))) (node (node (node (lf 581639) (lf 3440925) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (lf 5436416069) (lf 53332690018337)) (node (node (lf 14161207443) (lf 3490133) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 14027448523) (lf 991273)) (node (node (lf 120409073868947) (lf 3473791) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 48934106488855) (lf 17114718383)) (node (node (lf 12013838499) (lf 17046683655) (lf 12013838499) (lf 12013838499)) (lf 4228325409) (lf 999920078253867162) (lf 1720444884026638398))) (node (node (node (lf 1679505) (lf 3178801) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 125358687682646) (lf 7315234859) (lf 7315234859)) (lf 58829979623499) (lf 141302345441441)) (node (node (lf 14295670933) (lf 3342687) (lf 14295670933) (lf 14295670933)) (lf 33538930286643) (lf 14027448525) (lf 130307900334283)) (node (node (lf 14832345243) (lf 13422362629) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 53332287348821) (lf 811091)) (node (node (lf 99517145063587) (lf 15033171985) (lf 99517145063587) (lf 99517145063587)) (lf 97322144410151951708749891) (lf 139103322218701) (lf 17249067257))) (node (node (node (lf 1302673) (lf 3440955) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 128658162139236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981897982156300482) (lf 7181459523)) (node (node (lf 14563860629) (lf 3457387) (lf 14563860629) (lf 14563860629)) (lf 828761849185206420) (lf 5839151123) (lf 68726792429613)) (node (node (lf 6375858207) (lf 16912449541) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 123709622509769) (lf 2023639)) (node (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 55531042086981) (lf 69825498701903) (lf 3416479))))) (node (node (node (node (node (lf 286727) (lf 3178765) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 69825364451359)) (node (node (lf 1695879) (lf 3375425) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 138554169589866) (lf 3154468903) (lf 3154468903)) (lf 5167996997) (lf 15772442819)) (node (node (lf 14564139157) (lf 3482023) (lf 14564139157) (lf 14564139157)) (lf 12819259543) (lf 14295916739) (lf 15906726093)) (node (node (lf 10671579287) (lf 1187847) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 16711885015) (lf 141303956054201))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 828759099802157192) (lf 117660227125306) (lf 828759099802157192) (lf 828759099802157192)) (lf 113812943986883) (lf 140202699612367)) (node (node (lf 3422724115) (lf 3260747) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 1695823) (lf 1062975421309026468)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622837) (lf 121510330785989) (lf 8523735147)) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (lf 11732696719070832476190) (lf 1558297154224275530) (lf 140754468831452))) (node (node (node (lf 13490266249) (lf 3227941) (lf 13490266249) (lf 13490266249)) (node (lf 102816082649251) (lf 139651399532616) (lf 102816082649251) (lf 102816082649251)) (lf 119311039013063) (lf 12986944728738332016672)) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (lf 11289668610479358230546) (lf 14966972619) (lf 1621361843262521384)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 17248936145)) (node (node (lf 12013887651) (lf 12080783412) (lf 12013887651) (lf 12013887651)) (lf 1441185969646010400) (lf 123709890977997) (lf 140204310388959))) (node (node (node (lf 1679517) (lf 3227955) (lf 1679517) (lf 1679517)) (node (lf 90673421238059478307651620) (lf 123159932829786) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175328513094859710530) (lf 9445746397716005126304)) (node (node (lf 10256777031044682629126) (lf 3514795) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11363464596172608782372) (lf 14027432137) (lf 1071986469458690218)) (node (node (lf 14832345237) (lf 14362386518) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 66526426882121) (lf 2023635)) (node (node (lf 99517413531813) (lf 15704662122) (lf 99517413531813) (lf 99517413531813)) (lf 13624729795) (lf 9298167940976811278492) (lf 17249050849)))) (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (node (lf 3825541157) (lf 109963242962996) (lf 3825541157) (lf 3825541157)) (lf 117111747322053) (lf 123710025195735)) (node (node (lf 927837191354318982) (lf 3522881) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449600047) (lf 139654889193596) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 59930162520133)) (node (node (lf 972878685320429716) (lf 3506547) (lf 972878685320429716) (lf 972878685320429716)) (lf 1107989974287270038) (lf 14430134419) (lf 130307900350637)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 1135011022429913260) (lf 136903762026697) (lf 136905708208312))) (node (node (node (lf 1122437) (lf 3211543) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 128655343566906) (lf 58827831877675) (lf 58827831877675)) (lf 927851487757353094) (lf 9371954918371161194702)) (node (node (lf 82814444134824463330082835) (lf 3244369) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288703017) (lf 7449747535) (lf 909383)) (node (node (lf 120407194837147) (lf 3473789) (lf 120407194837147) (lf 120407194837147)) (lf 12416622761) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 12765570287405265141786) (lf 1153060608667254972))) (node (node (node (lf 630801) (lf 3195179) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 125358553464916) (lf 837765199746654370) (lf 837765199746654370)) (lf 7969930299079227113608) (lf 141302345490653)) (node (node (lf 12147925139) (lf 3359067) (lf 12147925139) (lf 12147925139)) (lf 12148170899) (lf 16040845519) (lf 59930565173323)) (node (node (lf 2214830101) (lf 1187973) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 9076798002144061571270) (lf 17248690353)) (node (node (lf 29139809902627) (lf 13422960712) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 139103053766869) (lf 1153061708850118846))) (node (node (node (lf 385041) (lf 3424565) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 120410282221763) (lf 827491)) (node (node (lf 1302679) (lf 3408231) (lf 1302679) (lf 1302679)) (lf 11363464596172608667668) (lf 1728595) (lf 1941613)) (node (node (lf 2214846487) (lf 15033475168) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 66526963769417) (lf 1728691)) (node (node (lf 6641602578041397330052) (lf 16912621692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8338874188302428700867) (lf 53332690034775) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 123157382692916) (lf 92919941079177) (lf 92919941079177)) (lf 7822338331541218279556) (lf 123710025162959)) (node (node (lf 663569) (lf 3195205) (lf 663569) (lf 663569)) (lf 12819243183) (lf 15906480331) (lf 13134568224772871192612)) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 1744981) (lf 15906676941)) (node (node (lf 6509830175) (lf 12483354682) (lf 6509830175) (lf 6509830175)) (lf 1564735) (lf 15101272265) (lf 208915598770236))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833058) (lf 116561655005256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120453701) (lf 9371954918370892693662)) (node (node (lf 14161191059) (lf 3391829) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 6375989319) (lf 827465)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 990909030104334484) (lf 16040943823)) (node (node (lf 87650737709102135901454371) (lf 16644104312) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019321196232862) (lf 121510733439131) (lf 210015244632126))) (node (node (node (lf 9887797121271134814212) (lf 3457325) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (lf 972891882211803272) (lf 123709890961617)) (node (node (lf 117110136283283) (lf 3539291) (lf 117110136283283) (lf 117110136283283)) (lf 12550824099) (lf 53331750395977) (lf 13355938164705535475786)) (node (node (lf 10805813403) (lf 12080685108) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 9076798002144061472918) (lf 1153052362329948336)) (node (node (lf 55528894308389) (lf 14362484822) (lf 55528894308389) (lf 55528894308389)) (lf 5033746499) (lf 123709890928845) (lf 141304359002361))) (node (node (node (lf 647199) (lf 3326265) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 136354475212896) (lf 12684992677) (lf 12684992677)) (lf 129206509461699) (lf 876643)) (node (node (lf 118208171532435) (lf 3359083) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 5704933395) (lf 68726792478797)) (node (node (lf 4228112411) (lf 15704563818) (lf 4228112411) (lf 4228112411)) (lf 8389107757) (lf 119311441764553) (lf 2040055)) (node (node (lf 2751782947) (lf 102265856147496) (lf 2751782947) (lf 2751782947)) (lf 55531042021443) (lf 53332690001999) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3490067) (lf 1335443) (lf 1335443)) (node (lf 828759099802173604) (lf 138550545711156) (lf 828759099802173604) (lf 828759099802173604)) (lf 5839069255) (lf 140202833862815)) (node (node (lf 1712273) (lf 3424585) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 14832738501) (lf 130307497435301)) (node (node (lf 50031738724379) (lf 3506553) (lf 50031738724379) (lf 50031738724379)) (lf 8120639529) (lf 1531272257522515988) (lf 139104127590605)) (node (node (lf 123705863954589) (lf 14228185172) (lf 123705863954589) (lf 123705863954589)) (lf 8523341871) (lf 1794139) (lf 141304224653533))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 125357748158536) (lf 129204361732267) (lf 129204361732267)) (lf 99135164195684672269221896) (lf 53332689952801)) (node (node (lf 14161240211) (lf 3539285) (lf 14161240211) (lf 14161240211)) (lf 3557187619) (lf 14027448519) (lf 598057)) (node (node (lf 837756402579759250) (lf 3506559) (lf 837756402579759250) (lf 837756402579759250)) (lf 32439015923739) (lf 12617996333166656897094) (lf 140203773485263)) (node (node (lf 15235063971) (lf 17046757502) (lf 15235063971) (lf 15235063971)) (lf 4228259873) (lf 999920078253801626) (lf 1720444884026638398))) (node (node (node (lf 1286277) (lf 3211569) (lf 1286277) (lf 1286277)) (node (lf 3288703013) (lf 128657222615126) (lf 3288703013) (lf 3288703013)) (lf 58829174300739) (lf 141302345375905)) (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (lf 31339638579237) (lf 123709085573321) (lf 130307900334251)) (node (node (lf 10805813397) (lf 13422862408) (lf 10805813397) (lf 10805813397)) (lf 4094124085) (lf 48934106603593) (lf 811059)) (node (node (lf 125905424130211) (lf 15033573472) (lf 125905424130211) (lf 125905424130211)) (lf 13356277955) (lf 139103322218653) (lf 141304358969569))) (node (node (node (lf 1433745) (lf 3506491) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (lf 1053955576194228418) (lf 7181459491)) (node (node (lf 12416458903) (lf 3178861) (lf 12416458903) (lf 12416458903)) (lf 846776247694688404) (lf 6107586627) (lf 13429720636300764741676)) (node (node (lf 10805829787) (lf 16912523388) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 136904298930391) (lf 2039929)) (node (node (lf 11342766243) (lf 119858042454056) (lf 11342766243) (lf 11342766243)) (lf 97926090784102505085681668) (lf 69825498701855) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2449711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x245a3ffcb011002038c164830f072e2a7c5f289650f06245c48c87fd0ffe22dc4458b5312c2037408782fb032a2dca5f2c0e305920c4418782a110022f944b08b351296251401680290a422c3427789690aaa154c31284cb011d2f9607180dd17ca044410b82fc9677011c59d4a9f96022004071894b004e2a7c4b285650ace15844b6895d12c20374087865b034614cc29c876f081e0bf417d8bf184ee01aa54fcb01153e2fbe5c8895097cb038c4a58945004e037428181110a6a15542228048953f2004071894b128a009c5f289610ad615b44b6895d008e044c32a81a10aa6155c54f842b03ba023c113829504452f9640080e301ba140c08885330aa6011c327895d0ade25b25c8c6bd10012c06400832f167520064bc8b0110022e425dfcb250a492e4618b8bbf0eea1dcc3c889651302156c2c9859b0b322e444b0895d12da22d4278841f0bf22b2e40288c10a7d2006580897915961ddc4004bd197da1e52400c31717a225943c7855b0b2625845f2837510012fb658f8926959725e43bb895516020c5c4bc878f0ab6161c5658964960325e45808beb8eee2fa6196878a9723156c2c98b9097cf1cd45754b9f8eea161c3c44b0192f22c044aa8b9f17cb1f8c4be4be3900a24d45c64baf805a00ac0148bae973f0dd45cf4be18eea2f4258cc02b00520bac58b82bb12b22c641874b9f805600a45cf4bdf86ea1e625eec5f9171a2f66588853e97af246c4624bd5959e14fa5c9c93711812c061998b010eee1e2a580cbd917aa2b2e56587dd13012b2e19980e317ae2b2c3c78b0112c22d4c45a8805126a2e4a565c5930b3225844b68b5315962e325eccbd90ab62f6e199879097b32f542ad83330f1e2c044b0855d0fd225b2580c7691296009c06e8b0105f609dc17e4bd7872e2d425eac96517a71dd41998bd18b0e1e3a5e7c76516ad2f0e1c5838917852f362758b1497971a043b84bc9827a03025e3c1eb178b1a0438186a2895f1f9c4b644ad895a12ba5e1c71b00d52f0635d895c91bb00b40148524903b23743fdc07b0ff620725dfc3170f152ef61cb8b8c97770dac1a14bb989f217bc2d44bb78eda1b9a5dac77716892dfe2858b7e976722dc49588e097631dd43c74baf90da22dc17587610a412eb61ef842e97570e0c3d64ba9827a0d6a5d3c71700d52e9639887b497470cac3c74ba18ab61e3a5cfc2ef173b2e5c3cc4b9b8e2a2e6620986a096fb1c6c5be4b97954a21ba400c80116a52e5655288b897271ee43f485f912d92e465a98960971f0b441d68354971b17e43dc4b8b8eee1e225c4c7b5170f2c7c46f4b858542023a45ec7ff11c5200645e8799100224c2565cacb12692e0e193878c895f12bc3da4b81925621b25bfc60f0aa52d063ba8b4091d324ac4744b7d8e3a01aa5bdc4130d492de639386b296ef1ad44b84b758ffe246241ac92310692dce1ae83c696e3246448d888a96df1dd43c44b6d8ab61e225b5c7b909761eda5b4c07b024e205441bc925106d2d865b0886a96cf17e43c18b6596421ee25b1c53f09721ed25b0c805126a1ee25afc38306a92d76168830e96a700b40148b5296b71ddc5acc3270f152d5e0f586a296ab10540354b5389e214825a8c77705920c9c1874b4f86ca1e625a6c62108f2170a5a5c72100d52cf63bc8b3c9693245c5a3c92b12512d16193878e961b00b40148b0c9687140c2aa4b418b061e2259fc5f30f712cf628185750c32154a59dc6bd12a12cde2828b36967311ec2e14b378b8a16f2439c80310e52cd659788b696671c543ad4b3190da2cbe3fe8b2d922e1e0a595cb210f052ca6164832306212c9e40088bc90e322f44738870964b24ac45b4b2386621e3a590c915163f24dc49a4b1d8c46156258dc2d505a60092424c913109121e640288789633252c4a283ab0752023a58bc2bd005600a41754b158826115a589c70b0f512c46462891b12752276489889c961f19dc3b1460189f21804211853e961b13cc2904b0b8a0615dc2aa4adb95b621b2584c2c90eee0c9c1884b078fd21e22582c83b10a724144294b03857a0dac17348ed926e23b2580c7690ece14cc29a82fb02d22bfe24f806a95cf12545734afd850208da57dc3d3090e119420088a11246225257cc6a50d46128438c806a95ef1a9435184a1082d2bb62668aec95eb09343764af38ce21bc455786d715e3249c577c93711ed2bb6152808e95d71dcc3ee87cc95d319c436d4ae7892e1e9a572c23d06ad2b8e28e841d07e20fba570c6850ee12b7e39d8add8fb21f3256dc92b122d23ce48388f295b3030c28f4ad78a3a2b561f886a095a704f42de4ad18a82147c567cacb11812b363b286e49597201445a4ac98ba601aa563c38715652b1637386ed04f6125c0354ac38b0a1552560c8150fe7015c3f98808957f1fb40084abd8d0e11ec3754abb8d0e1a240124ab98022015c3f68923100d2ad655a8812956f228455ac92311552ace389871100d52ac623c86270b752abe1ba8796955b1ad45394aab802201ec3f8892510292aa640a807a954f1e54552c7ff12592a8e1f283e10dc92a861948112953f14342878024953b03cc2aa4a9b95261e0a54cca9714b615bc51c4a978aca159c51e4a9594ba15945394a9395262a54524856514992a562b5856114b52a4e5298a610aba29da548c0310166056409f807d00d5) (ReplayFast.packedGroup 6 0x53c321459d80fa020462c86310b66274c4eb89df123216c42f6859d18c60b4c16489eb0eda15742f6898b129e271c16a8025161613c448a8917100a1ff446088b715c614fa631c7d718c6319e3eb878a98c71db44e989d713be15742cd8b59066a273c6318c5f13c6319638a86a298c7016c4a781bd03dd16762d8807d0102316431885b5123217b42ce4c61820e04140604c5d918624ac485459d8ee216744f587d713a6275c4ef855d09e2262c4a78c5d0d061a14012859b139e107c29f88c1100a22d461d80c3018204143c54c5d93a6275c2ae89e318be31744e74c5f89e2107c1fd853f159e147262ec09f013230bc1f583e508a130be04f80990102262c02e894f185d316e3eb8c038d721e2c19a89c28b3b274c4eb89df0aba027404c877f0b3a300c627cb0b0f06271c18b831f189d300e2ae84f1013e026448a8917100a1ff446088b70a7e300c28e4c5993a6275c27885ed013e026432587db189a27ac2b08c550f06245448b88050ffa230445b853f0a3a10741f88c57889e107c4e74c558136026418b811298a71d6c38a8c06989f270c11381eb180d24664e989d7189a27ac2b087db01360264089810d062e030c62748bd917a2462626c0990fb6026c625c32d02252f6e1ae879897ab2f5461d4ad19182201446f86428fb7274c2f6808100fa017402c8c4b13be18dc2f587db13d61f5c56847db93ae157407184f10fb6150406188c117b620144e389151615312e07189d313ae13c42f6809f0132312c4f585610a82230440288b50a3a0fc422b8bfe9897274c2f6864f15a32b4404d809900b2253c075832d01c20452568c09b01322b445ed89eb066604525edc0e313ae13c404f809b013215842a088c1100a22d428e83f1022a0cbc4e186c51707115c4e74ad181c6275c0618bdb13d615843edc4f115a116c64e989d709e217b404f809b0132020403e898b00ba01644a785b10bd218e42f28c4b0fb6192c5c180e3017a00941f483e3089e273c2af8c4d064a04540618ad0989b026c04c8c4d022a0ca419689c30d8a27aa628cb9312292e0e3b38c51013e026c04c898b129e043405b8c4d004a2e0c19783e907c627ac4e1844f0d8a273a628c09b0132044a627cb351875313602c894f016e0382625c023003e16c402e80590bca186428a4c4987f61472623c4f10a3931162f786409887144c09f4c4186560c4261fc35d0f5930f6198878a987713c428f4c3988fe170a61bc39d167d30d63ec87a8963b1de458e4c338fb21e9a618c7e30eb5223e34587709007200c4474c2f883610cc2284c2d8b1e3092615c5f90f692a9655288ea98530c9c16482f8984f027404c832b044d309635b89ce984713ec55f4c2181ba307e16482fc983b13d427b8ab898371bc43cb47f1924a1fc260cc19915832b0403d4c178db61b642448464982b0cc41134c1386360af41af82e6900f201c02b4c118d6a27aa607c375063630363cc8c0b96921e0a553caa71231302635d89ea980f1ad44f14c05872e0d4a601c41d07e21142600c59717ff1aec4e74abf8fde2afa5fec41f0a7d2fee378879497f311444e74b4d8a162d32450c22f046a16a42d3811f0246118c22e8ab88f770e743dd4391924622821c7c39100ca0e3a5fbc5050b792fd63d587a90bc62df25f9c49d09321a825f7c50b0a0617a25f2cae708f92f06251806b0bbe1c8a5d7c49f082d2d0e24f841a9633016c02e809f0e461d6a564c6bf12bd23de35b86b913f1111e2a984470ab121b62ea8ac890031e6c493880511ee242436b85a10ec51ffe39d84e10eb1194e2bd8b42895f2fbc4008bc10ffe255440084af12ca194c2c8896110da156c58c4b91880e1a92329c7ff12aa12bc4b288010ca625842b0886d163322dc3fe891716170c6c3c14653808e038c3ff8955095e259419481130222057c32988010636252c4b681a50aca022c58c486d8ac22d4a329c801008e13ac5f244af929625140718585008e0ca4089811102be009c3ff886d01c2143c2aa842b0aa6061404784af034a194c15a8759054608924a8c75b05321d42436c58501c62c2c2818429008e20044a58945004e1ad45f28971088214d406880db004a077c3428af88fff0cbc436465f83fa088a257c801095e1ffc40084af12a2197a59dc1ff06212cbe3b7830e92a312bc18b886d9002038c4a58945004e0b2443686b512e207ac17e80cf01b200943418af890db07fc59447ff863e254232fc31b12a912be40087ff12aa197c2578961165e2eba257cb9110021ffc4aa865f01c600ac0148b3b12ca1e0c48a8917100a1ff449a886d05d60bbc58b82bb12b20c3c1cb83ad13020dd45c684af12f92cee40087ff12aa038c2bd85030aaa154c2658b199662038c58c465f9002038c2ad8b3b12ca15842b2856712c225b44ae8bef008e0ca4089865f10022f9635a8457082625c25b9c6ef0d412cee2ad88010ffe038c0138b7312c215ac2b6896d12ba2e4459d81130222057c32a80e10a1e154a5c8c32917dd2dce2ad880101c6140c2a98b9112a20ca45b986550226011c5e04b7381c6156c2818553172225441948801129625b42b7895d008e044c088815f030a06923ffc7ff0ab620045b98783122e1ff445b8b5312c216445e04bbf92ea1bc44b84b738ab625942bd8961100200b40148b018f062efc48b4a9f964a)) (q (ReplayFast.packedGroup 6 0xa7c1284cf58bc6178403545dd8bba177c0354cf380ce01a41c64cf183220eda677c55d188d33b61b28a2e95ef2bdc675c0350d49127624e84ec99d3242c3b14439887210dc3204ce783be1a8a47bc8f7147e1afc5014b8580862e12672c73d075e1f3a671c2b50e7a1d62670c031006a14d266fca25144628ac5148cdd8ad213cc6244cdb876a1f4266cc3350f15335e139838c99ab0ed431687d099a726dc0474cd18d6e28e2667c7730ef22982666c6b7146d0fb62de85bf07da11fa665c15b0b81204e491881299930f8423f4cc7806205945be4c5d8ec6317429f4bc392e62f0c50c4cc5806200d429b4cbd80f6039440c89051065316e15e82e698070eb418a48c5918a30c44f18c030ee6316a601c8c50fc6300a462ccbd0b2623144f98cbf8ee61f743c448c5990232ac65e85c513be32fc29d8ca5139e107c2b189ef013e027404d809900fe02043d885f9198a1d54392874318561a0449d86a1123614bc462854501c60432662c6ef0e06279c3938bd118551c8e3918b34997f14ec65f89e299872fec4f34cc18dde1e5265fc6b7194a273a62bc09f0132107462b4cbd8b3a027c04d805900ba17ac3f485990cd132ee2c78b1499732e5428e48b9923622e265bc2d10ee123ae48d88ea996b1adc4f1489f9236227a659c9df0b8a274a658c0f30aa532ae4eb877d195532be34086a0995732044eb850b0b3a32bc2ac85531902142c2ce898b0102161421783eb07ce1dc465585c2995f03cc4eb4ca18d6a1aec4f189cf0aee3282656c07d00b232a258dc94f13162c6a655c07d00b20b44654c2d5027d32461648770990332046484ca5813e02644c5808108aa115c202843299472c843da4c819902329465189f3194f1dcc3c44ca38f6232946518c03813e02743ad807f01021c143a18c02994b1f8c651c59d013e320404d805900ba179c33487e9192327ac6488c06993f32844f54c918b3a027c640809b00b2017464885e70cd2327c2f44ca1962a2ffa64fcb15139e1aec64ec7e913d531361cb839d189932466488c02993713e45fe4307860e1dc258ac09f01322c5264cc41d0a7d325e1f086a0953f2a7c28e4c958ef2153a648cc810b3a027c04d805900ba1c546488681186227ac64b8c950bc9325e3f3866898631c5404f809d1861325635d86a10826273a649c9c3065e271a648c715013e027403f80810e861f643ad4c8f8a06153a646c39d0f6d322e3bc87cc9903322c4f585991901145600f80230a29322e640865900b201746458c530bd1205e40b807a991732042c48bfe9913038c0854c8180b201742f285910b263202643c91b118a2ff2642c7151869320e3ec8c53813e02746294b87970e190a640cc09139d239647388e498ff2f6c1ac4c7d804204f461c4c75839a1a92578caf10db131ae20686a096db1bbc3aa4b19865a1e3a55dc77316d91f6e1b587988b3b31d46358b190fba27ac32789df0fb6275c03e80810c62167428285650f861f143e08abb13de0c5c1928783138e308648b87fd8ffa24a45ef4abb93de2aec48b87fd125230845ef89c698430b2406e8bdb05f52aee4eb8565013e02744c5805d00b6253c3c18b0b0eaa0c7c4e389c305923084187877103d603ac55d8722963331d4635859d163227ac3bd87890f16163c19589cf18ef1afc4e14b19813a31dc39a8b1917fe027c04c84130b22115a63dc3ad0f9d31e62c9878898ef027c04e875898eb1f6c2ce808100fa173c2ec863098d71f6c2ce808100fa18dc2e286388c971dd4325480597da1e623edc7db18d627bc4f985ed013e0274402875b0eb21bbc3928c738f2a2e0e5f687b4900b20143ed8c6b0c9e1faa49ac09f01321b045c148058efa16742bc878f0b3a15e43be87db13e631ac4f785ed010201f402d8059064e0e544e383750f32249c40289350f720e5c1ce89cb05a21e243f486350b6a0d52638c6430f3231be5a388e098db026c04c80f3189531ae2ce808100fa173c2ec863498d3045c2d44c6385a20d4a62cc0d705fd1f6e02c805d0c32188c2f3809f013a1f643ed875a989f03cc3294b338776190a3edc05900ba186431185e70e2a278c608805900ba186431185e70fb216743bc864b8af21e222cec05d00b2167432586190c461792325c7db0b3a274c2f689f30c96277c6278b328dc31b841ad4c4f8e0a027c04e809918061c943ad87e313d615ac3da8935100a24546274c5583d6089a626c9cb05a20d52601c09f013a1d643cf87549667027c04e8c4d13d61f8c599877518053136603809f013a020403f8b6f8e2a2cd63a1875491831dd42c1878e8c971674325864f11822dbc4f548f1923623c248cc93f164e1472460c9f3118224644e34b339666278a571cb350a3d24662ce860f13b6274c279864f0c961f6c2f6809f013a0c6c48c8805119e24d42d487b50f72045c3928397073a272c16883550f4a1d5a460c59d0c96230248cc915116a027c04d80990f0615b44e7845508ae15341f8810d0186148a460c09b01320c9445bc0f302251f6e2ce805d00b217ac30785e88b3b274c2f6808100fa275c2ce89f30c6e18e432585c90b6a1f6c62689ef13d6158462a8783122a245c40287fd126a24a43dc8bdf0f320e5c1ce89c706ba272c3f7c2c906a9167602e80590b3a17ac30985e88b3b1dec2ce45b180221fb43f788210192) (q (ReplayFast.packedGroup 6 0x35da6c9cd6d14e22d844ff4d91857a2c945c0887b05d6316c3398675018e03141b38abf100e363e1fe851c9b1b281c6c3c6b914fd26de6c389b69b170c7427c8d85857a36126c4c4670fea22926c3c77b0fa136163c18d77122d360e36189fc9b03285c6bfca150bde284a6beca4d149617bc5244d778cde21ea4dbcd6d136e35fc6be89b71ada2a4c6bb49b7936e2a326bfca0714fe28c450e8b61873a2d8448d4d7d93ee1b0c5164d7b906e2aa26bcc4f90a8135de6b98d75863e0c6c4fa4d738f0635c648a8d6f963e265a48dc35f123535b66b68d6f14ce180c52d4d6f8be617e452c4d6d94f629942f78a709ad708fc3744d698a6a0f7c2aa4d678c5618b400e4ceb8982132c22a4ce9849a340262fc783152a1b0c500856513f926fe2258754937728042b789f8936f2a0c3618a0a9367105435349af853e0a8c0e549ab849a351437349a79a8a1b924d1c08d098e267e3768913049d266e2658432932f0e743dc499395121bc4541498f831604fa4c5c03319d52626044863692ff00cc01882fc92d71a24319c2cd0ee118be319808b0c5d253e04380830c6d113e207844e929b026402449498a6a059c29849258b3a1734492494784d21b9a4a2c9070aca009249bca171426159450e491183762442495c1d7160524962d985d1122601aa491c2fd05f609dc0f8491b857a0c640eb82e692271b9413786ec922309ac0f7490f8abe317a012c967004924364b1890e921325fc486490792de2422482c97b120d24064c1890491eb25dc48048e792be23d246dc95711cd23564b988da91a3254c46a48cf92b62342466c96b119d023e4a7808e9193253c4664885929a232201fc02f007d00de4a38036804f009c4424049805e0122047c949011d007600e808e8037006c04740198032023a012c9a30049243e4cf8024921b26ec012490993560092483c9b7004924164df8024920326cc01248f593360092473c9930049236e4d7802491ab263c01248d1932e0092467c9a7004923364c58024919326240124085810a0092041c0830049011602280248087010c012403f807e009201bc037004922164a28024810f021c01240418082009202bc88500ad0046442801090ef221443b482b910a20aa03dc8db00f520a646d8828901b241440647f9920a1fe23fbc9050fed22c648288b0914f24144534861920a218240cc91310311fd648987f49147244c47a489392262332423c913108d20c64898830904b244c4124891924a2402440c9251145213e492884e90472494411481b9246206a426c923109920b6491882c907b246c41e487b925633a21eec92b07b921a649588d090cf24ac43d481f926e207a0dbc937036d219649b88ce84cf2244133485b91222202057c8e7015d216647388d490af239c4644811920e20423b1c9110ec5210e4878762907b24343b1481f92121d8a1eec89307b90b1e43482c690372194163481990ce0b1a148c85b0521099e42c82669023215c13341b7908606da0aac83d02a902be40f80ae80f7206c03d480d903201ea02bc81100ad202e40580568ff3203402b40118ff200423fbc7f700211fd63fa801095eb1a2457a4a9b953629da63ec51318f91fb601587ec9a971a046a54bc38e2a2f0a5bcc67716f134b619a8d2c9a4f0cd46934b5f85962d7a585c5651615039e01c80e685630254158419b8126066a065c0290195076e01581da81cb00e407241fb807607ea212c03d08491006016840095f700b457d43ff805a0ffa26cc09709b1032601480c8893b027c24e4c6d8b0e31b25d6c04517592ebe01a8bae968700d45a14433808a10ca218c045086110be022842e809300fc02444ed813e13b2070c03101c10ae604e82b895fb096457e4aed808a2bb220bc035082d069604d81a4840b010c102441b806a106a20cc035083107ce01981f283e300cc0f841ef806607ba695c0311a5533262498cc88fdb19bc33c867b0022076c3f68923108935960b485eb1ac701a41ca4d6188f216ea587c5990f21242e495890b161d357e23c86e49abb133c26087589ab71d4c261875a9ab3011c22a4d5788f2134247ec90711f924a649487829aab011c08a4d53965630aa6a8c2e710df246c4374d4f8c06292a47cc92b11f120563b987ce901334f4396807b102a249440487950df21bdc02b4d4d88221aa26a5c70d0dca124c35049299252245a6a4c18b06a9351e27c8a489a8b1c1c384806a9a8709141a94813902601ea6a0c26f04a134fe3bc86190fa134f61be87989a7717fc3dc480f80ae236c4074d398c0634de27c853e9a6b059c3314d338f3234c65a388c28fe31fc40084bb7976e0d4a44cc913113134be4568897924a225a696c59b0f2134ae059815901c1070e0e181c106a534a63b686810d0a09441a94d27808e166c0894d258b361e3a691c04708ad24a649589290f2d348637786a89a3f2dfc2a9850f028134762f98d1b8e4e1ed268cc4d9156b2ad403d4d17849a0d4a2a8c7670aa1345620386a09a27073410f4d118bda153a687c6230fa9343628587709a1706543234d09808e0892683c6bb146d341627c8a4a9a0710443504d0186b60d4c0ad8ac4974f1c645d34cff8a0a173c3d58bf719fb16ec13d815b15ce01aa189c5cf0c8617bc50a430b86261da41854cfb925a238c3cc81510c8533e630587b899ef) (ReplayFast.packedGroup 6 0x304c0e6867715121c2c20f86a71b03104c52349b7936e29845cdc6bd13f92a5e3938a5e936f35b44db875d152e28045038565132e24ec5eb86ad0a7d2a5e6b689b70cda265c49d8b75152e36046c18a6c952f29dc18e878317362a5a6c0c93b16ea36046c1c31d0aca1e0a6c0c9411006367c4338b81057a145c4bc89b5073a0c641af82e906860d0462d83c5023e048c0d581d3055a032c410884d157e19f411c4d73863a1ed43ae85650f0624545c986b10a7d26de15e89b71402281c4ff856509f2317443d89390d5e1ed24dbc2bd1b3e21ec27c8a6714da1594317c31d1ae50cfe25f84ec83ab35b43178337067e075450c8a83136e31e453f4d718cee29f262fc72714f926de5018d71136d07563178337067e075462f8d8314c1317e6dc8d6d0cde317c6c04d99874a0e8c5604c5f857a13e440f891518be2a344db8a0a9b2f1ad45034d778eda0c3a62fc2bd09f236624dbc31d18bd20461ce84b197c624520eacd6d03aa29944fe8b6114250c4e41080ca83ab07546d58a7083ab07542ad8b8a83ab13e44db8d77072e075450f8a8f057a365a0eac39709f236cc51089f512aa26444e28b8d062624ec49c893d127e2f5c41e886911ca14fc16182c508421fd445285a70c8216a42588485023e202c23381d506c20abc11788109b670e5c27c82bd0cde21ec49c87b90d72282a63cc77718f135de27c8d771442287c189839d171a24ec5eb883d0a820aec0718777065a0c3a189c9c51322271c4aa895709f219cc33a867114360e745c68939127e21a44728da3062633d42d386410b52066412b84851b5f048c55c4da38e0a1e9a6bbc4f9057a36cc6bb4d9990f6367a6cbcd9917193616412880a99bf025c0498646936f29ec5008b61142d0cfe4db839719be0cfc4fb8a2d0ec61b0c5184be990d2368c2d448b1862e1e323b1c77317d10f6641d88b109b10cfe19f8d7d15761d8c54983d89b0336144ff43d99b020f6452c84f11b690f6627983d90bde29844fe896513aa26846cb4abb94e629742f78a688ec71dcc6c082bd15761d8c52c84f31b5d1d8e15e84f11b7617bc3b189fe9b770af43b18a009b0b1b0c53649db93b6007400c801b11990cfe19f8a931b0a293c53f8971140626b45398a1914ba362e18e82bd09e21e0c48b8915123e2c9443d8b931b13239429f8da50c8136165498d8513f6292c5248a111b16294a6c2cd8514c227f44b289d513422964509831d03ae13cc6c44d8589e20f646c28db993ea1b0c50e4d8589e236146dac969134a27644ff8a6d1b2f075c18e8d898f06364448b4d85857a13c46cb8a070cde207c48a8b0a87b3280453b8a17063a361219fcabb067e293c4b889ad14e6286452e8a69057a13c41ec8b2510d221ec28f851d0b4e0f6c06284871b6a14fc5c988df0c8212a46c44db78802004444d4db58a3a121c28f80c507b626b44b884b11b110f6627882bd1186238429f85410c82190c0b783d9103e22d428f851d018a0f4421b848b0802225441680e487b3190425589ad12e20f646d288b510ca16a42d38123090a362633d86771b1136961ec851f0a3a031421b848b1b490cfe19f89fb149629245088db389f2365219fc773067e296450984f3057a36be6d788b50cde207a6d7c51d07f636c451c433f89e20cfc4ff8d9514290cfe27887731b5e36cc4fa8955132219bc19f8b2510d221ec28f851d0b520b0c16283f7023e2afc45dc82101910cfe4e2899112aa13c446188e10a7e15043208643095605bc6da88b511762c9c43285a90b4e047c09183d7090a210c161833b067e1fc43fa8aa9114a202c23382ab03aa20426dac51d07f636c45074db389e21dcc15e8d970cde210c59384f10a3a0fec4fc8db18b360cb43c64daf89e2280450b8d95857a1d8e337876299bf365466f4dad857a21ea66fcd6d1456289451a8959132a28b45068a29144e15743dc8cdf09e624ec592886917ae33bc61d85a907ee031c0628da29b2b35b46ca8a57149e292c5248a110f7213e46c94d999b3224ea6cacd6d1b2a29745328a5914261ee42798d929b2b36545388a691b5727fc5b08a149b2b13c46ca8971135a29cc50c8a830aba0af43dc893b127224fc45c8bd7107a21a4472851d187614fc1ec85a70c82121c21b80c51b4936566ca86b913e936566ca87b91b2e282a6cac4f11b27365449c49b7936e364c6d4c7730fa1369e4328aef11421b626c9cd6d1b2628ac5128a3512b226544e48a2d141a28a451384f30aba337c59288690a3a30ec2d485a707ee031c0628da310ae2e4c49f88df0f721ed43218171096a0a3c6bd81249b471504337817510f6049415f8da18fea20e266fca251456157451484f31392265446188e1127214fc2a086410c861ee43da84ab02de0a3c3fd880d116620ec6d085a911a622e466f851d086a0ff426c4da182de02a40a4812490231bd44084d939b2627d435c8a189b2735b46c98a57149e2d844fd4d93857a35b46c98971135a27845398a8314ba29a427c855d1b3e2c94434887b0a3a30ec2d485a707aa031409084871b4636846d2c401112a19ec55f4da390ae24fc4cb4da18a7e150425884370c82237c58f87b9074632f26c9c2bd1ada364c2798d971aef282c6bb8d9f9272265a6cec2d30409366e43d89389b3319bc41e4d978cde13cc15e87638ec621cc48d4d95857a)))) (q (q (ReplayFast.packedGroup 6 0x8e2703c71512e538163388a5e952313d433e883c86cf1a2412186e680f32504401893910ce24ec437835f073a26344e0859f18b62a441b380789c0713c42a04a9186be065c1e3436786ce0af412d839d068101e649d886f1bfe2504401893910ce0af41ce835f15220f141a182e900f221860528127107621841584e0189e220f26ffc2bd06d235ee06382e895232504401893910ce24ec43782bd073a0d7c1a1834105d20f140528127050235ea19fc1d5067e2a446ef4dfd803a00640214df985d2052c1a14dc18db2122436d4db38d021c3c3534a91866e2a444c189f31416295c54685050b9e1eac3d38cfd04f61b0c541870b1b820e32548ca9114a633fe35e89fa952336cc18c8db30b9e1eac3d3827b0a0a331419b8df9132e17b467f8bf70b76017404089eb15221b0c29b89e30e1633226fcc59f07b537de0eb8a7e9b67173c3d5835d0a0a0af45038db3127635d46654db38b9e141466289c319fa36ae2f68996999721bc5ba82e90f06030c2ad8532867f075419f8c7914a90f6e4a088031272219c49d886f057a0e741af8daa867f0cdc19f89f304ce295a19fcccb13a6258c4fd89d1133a36cc2f685ff0bfa17e4524850b19fa174c43683db1bee293c390839d1bf20cfa6fdc28b16d137e61af82bd127624e44a0886f10ce200c1748343078a0f1c0528149055a032c41288169bef274c4b18db30bda17e4524850b19fa21b42ea85d31bee24ec5be833f8eea1ea4139839d0f6e1c942c38b410eae0cfc2a74cfd8f561e9c67e85bc9bef21bc48d4db3857a167c1ce835f063236cc3dc4df1814a367a6edcab30f51332e19b8ccb04cf173c3d587a704f614146628cff04ce1c2c38f806b1b83056c0b285c10a6e365e2638cc89997173c3d587a704f60cdc02c838c84cf173c3d587a704f614146628cff04ce05940358ae70b8202cc4c7426784f614142e78cc50a6614dc2c784a1083201ac1f08cca83ab075413389f5173e376a63ac8ab09b1099e1338c751bc5364635e8a009b171cbc3db4c75973e0752317c85b12810f6e3ba8df084cf0af431781d504ce26044de89f11416295c53884f3173e2a3418e856b0f06245c5928b8110f6147433683db1506304c1f88c7487b7075c6c842678c5e07546cb83db04cd228615e8d8a87b71af46cb426784ce2e7c545426784ce265c2f98b9f14d90aae0e781d31839099e49c886912760af419b8b9f14a625e44da89e914da13cc2f9883d0b52169c336811f0246048422c8b6114fe099c5428dc10e161ea43d386eb02d209b414f85e5049e127c0dd86a684cf0f6c49c88691282228433f845d08c21b3c3f88abf100e2aa41b381d30556099a6fac4a908cd37ce27a84f7157d37c618b85870f19365e4fd89ff09e617cc5cf8a07186e15ac49d893f11722dd4472851f0a3a1e0c3208643018610f418b819513f21614079810e8c9714043fa462f8c5e07546f88a030c96365a54ec77d153937c631781d50d7a192c6c34b158d8629a2362c6c5147d18be3178b151bc537b6281857b19612c5658a862f1bda17cc4ff8def8d7a29b26f6c62f1bd137ae33e84ff10f52c563178b151bd32a346f3c6bd141537962bd85309bc728046f0c6bd14ed2c5631781d5162a377e50486bd15152c5658a8ddd93ea376e35e8a1c962b265c49d894110de2dd44018b15140e0e741af83191bb30f146ebc20d18b5375635f8a42962b140c6e9855b19c226ec2098b150a6233d439086a904ee1ea24ddc6bd1375374e6ba87829ba3135c3204dcf841a0f126e4c6a50d4209e40f74dc38e2a1d425f9cbf309d936d6079830e9b170d9c4dbc1d305cd18be32581d59ada075434689b70c5e295453c8a1f137225f45318a8f057a265c6c4c55d09e224ec49f88b917ae362441e462f8d1a35b46da8a930c5e2a3453d8981137a282c5328a571b162882317cdb5152635b46e18a6113fa18bc5094dc39b6a2a4c6b68dc31b9227d450e8a1b1a3624ec5ba831f0f0537266b68db51b86372415e84f91b06281435e8a849b9b0c743c14acb959624526e5c8e50c813706340870b0dca1e9c3d48ae71b8136d66b68db514f6299452b8a210aba13c415e8dc3151219dc62e887b103e107420f88e1116a291c320851d09a60fc42cd844c9b7f21f446988a1068136d66b68db51492296450984f3057a370c6c18a5e9b6b1a346b68dc31b6a286c5088a17142a13c42ae8997127624e449f88b917ae21a4472851f0a3a14fc2a085a70b52190405183d108ba047c21b8401019220ac44d4db59b8635b415e8dbf1b9613c42ae8db49b97292c52884f91b0536fe6e18d6d1b7e372615e8a4b14d6371e2788d829b7f0af46e18d6d09f2360c6df8a411b8b1ddc6d84dc38d021c2c3d387a90d42127c6e0c1690bc936fe27c82bd083e14fc62e8857127e1aac3da4dbd9b7a29342af8a3c9b7b15742b18a369b772c443da49b798f226da6dcc803128136d66c18a749b6724ec49c894110de219c4018dab85d20d0c1e38149014a05b46cfc1270196209441c4d838cee1c9c43d8d7392721ed24dbc1d51ada26dc5378a79143e2a2c5318a09151e13e415e831d0aca1e0c48b891510f62c7c6b949b7936e288450b8a1d126e284c6ba839d16cd26de6b682bd136e2a3453d8a0b14ca29c418e856509f21e0c48b8915170221ec5c9866d0a7e) (q (ReplayFast.packedGroup 6 0x214e4298a7a9adf35bc493417582ea01e46f08a0113fe0e745b44de182ea01e4732839d1bc21f6c4938b1f0f722e7c6b64c87990e24ea732c17500f20e745b486bd14da2da43ed8927163e2e345cf8a589cc7140c29a4e6182c6045272fc0f30efa0c3a5b4c5f31c0d26165f687b884cf119c4548057130a00420bac26716d2282c52b81751cbb0c74495cc79151905d61338b6914ae14145058a7b00f2396c49540a982ea02a4093492b9b022a3415e836b1255396e43989330fb524ae174892b1506030c52b8e5b0b1e367a72dc5350826367a72cc17d0bee2aa26cfc6bf148d360652b82bd06d61b0c54187db125a21bc5ba82e90f06030c2ad856f1b0214d25b4c59f00f2367c500839d063227744d482bd06d61f6c496892710de21e458f82e906861edc3dc8b6b02960294399817916d1395e41b81269c9321bc43e4d9f84ce01e41ce8d9f13f639247034e55803623426cfc3191b3d394e05280ca9ca3006c4824d9f9b3e37e615e836b1bf1367e2cf82bd06d61f6c496892710de21e458f82e906861ee405285ff1b3d37e669e892d124e21bc43c8df89c9f36140654e4d8d7a294a725c93111ca190a724c5ed0bf2391e6f689fc954b2a943cb4e45814613f42a04e438e4e2a12720c4d50c8d083e10782ec9c7f19dc41e4e3d88e613b271dccb1149138e635e89e89c6f104c3544e3581e60442719c5ed0bf229846f6c77d1bd938c620985309c5f316c4508e2d839e2ae2715c4fd01521502710c40d0a61099e03c826714f6282c429c3190fb624b45ba886f11720af41b58e1118b624ac54681cd15062e7c53284f119de1b56710883c84cf01e41ce82671bc61b544298e079c0e1ee2429c60b173e296a36ac6d50e66381c3db46d59402167c4d489dd0632214a0dac2bd125a249c437883d10f20d0c1a081b50daa08e402881d3024e0314176485390a62dac703c93911632d1c3ed485386d6203441d87db0a370af4496892710de21e4709834284cf167c15e836b0fb624b4493886f10f22c7c1a183410f6e1ee45c6828b0bfe17f4133851b0ab6214c4e0898d13fa20343ba883b1162384a429c92d0b3e0dac18c828b10de0af462d88a105d2384c0e78519107620f442986d50471146e3ed8927163e1ee42fe85ff0f6e0dac15e887906820a2c1a1893111ca24b443788b90b3e2374705851b138226344068aa91076049c06382ed0a3e06ac711451b8632146a422c0c705d9146e45c8e0b0f7217fc2f687b705162e344378c5b1bfe22840e78cb11c0d099e2fe85ff0bda1f6c496886f1172167c15e836b04ce27044c68a0710262aa42b58845106e382c093851b00a2031c34682ed0356076a133c5170b3e099c714c55b1526389e28582aa9c270af46ff82e9018a049a133c7db125a21bc45c82bd06d62374133831d136a27a455488371c16049c06382ed0a3e073c7114e0b89ee031428f42678fb624b445c88dd126223944938b1f16ea21bc15e836b1c22316c6ff88a105d226d44f481cf018a099a5b1c60916c512e625c853e97b318245ec8ba49c0f26844ea8266978717b42fc89fd0a161df407985530b0a255e35d89f884cf38740eac5fd1c2501e619b81d500f228844fa89c7143e255c50885cf04ce1eac3d38a1d0d862f0a4abc95717d62872665c7ab0f521c844364957943e285c4fa856b073a1b0c4e38957142e35d43c18915163e1edc3dc8b8d0e4a17b470387a90f4e382c4364c658cea19cc3f8433f8bf2380a03cc1d5066e0af403c8a7b14f225bc4ef8a01067e293428285cf04ce1eac67e8a7706ba17b418e8997199624ea19fca7b140227744d482bd073a0d7c18c8de3067e246c62d8a73039a2e7c52d84f11c4e1edc49d883d0cda3192713cc651c4b1a0470bc72714e90cfe18c835f073a0af44358b8110f22c7c444834306821edc3dc83c702f20a2c25d81498292204c41f819a80f3075419f80791c2e2a3a711c4f509ee1fc2710c66d1c3f0fc43524e1d9026205c3fa83f5100d386e0e0824e9c2f282418c8a090b3e385c5f58a8a9c3317b4658c50b0eea161c6584e1793da26e42b58783122e2e041ce83d587aa304a03cc33f00f2075270ac6b91505383e385889f8d021a8a03cc079113d38362788a64913f282c35e8beb1519135e41c883b0fea0fd43fc407997d601e426b8d75140d146e50185ed0bf227f4285877d01e6154c2c286c113f1135e18c8078887f15ac3c18917164a135a1eac56b0f06245458f87b90bfa17fc3db8917170237fc4338b25039e00ac15e843f0a3613d428e83d510f5146e3fb87f51076205c093828b0691135e4098817100e0fd43fa843f89ee031457143f589ea0fd428e407997d601e470a85f90bda10fc35c83371c0e016402d8cab1c1d10fe5f58079073a376470687b685571df4658421183ae22e444f8b750f0626d44f48a7f14c2142c3be80f30ab2154c20e85851486084441e851d0cda0fc4353421180560aac28d84d7042210fa70acdd9132d384e25686409c2315ac3c14dd9927621bc4a08803073a0d7c6ec4079857a167c4e0898d140e15ac1ce835f00f21e0c3db87b9122e17fc2fe8b8110ce37fc1748343068203146fd4c6d98da275a707c38d0f55381e38a8e0714ba142c67e85d516f9383639283370f521e9c2ea838d1c1709cc3a94e098e4a1d4a582c127160a) (ReplayFast.packedGroup 6 0x6c00c89069d6319d415f883c86f70dec37e87969d5f19d415f887a9d5b0c9c18644b7807a1fcc25b817d15512d56299853502d22d52755c04708a5267e3b6899e9d53103c5b44ea7803600740204ea58c0a2e92751c031006a14e2750c66f12e53a7e3f387150f4d3a7630287b49d37180c52e4e9989e616a274bc71514d13a563f387aa9d2717642e28a6e9d2308e41a0425b8ac2380a11cc1ab04b608e2747c56109e2150462887829d1b19e441e4e8b924e21942d34e8990b624ca743c123023e032a742c521164f2c9c4214e838ece1e22740c4f113f5207640e860c9cff186c30b8dfc9cfb0fc4061852096971c7c5a54e759cea026c04f859d0cd539ee2ec8e798a0614ca73bc671103d02be27982bd018a048c0574e758136027c3344e73807a00e42a14e6b80ae22ca1fcc3f90a39392e6dc87b88dab246c53440798b1217142828e30809301245108a1700f21b5470c85ed0be617e450a8cb1142538661ce8e190f710dbe1b787989c77238c67d8dd1100d38561f88cee80f3012403c8a1f0fc61b526f4c2c5068537762c282aa98df0f8424984188dab3774024c1751bd2282c18c80488a3731bc32240499416385472d804889af1a140f186a28093282c35e8a8d14f639ac52b80490aba15a45328a47065a2302024c7db125a2c0c0e680490bda38ec45c82bd0daa1472024c98114162c0c0e787db125a22e46ff89f1114226f41b582bd05d2031426b89331006030c6c48e4b032e146c1e280490732166c70e84d5148d146e4938865125a22e415683bf1c3a146c25484f30b4d39ae50586bd151a164c581836b057a0ba40618a0b0fb624cc401820d0091392e72587da9bd305d403c8a8f0fc637a271dc4f109e629946588a709c0f13c45fe404993e60f3419681950eee04546928048965f0af45974de982ea37a26fcc1990c85373e2098b698a0615dc2984b2f8cee207a073c0a301cd263e2bd853282eb01e40ba81b514021f8c53c8319073a0dac3ed892d126621bc4018dcf160521161ce8e0687b721bc17441b582ea2cbc0da87db124e2c7c1ce8b690f722e344ff85ed196227f20dacb2f06d605d415e898f073a2da41ed87db124e21e458f83430f722e345b587b702f217b44228e3b03690f6e5b4831907b61ee45c685ed1bf121164d28cb1134106d615e892710f20d041458343125a21bc735807b101a2aa442a883b036a13dc7118127039e211271dc9d9196227526fcce3b149537c65cb82e8931f2cbc1b582bd0a2e263c2f985ff073a0c646fc87db125a249c437887905d237c41a14e718a0614146b6498f8a2e0e745b4898f0f7139be20985349cdb13ec29f4e6b805200ac1764bb18af22ec2723cbd70a8d36263ed8c6f0c812d863bb85930f1d2cbe597807902ea1f8c5044b2f82ea01e459787e314aa2d842f98e4714dd2d861ce897d13720af45b087b91b12298c734c32d17c1399e278853e989703cc2c38c4a98b70cb43bb8d24965f0af428b8b2f1cce26e44be8a6f0be60e741af83190f7224ec49c894110de219c4018c5b05d222841a08343078a073c08f8123055a39a258cc5930eee2c62734c0cb1042213455f8deb04712cbe28b859f073a399c4c787b9171a17b45974e6782ea1f8c03c4e478bda17e47234e4d8b262c62723ccb114c505d603c81750f261faa6fdc4131bc71c0c3504dd99c220c765a487da82eb378c0ba831d1bf6281c18c8dd89c5324443754e13818e30ea6ecc175063a37ec6ec8a069bf724ec5ba86bd13f615ac6e94c4f8a260b543b8431d82ea0c7450383191bb1218e3be8c4e90532a143388a7e863b05d418e85170d7a27fc4a088031272219c49d886f057a35d41ce835f18260d0c1a083c505d2097c08f812305020ac4065882910c50c766ef8175063a145c2cf8a07131f0c641ed431d92762dd419b831d161627f42e785050af614cc06880db0a6233146f686210efa03cc2aa83df131e011218ec59f0a2e0c741ed417582ea378a6ebc2d30d121dc25e1c11f0b5105d60ba8996931f263c16985c10ee21a24664492b92561e0a0bac1751c662f0c0ba4dcd8d7a28225e1c5f90bda1af47234b2f9bda298a0bac1751bc52b6e3be80f3165e0aaa1b4c2bd05d20d0c1a080c502f237ea0bac17506d2265a495c91f11ca337a1b4c5f3134a27644ff8a4b14da0e741b448bd8e161eb2438c3e7098a10ba1eac35f06850da618e856b1b9a245c5c083d484231c2c353417582ea281c5e1899682eb05d44cb420f84521b9a0bace4d0bda38a41ce8175012e024c4f48649117a37320bac2bd02ea21bc1088369018e083c6ff421182ea2dd46e68a8b10de17e42f682bd06be0c6448d8c5b05d229fc0e68715042105d62fc85ed057a21f4438836902ea0d0c53081170a161df407985c30aa615641f384c50b0a10ba438c88b10fa17f42ff859f057a0d7c18c83c506860ab449589b5155220dc0938e1310e2382a495cdcd122e2e046eb4175863a1e0c56d8dfe80f305d403c892b144139961a08345058a049a72ec6bb141d24ae4958e19142a30dc50b4e1992722d1c5a74de18d7a27d26c0c49109d924ae50b89f50d7a28741ce8b4f124e2c7c5c687b91c32284a429c9c70032007400d88da82eb01e40ba8a0b10a6295c72e8a0b10a6295c3ed892d16ea29ec4958a571b021e0c281856514c9))) (q (ReplayFast.packedGroup 6 0x158c5fe4973892611f24b7c15b027d257e2ec89538fce1e9a3c6c26b049d018e36188d480bf1ad446a40338bf21902017c0130086010415d82bd119e1dec601401783a20afc1754015811e0c3a009c03312e6005c00a801300c62414017805f0ab615840128e3506523c4a031c05f005e156c00b801500261e344b7898312a60cac0318f188f1b005c00a80130aba0094196897e80c7156c00b80150026157c76c405f805e156c00b80150026243402f806312f61e341958ac88f1b1ddc3f4878c80c7004c00a8017005e243401989730d86254c02f855b002e00540098ee312be159c012832916fd017e02f855b00c5017e2ad8ea3002e005400985d919c2251402f897a9cb7396c581405f8ab60cb402f4edf8fb21f3a76dc37103b20bba750c41f12cf13e42f7853e8e9b10744b3402f806625cc00b8015002600bc750832b0e993a860198973002e00540098ea09daf03ec18a4d5d8c122e920c0c4f90301319e39387b696ff15ec71a498380663b6a4bbc2a90ea9259e269845092c70aa41e2474d8d6a24120c0c6030a8100be0098015002e00bc3a64101840a0c32018c7250dcd00be017896f0fd200bc587896e805f0054009801712ee236c3bb803312e606044b18031005e18ec5bf898312fe017c2cd810112ce257c08583fb01de319c4848cef117224b43ed88cf0fba3b5c63d4c678eee319a5bfc77716fe1e2a02fc05f006200bc0da4b7f8026005400b8b7f0fc624225bfc0150026005c4bb88db0302258c5ef892d12622f5c4728b7f12fe00925bfc031005e17e476f833e830306045bf4c7987422b02602c6030f712dfe00b8013002a1d32084c4f90bde1502080c10900be04040d28183061d1d363a689048303017c018802f18f2164c08a81111d46060432d81a492ff161c71a4977821225fa3a6c0331dcd05ce278854282e31cfc31387d480c305c40b987b8806b03cc2c08b7e806700d40198f0300c1023e150820480c3023c4c18013002a005c484874d12f63cbc46d810900c2017c01a80330d520e5437787030d4a2abc4bb866d125e249c39388fd163e323436c87b7180a233a047c74d12f61ddc030803500661f743c586a506563b941d983b50572023c76b8d5d15d53bf65a388888e9b005c00a80130e9a3c42772c765021200543e787d11dae1cf40c782050629348664485428e9b0ca400a8013002e3ccc46d831b1a42156c01a8031005e00cc77e86a5044e1dac3a68ee49e67042401880331e630c8c17e4d21802e004c00a8109006200cc690835d05fe236c1ba89090e2a3bf2690c035006634847984283851a0a0a0d4c1b103520b9a141c2830789084634082109e63005c00a80131dfa1c5449489089e5f042401880331e5b0ccc17e4d859b0a03224dbc371136d3cae1b882e704bf097c1e24e599cb22aa426a86409e53032c1744f2786ba0d52731c57b1cc53c96125835a9e471f643e84f218ffa222278fc24b0dd9329e12583af06b51f7e2cc87df194d3c765a38798930b180c4c28bde9e371ccc3df4e2d86ea0f120e9c1d31c5935ee1b98d7a96e31e0c5b883c69e33239c771c035005e3b8a78bc7b916d6207278ac29f06b5018e02f80350062018c29a8ea30a0a179a3c4c7650f1137c66f887969e271b0c4684f118d7a2342787c72d102530161148c049e1b02940924f0b8f0631442a14f098a0a14da783c5f30f7216a41cb811706a92b264688035005e3b8c5644f058ac21e0a781c7150d5133862818ce09e030f4c2324eff97b60d5277ec03500661aa277dc81f12293be6279851e9def158461d4ef5879605441e24ef38916311a778c15318753bae3b4876f1dd53bbe2c285529ddb0dac4944eeb8b02154a774c37105cd262e12586e68213005c00a8013021224143b6898b1dcf1ad44b94ee58a6a115c4b1856d12bd1a3e5a38795164a21ec347851c9dc713ac22b4ee18c3a2b7a76cce3500493b5e39e873b011d19ce3398675157d38d6018802f1c6904263b6898b12e604243b48017002a004c76b85831db21e3a76dc6b912e53b5e0848769002e005400985871dae1e3a084c1090ed216643c487e902113b6619a8ea18d7223420dac115022206040d241098212004c00a8017036a24243b487e30f15163e38286e48213004c00a8017036a24243f18769021106d60da805f00c61e4c3b785eb19c2163c4af8ee10d6e25ca662c3fd07ee2ae2084c789020a042476c41b58026005400b81b51212259c3b78cc512c613c415d8edb125a20f47508ee18eda262a76dc017002a004c5a788cf05962f7c46d495b903e249a0dac96f12ce3b6c4c185f90ede33144b1855d006200bc00b801500260b2416888db12b60e740da8b8d065624ec49f8bd711ca380c76fc0e3021606543214edd898e170276dc06100be1f5c3d582c905a20e3276cc031005e005c00a8013021a042c2cd8ed7866a2b244684ed5885e15623cec6fd06ee1e72769c5751cf13b46387870d00d53b3e06e82fa9d9b0fa425f84329d9710842118aaa9d930e241c5806a95ff1ea43d3838907162bfa5f8c7a90f4e1a8c0b48bf09d7309dc75c4ec78d7e282a762c83d1d8724b43cd4ec189d6115275fc3df08653af6275866a9d7713e441e4eb982b60e5275bc35504da0d6a143c287035e08da75ac75f05cd3ace1d6835287ff121c1ff490793be) (q (ReplayFast.packedGroup 6 0x32740f9859b164539b61648eac867f157419f4e6b837207c26cec93b17ae380a6c2c5130a22232264ec09d0132089c0dc82249803089c11281b903e523166008c9d118a274c6c28ca113ad361646289d30b1a3d3a661c7770f1d32de3be8cb6996713e43018bfc99271ee4641c17b0a8131361bc8798918b23142cb89cf19663022462cc8313e632cc4f588c50a2e027c04d809900b601647a789d71956198c2f68cc319261ee40798325021a0e546958c4c992723144f78cb313d6330c49c8b4717be1af46494cc39e9e275c04d8099116d32d61f8852299671ddc2cc8517168a0cb4656c09b0132016408a81130162038264fc30f1b3a0c2a5aec3ad16b9320e3f08c0098fb116437786e4980339d42cc8c0113d51a3e347840098af07041ad4c558a221dc2629c3ad061d12e625d84b896c72e4c58f8b6295a7144c5694c2f83ca0bfa616c93b127222e45a3851d16e71e541f88b72984b2e5477c4c0787ca16f43b882cb19592a9e553878297f30d943cb4b6f86ee0f12462c7e711892cd623d85ba918b231462989ea93cf0f8c3b848c59cea16544e78c3119690f961f28c2487d70fac217443387d610ca2cec0cf0215152613083c487cb1a042a489ef07ca27ac04f809d00fe02046418b6e8a930f944f5809f013202042a48cab0a761a6c46289d3184a1a0c219859d125a22e462383f10d762fe22cecc250d0a1a0c46485490b3a320402e80810d0231f45a789ca918b0f944f58bff0a9232ac29d8081118a278c3418433013e02642098450926b04f41ac469b990232ac2b285611965152634d83e513d615244e98c0707ca327a2a4c9e70d3615241f289eb0ed61d9449a86830d0a232405885531e9924d634d851707ca27ac02e89e31eae24d24f3c5490136027c34d866313be1dac29989d307ca27ac2b5876501320454086831701c603ac3c18917168e279c4eb854f07d6232434286891986278a4f3c3e513d61e0c48b8b2509e23c2c62b8c468d3715243b5807f00fa020402e855b184a1a04341868508fe23242dd89db0d36275c4f389d301a22cd429b49e789f21a0c34288c901421a044f383e513d602444a58c2d185e1e0c5718917164a2d1c4858c470f321e542478ef105ca1be46c24c2f8136026418b80eb021530b61f289eb0cda01fc03e80810186033c77c8ae310a622d47a282dd103d2cd61f289eb08262ffa34dc0810a92309434186850d3623223e1cc5513851a6e3b587650b0a03b476a454987ca27ac5ff87c30d36027c04e807f010223144f18549166930964f188c587ca30423e1c3e513d61a04603469b87ca27ac34d87c3139e301c2a4c09f01321a0c34c845108ae15244cd47c387ca30223c3ce6b09b11c8e45684d88d37027c04e87550f861d6a1f2c69b139e166c1f2469b87ca1a6c2c389d68d3723144f18681184a1a6c1f2809f013a026439187590f0e089c63b4723918a278c20f8681184a1a6c3778c3113de19b403f807d01021c943a28c2d10a62abc49688f10d661afc0fa8722985b1d945ac4c25813e027403f80810eaa1d6c3ee8742918b0f94616868d07ca027c04c805d1eae1adc4e78583185e0fac22847239cda270a1f2c76b118a30944e985310f12027c04e807f01021f741f289e30d021a6459a43e580ba1dac4628c2513a614c41f2868d0f121f743f18533013e027403f805b0102034446486890e45344677e83c6984b027c04c805d0a2e34444f18f5708ae30927abc3e50835344634089e70d061e243b58765013e027404c807f01021f8c3ee87e913de27cc3a1875513be1c9c377869908ae1e542178927163e30ac3da8d1113ad3d5609e85c09ea70f946704f5189f2366c60242c78fee0b1a7a7c53b1e9b027c04c80810d763afc4e74f4b81ba14ca75fc4551d7e115a62bc3f118ad3d263bb8cd89e8f0e0c16583529e8b1e6449688b916ea20f428f82e10f05005600a83109e8709343754f3b85fa0be40b28f3a9e830b2c17c8f3f86fe0e040354f3d859a1a1417e82f90d461a940b284a11e7709ec0354f398ed20d541ad816904da01aa79bc859127d3cd634286a69e67128c0b4806a8c9713fc3254f2f852a1d52632c8690b4e3a643dc84b502ee02940a5828f101a205c554883b0fea319409282c310f53c6678985df0bba2df41c287a89e271eac3d3838716f93c46559838b0f553c0e27585890cc13b9e6e886410c8613540a88ac09dcb1e64496893316ea200c3c1863d078d3b8e3db8b6b00c20a145544edd80ae240c37f4ed98a0a3b745fb4ed18aba031c6fc8bb31875229e23388a710753b3622b8ecd08a539b604e809904410f461e88e6c95ff0d741e6401380262bfa764c0131d9139fe0098e7e9d4f004c7534b4b80262d2a751c0131da1376e0098dda97e3004c5f84b5580262d5267ec01319f9332e0098cca9bfb004c6fe49ab802626aa674c01319d102160098084929f004c4a749a78026269a492c0131249020e00980828083004c02040878026021a021c01300850116009804499eb004c67a4ba780262e9a2eec0130bb934060098d009a8b004c6a24bf580262fd25e0c01317812df60098b7c90db004c4364af980262be2035c01300d52b160098ac49567004c5594ac780262b1a71ac16902ba0d5a670c4a108312dfe30187b49593103c4c1c5910a6125fe2c8810c92f7) (ReplayFast.packedGroup 6 0x13c4640c95b0f2931de2e185bb02ba04fa636c0650bd530fe05c813e9863016400c8ea6983308041864c15834a057c0238110981705941ca4c0986560d6c0e0820497d30ecc5f44c078c562ffe39f87cc97d31d043e74b858b2a113256ac6b7148927ce02c801b003a006448449ef8d7228224f5c3f108a5278e151807c93bf03ec2a9407d80b201f24ebc75d1b4905d616d817493a701640ac806a939f13e45f449b7807a3b2a0bac7b102e9268e2838d6892970c644db48c58ad237423c6c4cf13451a663448f42806b1df401a43ff8aea39ea1f2c3d307fd07ce1688eb2813f0a6c70d409d8d323d4a04dc1bb0f19026622984bf08ad020606880c080ff01645c2407d803637f202eca55151e0cfc531405b8b3a147202cc08100fe01f404c885300b20c6c02e405980ba01645ff89d280b323144ef856b01360aec3c18915163e01644f788c513be0f9404f809d00fe01f4040805b0eb61d543ec872513e61ed42fc85f313ae273c4ed409b929623144ef856b00b227bc0f989e307ca016c35083f10f06245c5928b81013633bc655405d80ba27aa4e7c77d1a19026e040807f00fa026442981f313c6073434f8c3f05cd016602c86ef0136274c46289df010201fc03e809910a601744f58987863615ac464cc0b17bd017602e8c5b139d1a6e1968d248b3b0fc4354409b80ba273c0f989e307ca2e6204cc1f313c602640f2894a8133026402e89cf03e6278c4648407130d026634d831701360264075859c929707cc4f183e500b61a8a3e1c0f900291a6e3e1855b0d362ed44f547c397fe2b544f589d303e6278c1f287c313ae1df46038783122e2c9428e83f11295301e1f284ef19211f0e56a89eb13a623144ef805d139e027c04d80990f0613c448b8915164a2e4c3e1877b13e617e419f853f01c60c9420e8c148f872b54164832513a627ac3c18917164a301c48a8b9309e201744e781f313c6027c04d8099181207943e1853f04b610740718c1588a239f40854c0983e6278c1f286a51cfa0bf2603c1f313c623144ef83e5190233bc1f887710d4a07946c24ad580ba273c4e5c777138f0c9c69249c395aa33ba02ec05d138e24e202ec6bb13d6016c4e187dd13e6027404f87550e4a23144ef8987086a0f9402e8c8d1856272c4eb8c09196d271e35d89eb180e27bc5a38bdf138e305463b4c0987c6140c20b4c0783e6278c6188c0896370b5c3b84aa7832e30624e1c09f013a1d6a065c2e705de0b04065498783e6278c1f2894b80b61a823e1c8c513be01fc03e80810bda17bc4ed8d85180d1e163bd82d1075a0c32184c54502032c445c6409185921df407983250621016e0f989e30dde1c544f7805997fe274c46289df00b21e544968b7500b638444f5405b83e6278c1848bff01221e5449688b90eee016c0f283e50202275c720877082030c245ff88c513be274c0488795125a22e45eb877700b613c42ae851f0186040419982fa820307cc4f181e5118a277c1f2809b013201fc03e808105e61dc46c289db1912042202dc3e500b61dc479684ef13a623144ef80c305ea147c2b48d25139d016e19982f880b30c240488bff13a61e4c3ca831703e6278c04e809900b227ac18f87c280b324b45eb88b9062e07cc4f188c513be026c04c807f00b6016460a8c6d0aba30ec3bb80c302160bf417d80e303ca0e4c19f89f3075a0402184cbff13a623144ef809b013201fc03e808110a60c2418b8785155e24b463688b917ae32b42cd84f10aba30ec4e780c3083e34823c2c08100fe01f4429831b13d50c263c28bff13a623144ef83090aba261a3c2c8b90f090c261848785925a1e52184c94b13960c244f5809117fe274c46289df07ca2f5c4e189d7187633bc06183f10f0a2a9c581c7770ee12a9e4eb89d30f2623144ef809b0132016c02c87671b0a0cb408580e3067e27cc1d6839503860c323c2c9d703e6278c46289df07ca026c04c807f00fa02044ed810901c6042c08683350f0a372428a8770938714ec4c3c30918da27aa4a5c30913d6020403f807d10a602445ff89d307ca0dac3cd892d117221bc4c3894b09de13c44eb87750ee1261e46289df0aba31b24a5cb03039a07cc4f183e51c3e1472184cbff13a623144ef80bb8ad62a9a048c09105a2272a048c08100fe01f404889eb0592214c5ff89d3118a277c2b58eed010201fc03e831b10a502465ff8091003e008405a80bb059e07cc4f183e50136026402d810b021a0cd42cd81ef15ed0246164808100fe01f44298aaf125a22e44378bff0612270c04889d2879f38543524091810201fc03e88530ed223144ef89870122252c58d832d05a231b41e78d25139613c42ae8c3b139e0dac70580c707f20c64717430997fe016460a80e1066a027404d8099044a0c240854bff99762ffc7a689ea982b07cc4f1809d01323052652c5fd1749328606e8f3097ff32845ff8591194930560f58c149e9f0dac3cb4f4d8b26330e19a8cc29977270c0f989e30d7a1afc4f58cbb139d3d162b2810883e306ec0f84efd8b2214ca73cc24d0dcd1a6e46289df0ab615ac2b2869b13a6275c06e8e78963b142c58e4ed583fe0c32756c01f01c139d6197859101ba3552720c50f0a1a232264ec8050f6d309e2fc84f10a7e34c43ca4c118bfa39020f9cc110eee1a3402d86b90d6e270c4e7832b184e))))) (q (q (q (ReplayFast.packedGroup 6 0x29042b68a50a08b019c0348392a0870dd450c50418d76291281fc3af0762006a81eca4f0d7227ea81dc2a5053a1b9a81cc3b50766006a81bc159027d40d654c8a4314c2158c53b4bbb857a2eea070c1110226057c07050338cee2942818ca2709e22892817c6270b7d40b63f08660a0570cc417c49ef93de2a02814ca8f14c617e453c5023a04629726b8c66f1ae1409e5328a7b19de295a812ca610bf229da54aca9514fd408e2fc8a728897112c810c499082d407e7cd8e30a03b128c372501b80d611cc4d3501985961b9c3838d451d673cfc7595017831a061c1ad4b358a222cd280ac76b0aaa154c26583ea9fcb006c7f2501387121c743d44ed98a0a3b6466485c0a02314dc29880c30ab62cc4174500f8e6e1ce4618500d988e14742798a58a01713e42f785650a7d4026162881ea00f1db417e500583be2bda801cf9b0af63d2a731c0dd1cc536be08f8dae9fff18b47ff50018fb23eea7ffc62b00f93ff60c582d106b6352413682509e9f0dac7a78e8906853fee16980829ff303cc2c085511a7e322c1da8aec9fef201c7fac83502493fce1ad829b06293b7e39e8ede9cfb15dc73e4ff184020c527f7c3b3076a00727f6c20106153fae29b80fd0a613fa616981ff1dad359e00e842d1acd3b5e1da8ed69fcf0a5c3ab4fe5803200744804fe381f2143c2ac4fe1974e1d527efc47b1ed13f7600e8019003600927edc2c9064630627ecc06b082a14c27ebcb470f293f562c68f6b0a653f4e0f282fc9fa32d245a74fcf929a044a6b3cd670a1a15627e6c42b0aa11976088810b02ae069432e87cc9f970eb43ea4f438c2a3d0a7e4c739056a1d525c4cb890c893f1e2788c5c9f8b1ba437281c9049d3c3e3978f0e966733943e7873b18611e963d28b32970f036417d4b3385f603645be45578aca17e42ab8799170e3c1448a891f163e23945998b8c970f17e41dc83c1170e2e322abc5f9125a249c4988b75163e23947828b8d077a190a2a8c5510aad3f067e085bc9f8714145fb8fc18b7604d4239806a9f7f24b45ef4fbd8ed61bb4489809e9a870e146a14fbb97ea3ec43d487a70bc23b227dcc7fd12713ede0d083b501de064a7dac76b0a0e1424209802503be1a92741c39d0a0614147418a6306ca3ed47db85031f3629843b38b069f6f1ec46b688050f713ed62818f9b0b2629827d9c7ab0f4e3ec638d8ec89d07140c7cd8a610fc6164c2818f9b1d0629827d7c1e50d4d3eb60f286a28493092400d49b3832a0f1a294c52907120e2c4d945298ede0bfc7d6852916961eb27d6c76f01be0bfa7d5c76b0d4e105429387ad1f530e1c1c2806a9f4f1eac3d3838716953e9622e8ac093671dac0358b4b13653e8e3608a389f430e1467a4f9f8fb23c4a7cec3290f093c663f38f1895e319c460d86f115e13e6e28185090a0e00943b586bb0d7a1ad451c89fd14ba2dee0ef8b7a9f330c7c4fe454984ca152212fc26304bd3e5e0a0806b03120e1412083529f2b1cdc39c80189f27034477e4f338d6a1af4501405980b23cca79cc0591e713cee02c8f3a9e8301647a04f1980b23c62789c0591e253cf602c8f3c802701640094ec980b23b2273fc0591cfd3a9e02c8ea6969701645a54ea380b23a8a6edc0591bb52fc602c8bf096ab01645aa4cfd80b233f2665c059199526ae02c89aa99d3016467449a780b2269a00dc0590035006602c8018803b016400e4d6780b2359a67ac05919e92e9e02c8ba68bbb01642ee4d0180b234026a2c0591a89331e02c8cc697eb01645fa4bc180b22f025bec05916f921b602c886c95f3016457c4aed80b22bb2035c05900d52b1602c8ac4956701645594ac780b22b1a77dc4f11df63c1245bc329116d3e4638286e89f1f01642e885cd00d53e363b785070a120bf40ee80409f1703740b081631d9e1dbc2994f7f81ba3dfa08cc80b0232205a6dac3291b693e2634186851209394602c801d1ca1334e02c86270c52334a7c3c0591f0e18b43158018999f17b42f78ccf0fa13e1e02c862d0c56006c6b389049f0b1f3c4f183149f0701640f58b570d4a128479d4f818fd22d0279fc0591e7d3dfe76782fd1efb09dc7bdc16907253de613d827906013dde3208df90f0d3dd602c8ab30dcd3dce2c2854e9cab016400e8e549ee3016476487151a053dbe264850b0b862c742dd8f6d82ba30fa6a4c1911a913dae02c85d70bb601aa7b4c6eb0dca0a7c1274f678d7a27da7b2c0590036006400e88ce9ebf1b947af86e88f931d943e486e49ec71d943e74f6180b21cd44d386e90f9e3d7e344829d049d3c4602c8f110f4d3d760b382fa9eb7016438a8d0317e13d6602c84131c621a843528949094609e40354f57898a0f9c23e4f53804611dc1284f4380b211cc03585cb025e16f24d7c1df135d3cc616c82d711b530fe0c38c3e9e5b19943a486629d971b045074eb3826a0d6273ec42b0a9d39ee35a8a189c830ed41d988529c5f187470fc73b0f99386e159875681ef03dc0414e15831a03026fec1a10cd136962fc890f0aba13c449d8939127e22e45eb8b4711ca311c61d853f0f2a1e6401983fd02a6108c37e87869b0312f46c04d85991a2fb45fc4d6f90f624e43df4b8397062fea6b4c27706a5348665d8a209a1b0324291417b8c161ee40bd854699771c9c50d4cad9ade2fe2655c49508fd31162ae8c449913) (ReplayFast.packedGroup 6 0xd528cfc2bd103d310e2dd8c430b7d46762e78bf51b461e9c5be8cc702b63b647844907803a241a6b5cd450e7235aa8cdc11707a946661af831b0789465e51382bd1425465651582bd142d464e51c85f91479464604b80930c913b561698ed4a31f265c506518d8df61e5260ec5250a3a031c60e517f8e1245fa8c5c689226a462c00d4fdf80461a1c7ef518b8e7242f28c4c68708f6244a8c3cb4f144546162398698a30711cc89dc16700d5385616c913b1c2a00628c0c1350b853ace1658eb300d545fe1bf82b7048a079c13e51799bf219043f984ab115b22b48bc4ce98d120b5c674517d85b244ea63cc39f18f145ee1d583a9227145e655484d9032e19127e1cf8f1f8545b61658f3f22d945de383847309ce103c2e684a4a2eb024c04a83caa2e701245165171803239528b7cec90f59433e86789d10ad627728b6c35506a604d48b4516b8bfa17fc5548c4d0fe545a6122806aa2cf245c5a38c4ca2cb21b47e04b6f855e2dba0f8c26b03e131e66268c789de33bc43cc51638bf228028b0c7e70f5d457e275857d0cc10a1e14386daa2bb1714781515b944615b45125159a2b207b443688bca2b309dc385868103ca3b242398f68a2af2ca434180b0a2ab07b443687aca2a732345125151991a28328a7c8fd1279453638a85c912a5452e0ae85c2a29321f449d83410f6e00c61148030a28f3e3c5fb4e5187620ebc00c8e50a26711fc7aa4d319a622f7a728c3af07623942827d133209d394672886bd1ca9387e3138e1ea28b291420f8a62a287116436d514187560ea400d493585b224d289fcbab03da21b25e8cbd10f6d44be165813d225e2b4a89ec5110b7a16ec09a846f00d544ee09e8ad31d6e0d542e18f8f211e05a424a85eaa2730064728498b8e72262a847c5c7211d35a66b481eea26f21c42ac513588f21cdc372513181ba14da7f1c77d1fc644c20dbc1cf057e07dc0db513388ea021a88bc475003931b60348c6ca227445c2b59112a2631d948948558a25f170c24a8f3f225b1fbc1ac829d04a144ae13b8394a2531a0c3428040a24f144400e813b0b85449639e87d2a2470dd450e5121951a43dc518511f97be286a88ec73515452b961c28ae49c371cf470d511b8efa324288cc6210c4a0072736c7771cd942ce313910b003925be4b790b2a22f28dc2b78a4ca1d343a43da5111a222290288ac201054d444e2b68a3ca223294452f90471c0d443e15b806aa21b13042678756a2171dcc3ee8ce49a2f0b5c68b510982ca0302881c2d72205441e3938a04a20b16ec2de8493026a01aa6cfcd9f1415440e126835aa203105483a502d8c2640b287fc735203543f651686b913ed26260468988a1f7141485b8ed91992414e0459036983f0b241938c1f0ee206fc4914dbd9b7a28e48298a48a1f32c946234c8794ee290c546903514c240946438b8c8a7b13c429e851ca1ef2d3c5f68c8ca1eb1e641b28bdf141943ce1b28375141943c60778c30a1df427451550ed873a288a875c58d1e9543a63dc87272135439e03e8c3106154396265842ea1c702e40205025a04a2a32706ce0d14ad425664690951455438606d8fd4a1bf28ac2fc8a26a1bb0c6c51050db9eca265c7f250d985920c8c17c43478b7a17043138cc882ef0d1c1a08177024d435e3ed8a26a1ab0064099823f00d5434e3b7876704060c52868ca49149a25ec51b50cf99be2772058c0b100814336372829f0dd5017e00c801b00bd08fe3a0823f0dcd432e09c80829ff70b547fd50c98d6a2a02753cea704020ca418650c78faa430c2dd50c583ce0be2861c4c91991430613682fea17f0dac1a350bd8d12092437350b5825e04e485a806aa1770c5485cc0eb008142de2dd90ab0b8142d61b38082a16740dc17f50b194c62ff452250af864a0c32856ca5f14ea426c5c650ab831640da753c0191d4e01f418a50a98efa1552853c77d1fe14296511856f1455428e18681b9124541662df866302fe4162850c39d145910666378419093e16ea84fc39d146542763938c8ca1370e745175099803204fa676d07f0f322fec6764b0385a22c0a84bc56b140141e60c890789c0b381452e500f9862403c23c86e89aaf189c39f8d56a0eb0b2c83a478d804641dc3c68191003942566158a269d130d9474487daa12728c43ed8a1ca0ef144483b50918ef6324283bc02108f641da847c5cb00d5423652a84f114c5422e5288c6714ad422619282f8a10f059c0b482fea10b0c8c60f5083864a307a840c18d0312020c16a80c09d133a241a0507f969e28b27f3c2a51fcd41f616982d5010d41ee53c856514c541de83b85c2a0f3022c0c48cc90b8541de0ae8189027d41d679f82fe9ac3144c6b08018a0e70a946b58f5ea0e32b4c82e85baa0df00642638f558a263d52836c6bb148d31661678c589e9f0af47a7506b8ace158451b506989260f8420b50679462287415e834287ab0af41ea4d9b94a628c45428a61143a0af427886771b36319a832ca57146a2a245328a21151a0af4831c31b20c319dc77d4115821a0c1408a505f809228d258bcb1712b1417666483e1010d416e2ba80f8a0b314142df90370a6503e63be8553191e30c407c842d0089415e3938a86a0ab0cbc17d50538ad2296a828c0410029413e31385bb209b14442898086a06f02cc81b504b9506412635b8a46a08f)) (q (ReplayFast.packedGroup 6 0x498e3b5851115ed02e605c81eb00291e863d08d4d1d914986262845488971f8c665871524ae1e9c341886d04ee09cc354844b0eb5083e107925f8fc62faa92ec27324b71d6c6ad84eca4b30ba48cf886aa4af47ec38a8bf0960f20d4093457f8afe2c1a658c6bf1489083e658820ea4ab07ac86c4c2389fa308a929c68119213cf60f28f3ca493127c350469b8d362912714d2491c5149462cc8d9e9c130e741b2888b125a24ec1e28bf90f6e0aa43778e08841f083c927c7e917d538a634087030d421a8c8348e289b3f0cd43c84b0f8e321a82107c20f14f22c3c5318a8f14aa1574278909f17ba316c5224b0f841e2bac3ee873b2385083e107876318b636f45878f691b3e28ac5138a350bf2483c58891c69b3f2c3c62d820f1ed21d8c19382c9245a367c5328a9721ed367e6de8d9f0ed61a0c3428f5d24a21e649278908a4a324b471f88b915b2311c61d904502b60fc40618f7900d5367e2788dbd1f0630b49078d9e9ed31a0438186a10d4641a40f681e51ed1493e1ae80cf05f5083e62d8763249a083c587524d9b7a28ac5138a3521ea17e44968bd7238d083e6de820f2459492e53d920f14ea2cbe4858938841f43d44938b1f041e19b4340920f1c1a467c510420fa1ea249c58f8b2f1426299415e839d21ee483c74487250e06083a597d0f5124e2c7c49688b909e2311c1f886a10e06483c5448b2f144148b69168a4ca4931a0438186a10d4641a40f481df1ed12d663b987dd16b1491e33b895aa48b41a4921d0cd01361baa920c7dd19b13d767ae85bca47f166c6614e3f925a249c58f920f1c1a38fc5444cb9997243d291ec771037a1a8a91dc3351a4948e62cd8cbea41b1074269844c961f0cb490687e9161d3d762e18c6d092a3dec7ae85ea99a33494668520da41a1d8e3ee8762a46f0ed47ee520d865a4832918c83d1f7d0f6e1ed8fbea41b1ddc3c7920d14e6166c35b8a3ca41b2f84918920d146629545408a8f14c640a450f866f246b13c4919c9971b5a24e2918cbe124612b5656a8a80a463167c9068a3312fa26e44f68a5515022a3c5319029213e19bc2ae84f1132e24ec49c893f11722f5c41e886711ca363c02e853f05860b146fc80e30842108c5a88b090fee1fd4150883b10160edc054836102d60d141158816a41b1ddc3c7859b2096484c9064ad985761d8456c82faa45f26dc29f522b942648ac50f522da45a289290ac3330091484e90986b7242948b652a8a57149248ae2fc8e18a41b483451644a38946126c3ad52298f22166c47b5227a05242c2912cccb23f63b22593cb270a39488e35c8a00a4431f8c809886d1f653ec67d887aa960b0744582521f8032235290ec6b7144518ce34286329ef307b48038f790d4d486e0418087010a30e27a1c0411611310e033806908e6171c7a18c42a39f00648e752198eee307a90bc1b9008548568118e18a427464c70c4bdd883e2f72906ca27144a288c9068a2aa4231afc5004e819d0227f2905c50b2416154a60fc32712d60b2460f8771002a1a1c058520fa15a1c9c84a520d8bf2243a905c54f10e23db254bca9714c948265208727148d481e62f8a82a40b29443938a56a407022c03385c708d6310a900ca4523ff1afc50451fd946e1afc4fd4cfd8a0a173c67e51fb8e3e174c3d351f995be44e28f2d1e50fa53db62dd8f6d0b8538067008a6083c71c840f186a6a3ef132423f4ca9995241f4033847ea10b07ac84251f58ef60ecc3ea51f38116008423a813f0b8547c645e85bd04ee47be0ad806aa3db214c6098f64960b0f141e3828102da2c128f5c86d0f4647a60f390d8a3cf1aec51151e58b8a2fda6afc73f1abd3d0e8478f430b75478e0d186629edf13347b750d584d62af285ed0bd21aa02126d9c5d11f1e3a8c6d9826b0dcd244e23c8912a3871dec3e882a523852b16562826d07254076239901c9cfb1de473e51e180ce128c62151df8ef647443e7517d8762020c89ac51322f938f634091348f931cd43818e3d0f921d4284cc17f02ae42628eec46b00d5476e39a870323b12fde5fb8f09031240da8ecc68120761b9c04d86a6a29711e48e9914b156146ae23c91aaa3771c148dd51d7853a3e442d98da2a3ab1f6439a870523761f328e9cd45226947463bd83b50766387c89c4d0f8ef2343a599c2d116653e1652a856114c52cce1d6877b16663e128e7c01b003a23528e5d1cb147d3f2e3bd8fcaa39b1dec56f51cb949e381c52e51c9855246628e3ca27144640c45fe4c39a132007461c51c587661f3a8e1c3b513e547061d78ce901092fa63bd8be89cab245c5a38bf9122e2d1c5578a0c80c700640318e54a37f14142de90370a6d3d8600c801d12111f263e4862709d938f603380691ec11f2639a87cd0fa61d943e491351c7946ee8dd886d186546f67038a54a377019439a87651eea09b461a51b98ed20bea87fc77b0f9e387c81c4f61a1fe3d8403551b794c62d3c513490992122d3c46751b5876240fc00e91b3803224328c3d187148946c607680409ec31d942398f60a35f2d3c5154efd81b63bf26bdc7611af52b1e56387aa9ae736b46b951ad827a021a77ec5051df945261ce835f057a45228d5c9131f8546a60af816105f5469e66387a6a34b13dc0644f4b8b223d2a804cdf320122afa8c2c7072309462e6a2918aa3470b5c1ac51a1853a) (q (ReplayFast.packedGroup 6 0x1246968ccca38347042258cbea383293c91c8ccca2971f8c66c50d785b6435c87f8c5b249943fe3b986270c521f747b2873d2389435e2f690d721fe452c8d9ce1914c943fe2f68e1914ad435e8e086270c5243fc3ee87730f922a6c27890d714ba24b435b886f1472246c6968e80a1ff1f743b9873521fe1f3a3e4cdb10f9143fe39a8be921fe3fbc8d951c18ec60af471f82db21e9452e2788a9a9ab313ec2108c5c867309dc3544031867200c41078d59229a29fa6acc3390062083c2e487e70d6e290c423c4eb0b2e1982018c20f229619dc542866f14fe19b45458a3106721c0c8e08a8d073a43dc0188e8885db165c2758d5883b7201c4058abf108e031417482ed0632076a8e0c7030fc21cd43e987510dca47642759068a297083c5188a8b057a298452984f1103e249c5a74e098ef647443e8439b87360f5219cc20f1c1219dc542866f14620b6c2cf833910be452c3d8879324dd45e6063851e9c13083c5308a5309e228c454d820f05b63824545514b9516499c53f4e098b3e083c5188e0910bd43c601e90f098cb13cc6324f7780523dda404c72f1011270e2b289c2828b007c0a247c3803e1f0a7fec1911ff932a67fd8ca8a2931c14619512d89e616b2603c779180d43ee3f390130bba3eca878ccdf22f131960148c6486d312ec1b4463f812618fa7bbccdf1eed3b9e66f8ee69f2f007402f4e15827a3852771c0951dc5275e01e89d697bb158c5ee4e89857a3a220a2cf9702892f662118bd88f870b543e150bf859644b207cc50301f1416e281905aa0b3171482c4ffd81123ff2654c2d1195136ce3408db2a0ef189c8a5506f8a5e43ea3c6c6870f193ed62818fb49dfb174477e4d6b80ca35aa703c55f1c0d41963a091c0836f19ec0db4fe38ed63f8a831c2bd217d40568378ad2a00741dc59a4fb78c3e3eda6b3c7791acd3e4e2848f929ff31d9480a4fe98ef63fa276bc7791dad3f4e29d90029ea718647fc49af8d0a26ba6dac77d1b693a862b18ea0810314240404b8589d62e124d5c6891355078e34281e29e630b347e94f1b811a3d4a780c4871e012dc61658f3092e70f844b9405984f6016254dc2bd12b61f6a4e1c39b032e2dc2408c093012a0f3231fc1970c7e48ba2fdc5fb06df065c3214339841e0dbc19c8705102228c45128a2b144e28345858917164a1ad451686811385227e1cf8f1a9023083c1b7833923aa1c14549859f10be0124408889f14b6285c8ca8a7b06361e0c77d8b750cda452244fca9b0d6a2864340889f0d42077c0f484070822236c436851323e12a6e2cf831b1c22245c48a892116ea2e044338b1f1006304c0e68a9b113e368418d8dff06be0af41ce8997191a3bec5b5917513420da26d0c6b515052a6e33691490cde1a8c5414811949a29245088a5710222c2a42fca9312f226d45298a7714c22874546902509e20af41af839d132e24ec49c893f17ae20f443388e5067e19e433d90671bf202a47158da086730dbc1078339146228945158a27145e28345858917122a2c9458f84b1146a1f6435a8a2d0e2a332c3d3886d19de09dc2ce44b18bf2346a19cc36f041e2a6c831820f1526167c25889551322286c509867709e23bb451080491a420e742fc8207191a360c49d893912820b0c1628bd711f2200c19f853f084610843f88011105e217c45480e5182e01d40cb822f06720ac41e44eeda39a1dec7208f2289633bb41078a9306361e0c48b891517022c7c60984b1073a319c85644b1839a083c3c18917057a419452f8a650cee1f6443d91cd09de1ad452e871524ae1aa43b286830d0a1f3479184b10049419615e8efb20ca19b46b887d924ad3bb61078a61143a2a1427882bd0cee21ec49c8e09213a2a32704c20f1b371f643bd91d11e452a6e1b7820f14a629345248a1120662c2c15e8917122a21ec58f8a9b14ae0e748454a9b94922c2c48b8b811826073427787d9239a1ad452787151eb61aa43b286830d0a1f34791890d09631cf483c801886df083c935836f24de1ec43f59269096229dc53c8a1706362a6c5ba8e0889630e746cd8a8b14c6287c2588b0a9b371ec487a922b1c3224b48128b75063638421b7c20f24d649b4878836f241e24e45a391b709e2366c8ca924a9b370e747768d9b0aae287a937c20f152649a49378a7714f2285c18d8c21153538f63818e3ca4df49bc50e8a210e6a1ad450c87031c7a1dec72087d4a4df49bc18d87831bb2245c5c08c13039a1ad45e28a80a4df0af45308a8b09e21f6c65c892d07e23804336866f1bc629fa934ca5314aa29345249269142149b6107906521e249ae5188a331456289c506926997be2d265a48b0aa1e3083c549836f21e2418e53b8a5b14ea285c8ca9062a48f256c87a50f19dda287450f8a1b142619dc27890f5197224b41f888b917ae2dd441e8ef71c220aec06183171aea1dec0239061076a390439d84e10cbb114420e84c50a86038c085865d034a058c2df50618ef61f54187873d0e7643c2776c2bd1dda0c6c6ec8a6320c22a1a776c2bd14c22a2c54284f1248e1f6a1b7ca9314a629544b089d1149a29245088a5106362c2c7768365057a245c37b86f9168e2e04485836f05d213f472752678d021c2c922c6a1248a1a8a932c6810e164564351462f873a323431783d4a4c71dbc289851124c6485c0ef80410621) (ReplayFast.packedGroup 6 0x40a4531890f0d3531266248cd194ba1ddc1968cd09893378c1158dd509e218fc53990230aba2f7c496893111722f5c4728cef239614fc32083f10b36483231fc63f189138a63dc87b5072e1c946744c498eee13c45ef892d11720cb46928dbd189228f231fc5f90aba13c45ef892d124e24c445c8bd71d622c7c47288dd1c16227c320863f0c85378e1158dd50efe00c45248a4d149e321c3bb82d118aa3ee45c68c2b072e1c9489a8ce9121931563438c549bab2a0c52b8bdf125a22e481383fb1b77316c523422b8efe00c43b9910b0fba387c11585ed0c5242cc00c8ad500363f7446a890f2472435a115c7dd221636a41d88853045627ca643ca4d240a29441ba8c2b18372fb460d4bbd88f246048e94b7393e6006456a807d1862007400d89071fba0c5446a8027110a36945de49d7811204ec2de85c3092a359463685eb06b2059c70a83cf08fe008c12843cf88f60934041422b8fba442c6d48be7207e0ec46b8801915aa00747ee802f11aa23d427886f1190103f662d8a0e81532c945a38b7319dd00c607e8a77006228745188a6114a60f3c81280a90cde19dc0518a7f150a499454540a9943a2984546902514a613c4549839d190e265c49c893b17ae14fc1648a77067e038c49f88e51bf2250440188b90b3e040454580a90e2a08ac4eb87650d0a0c9400a49d78e2a1a8c7b89154845748948f581eb0f421eb2054c42110ce294c27889b513d225e453f8d8f10f60b141618abf0fea201c41c836101520d1412c822b0792065c4db43cf81fa29dc0188a1d1462298452989d70cda19bc33b8a7f150a4994545877b189e42445a78511125a241445c81e5079d275e07e8031143a275c5458b8b8fb2404c4368fb11865275e01880fd14a628c45498a6109e229dc50e89b512f21e4c0808b4f0bda17dc49688b91c0233bc61d82c505860fc406189d714fe0c9465c8b8a999b37545034cb98d02378a5c5c2bb15b23cf47bc904507263dec0ad8f5d209a0fb24ebcb4f1262239449688b9124e363c1fd83f72012208445584d90c920664064485f8dce026c35143dd8d7e28da107c4ab1eed03f610780310cde19dc07e8a0d145a28bc3bb83271a4a3da2051c55d0cf619e4337875d06ca1e64496893111722f5c4728cef16a630ec7038e731c0619040518ef31b6d083e107803101fa0f7450647e59b760cfa1eec327144e2894515855d2062488451990ff131228d46788b5101c61f9419f40fd806203f41ee47e5918616c65928b4710f62f6c56c41018aba13c45a7892d126222e45eb883d11ca2d4c6778c3b1ce60f4416282c30b6103f610787e501fa48843f191c081fb262467885ed10be2d4407180fd14c629e4547909f0202017207ecb5101c639b43bb8327236613c46928dbd0a82230c5a391870d6e1e3c65c8f3d01fa4214102485f944248ac50b47e5841e18a43138b590fc91fee3b983b322951f963b988531c82452a1eec03114220f74910922c8f133f6c90c43dd8ee61f7461e923923f900c61ee80310f12184c5188a5314c213c42f687e50cde29fc8a68a8d1c322a2a3f2d23315191e261ee87890cee2a143378a7f0cda28c45298a61006217b416d859f10be334c3f2870b047e21b48a447e594ee28c44eb8a8a8f930ca47f6478987ba294c5308a310062167c16d885f09e22a6c5458cd30e7a1f648ef4469a3ae3b7a1eec0310bda1e2430a86110c260f743e48f650cde19dc5168a2f144a0b6c23487fa8f931f242e487e50896368c6b847c98bda184c3e482db0cde19dc3dd87fb8ff63334714909b14be2e2c5204ccda142297451f8b8b8f722c4470347fb950638a454447bb8b2a1e463f48b8a88d31c0c8b943dd80621e2430986110c2a17b43dd8a2720623d9451a8a2505b6167c1ee85c90fca1e9c3d5827b071a05842348a2308961adc51644698fca3af21eec27f139225644ca87911446107c2af8e071f8e2f644618bd7057e0b04592893b07f21ee468d83a10ff62aa445487f108d20fcc1ee47918b2a28cc3f491730dde1e445578927163e43a4195870321f91eee01887890c2617b466687e50b921eac16d87a704f60e340b082bd08961c1471f8ebd0f7628e435b8a5c8f7713c4421887b10ae24e47038a4724121eea75ec5951d7938fe52786b91e9227ea666c0310f12185430886130bda1f246668a651c32298a666c4f1057a3334421881f10f6215c49389391c0e2fe486d86ef1c7e45ce3f4895189d6254271fc997148d36c615a87528f93295c70c8a548f1300c43c486770cde0b6c3e48a2d145e316c71447c98f9219dc337875f05b636c422587e31e9245ca6d8c2db0092349c65c8e291c7e36263ed8a8699732a049098a8293af1d7416d855d21ea32e46c4892d005a22e45eb89d70a7d1f2631486270fba1dcc33b866f0f921cf48a582971b6212763ac849d0ea51f263ee87730032007400d88f50f9223528e0cf4900912b5600c801d15a9452e3ee873d0f9d349e2cd804719d618dc0c781851a4d435e00c801d0036239a56ac01b12191e2601890d70f1228cc3f1844b145a371490e478980621e2486b85ed15aa497c666ca63246a2a3a56ac03121ae1dcc3ee8ad5089632fc3c5859b066a480256ac03121ae1dcc91c8ad5229623da3c4d0d714aa112c8e08ccc88971f8c225878924ad33363f182db149e)))) (q (q (ReplayFast.packedGroup 6 0x239419f853f1bf202ac210880b100e20641c881b3182d18fe2788d7114e62a0c540920715d630aa058cb590efe00c401282cb120202c43b9869b0c7e1f745f3873518aa387c40a85ed0c522f8c00c890f2472239a480c2cb0d1209346a690190e6e006c09d8359230a3cfa058c02516b2340c3b2876b0162307a3c4c2b90ea902c6681802516b21a1c3b5876524421dfc01882cb120202c41d4878881632dcc7ca83310d0e0b2c00c901508f22c24815900700b202c4374834b16a12c265b98019027a1dac23c85c309823e5419886870596312449a82fb0dbe02c43aa8213161131265b98019027a11e42e184c1202a3e5416582f700b2030480787550696084c7364b73875603d45a8490198922404042808316e5340e012877f00620b2c6814bd589e22f526a6c739049640624c4c69b003640fc4c44d27a03a01aa681c777189e31540218f4296b300945ac87d699a318a48be4c418dde1672601c7171a052dc603281ed15f1253e79f806b026a42fa3ebc0250fae253a575c5b11271253e3bf894f0061275e7a087171a99253e1938f3d13ae1a0c3b587770596253c0f58c410029253e5758717064e3cf484186a9019e127c4a7907093af1ddc19382cb13ae2c0c62780150a2201023ebc77f0062009416587d695d70ccc4b249d786623e0a4b2c2cb1e7e3d0417d81ed01b201aa3ebc681064e1ddc6278c550e063cf45ab905088971a04385913f0d4500963bf803108960094115c77322161f7470f8de31fb900962258a1304561dfc0188a651ef200943928a9719721c0c6a58aa318b6105a012ca631492296c5ef892d1172249c58f89a113aa25943da87b70bda17fc2fe8397073e44d4554877705a21f5c62d832d1c1628e41879129160613bc288851d004a0fcc0d387f08faf316c6de444b84561dfc01887d70e4a112c5b889d714f61dcc88587dd15d6387c314890693af1c943938e2514ea1c0c71e86a313161b94373890704d604ec1e7901b0a260b644eb8d49031e44225b8c77f00621f5c3928c0316e1256e4ad879898071dcc57586270c52442c5e4c07d18620b446014b7199a21dfc018822b0fae112c5e48b71144227c44de855d09e23af4496893111722f5c4728cef1c1612e42fd83f1197236ec544841f0e5632f42a14b718e4a1cc43998cdf19761a043818e3d1972262c37286e710a62a8c1e78b710a261ddc5e54cdf8bf215742788bdf125a24c445c8bd711ca382c739833f0bf6337c65e4bc98efe00c411587d708961c9454790571a961a0465c87031c7a262c3518aa30dca1b9c4f9841712220f3c28982d91a4e275a3ebcbc9125a08ac3eb8a1708962f7c53c4acf9d6e09423ebc77f00623b1c71f877f006208ac76387d7159e2f244968bdf1b913b1e5678bc912763da46158ec69d7b2f7c5474acf979224ec3bf8031159e38fc6158a20959f08ac5e4892d11c6334475e8f5d089613c47e3897b159e3ec27e3cbdf20513ec62ae8cef087a190275ecbc9125a08ac3bf80311d7a3da65e4893b1ed13de6225822a9ed330ac6dd4ebd8ee61f5c91d8bdf148931864728032988303ac8944bc997ae22e466884f104561dfc0188c611882285c510855d08960cfc50f80e3185630ec61680c30ed61db434186851792236a620cc6118823da41158ebd19a13da67b48a010d7e316c51e4f6986ea1e644938b1f18563c4e50586bf1b7531066308cd104561dfc0188c411d7b3af42258a789d7b13c42ae8f12988323c45eb84f11d7a1ddc195878f0ab6166c51e9263083e2c0c2a1866d18813af645c8cef07e23af465c855d06ea23c45eb84f10f32249c58f8c2b148e2a2420f86770a86310635980e303ea3102630ccd104561dfc01887731eba318488587dd1c3e378c4834dc994121afc91c8a4498c322e471f84f119de0fc43b98cbf0fba387c3c58dc90cda1dac3b686830d0a20f4630802e9c7f1dcc71f4f5d8ee64902789c44b17ae3c4a630c13d18c1372635286a11b9224445d3903f05ae04d41ad4f1398b6489a75ed23b0b3634b4023876508ae1d243504e3fa2161f7470f88531bc718a46eac3b10fa13346115877f19a200c2665cb47155d1f5e3eb8ccb23f63ea26d4c55b17453346508863f19a21c9490286810e0638f44c586e50dce2b541e7851316053346526844b14aa18fc52b8fb9185518fe3b9910b0fba387c31f8ad50c5236a2323c1970c8d31063bb82d11881321e1d889888d371a6c16c813d194d262609d910313112f8e1d7903f0762007490f4989811218a48be87e388f6449a34dc74104964194343847b0dd918fe1d791b484571dfc018822b0fc63c4c2e985d51f522df43d4422b8efe00c411589890c7e27144aa8a131422285c50c8a1f144236945c68c2b072e32ec3bb82d108f231247aa813d1aca0d5231fc22b0d3633441158dd513122f8c278863f14e6408c2ae8bdf125a22e45eb8cef239614fc1f884e10b3610742264c4988f21cdc62a8af5010d2f8e1158dd513121dfc0188a4d149e321c23c87370eee0b4457a8c55010e3d5409e8d6517be0d54493839717c52626115877f0062312431b89890316063c0c88c098eee0b441878c0906293126115877f006231244e289551426284450b8a19143e28846d28b8d18560e5c3928cbb0eee0b4489a8ce918aa236a624c22b18921a6e5408a550eee) (q (ReplayFast.packedGroup 6 0x1dce08387d919f9027604e8779020e1dcc72ac57b2415153e1d6854e99531de468787450fa1027665481070ee6412c81a809d0b9e3e3c72a8ed9125a2dd47844f7f856e079c1134f098f060c5c7bf876d16e23e2276cc5cd1f1e17442828ced0f322dc40f686850d060d7462c921a9cab02742e79040995302742e78773209640d446dd04121ea24b45ba87830d760c6c5074773813a3e3c1d681070a9f1dec1688fcb1d6e1cf439d813b17910276083854f0ee6141408385bb11b641bc637809d21221a74841421f8eca1da45b8914b00d60ae409987550d3e25ba04ed04b0ee6236c28281070b7631bc66484bd09260f848619133206a16f408b877b218e0e5c654821f0ee2413c04e81330eaa01ac15b8d750f06245c5a3886721ea449c50f48db8ee6236c7c447738a0a041c2de85bb026a1dcc6a6c50518de41c48828ba709ad1dce28281070b761dcc2de813b026a2b4c72a8d4d1ef244f272ac505020e16f409d8fcb0e76453271fcb4b00d61eb413b86a28a9f1de42bd854e8ee744cc28281070b76023466480890b7a44c48df873d011a0ebc09a8e3f0faa1da41a98773072a358c137c2b32231041e3098627020e17342768f8f0ba2412c314826f2272290c39e82b30eaa2e9c3e3426f8c26189c08385cd09da3e3c2e8913f0e7a0acc24e87550f8a2e9c13782a704023cca083c6130c52189c8258505020e44e45ae8ea71db2103420a84ed1e122e9c0998905043f1dec87e4107a096041c89986230c2640d42828f8911b641bc76c840d082a18a4313913d0c26189c2768f090dde2e9c34f8133010a087c0ad82cd05fd087e8208e550f060c5c6ba81fd056a087a784c73d0ea21d543e082b300d604cc7ca923d0109236e28291311e1242dc06d80d11a9a1a0c34288cf2022236a7c4c6b5068f1aec51f4107a096041c5ae86292096189c08391390a0a0d1c58d8ea71b2e10347aa80849d4f3c2406d80d1174e3e243504b5d8f8e290a473c6b714851f1e35b8a7e820f041c47383478f8e1f043b487650c26189c2828bf30ea21c5c5d3813516ba0d1a473c6270c26041c3e087c7093a18a447b82b52279041e28281071b2e3d54753840d1636239a753c6290c4e0eb41688ea711ed239e35d88e6a29b1cf47cb4b5d8c4e04d40b285c1183243c423f41078a0a3c242988feb020e2d7213cc2b7044e09e43aa503f85ae006c123903f06a5452e1978f82a2930ecc3e4513f8c52189c89e5011857a0d7c18d9010a27b1aec86b51358a0a16ec0468089199246fa899c7d92339449e1ea8a32a23313b43aa510b950a29fc3788a8a8d871b0436189f8a21306641e350ff859641d41bf826b06b143f61698ae0a1e3189c314801ca1cf1414313873f08f246ac2e186872359436e00c801d007d42fe0d2815f02c614ca859c6811eb141960688534a0af164c5a250518d7e288a825c593197d0d1e28283471e1133462e185bb02ba47ca575c13b076218a4044808b19a22b3c28882cb0b7a0fb46368aeaa08b46a40d2503d9ac63594899502b90da3592813c08901060b645674805900a1ed2567cacf06b5408e12287090dcd0fb66b283ed1ac7019c6b1501d84820d6280cc6d7229e1eda80ac01d00363152807ca4f14ba2a0c8118e66869f170c09e834f1ef21dc2804c4c508993fb63b289c69f8f19dc36c4fb188de12927cac6830d0a02127bcc6830d0a021a5d4c2d917513da63dc8bed0f2d3d0e139875a9e830ae4134827306a53c7e3b38f390b793b1e381868113153af615b8d5a9c7f2b4c123823d227a0212712c7e924a1009692780249b771a041228ea30dd536768348d4d961e1a8424b806a9a07423c7e04cab80c20f1a560c7e3027644d488180828fc7022404587e293cb25d44d889e5158132264b889ad13c22b0262ac04500821562624c2d11cbd2c161ea8b05068130f61db90e6983f0ad4100822496371a1458d4c19a3420d625f3c68708f6446439c8f1e97c71d6c3a8829905712dce341868512192d663788a1a96772e9c3504b098a320ba2012ce6900492bae12883569397170c65585bc90330e5c63347d785a20ea460c454f8a16153c43885ba8ee709ec1ca463f81e62cea021c04100860c4219ac33517c108ae20586a08163367468d40258efe00c4058822b016200943eb8a5d0d6e272c51c433183d640aa058cb59066240f41988b590efe00c4058877322161f7470f8de3239e1ae48b840b1804a4884058833116b21dfc01882cb066e0c9c31f859f244618fc2788d7105b6157440c8aeb19121e542d8892d118622e47398b5319de30ec1fb80c3014e248c0d382c68c7f29cc2ae863e86632d64012922101622c241988a4d149e295c9028a5114aa17e45c14b5187ca1a5a584c7730fba30f2198c02516b202c491083311e921f743bb8b230ab618fc58486b71a4a28f2584c59f0efe00c419b802516b202c491083311e921f743bb8b230ab620642788d7105b62bac2d88939161234948254b09984e1abc6154aeb89e225f4547902913722a1c82b8d83096224ec49c8bd711f20cfc29f86d9015610840d982c6903318fc40c8a750de229e240cc63f09e235c416d881913261bc437d86fd0bf225d44f285b1121e369446188e1113e43c429f481989e225f4547902913da2a1c82b8bd90f6a360c37a86f3127624e449f8bd711f2) (ReplayFast.packedGroup 6 0x27cc86d8f65008a2d3c58e892d128a2dd43c18317063e3dfc8b8408181723e3c08a87350ba235141b3918900be02748bb8221010642d404083b50fa902063b480e90101088608a904b013a017c3a380b9044244cc39a8f8f0ba235143328367231214143bd913900323154492466589c211e4332492590a6241c7b08b491fb916e61148e8884433e3c39a85d11a8a0d9c899904b17922fdc64382450eca1db403e90db0dd21f542dc8e5106b20adc8958220817302742828f4b0a0a0454558874700be1cd472c88531862358459a801b008a2c747ee913313e6241c82591390b7a045c585891710ce153c7b28bbb072e02e22a7c11500be153c7e1474780be04542d9c73523e9087e35a8a2c80c70aa41e6405f822a017c10f8f8f0b6635aa02fc09d00c61014209904b0c52189c02f8cd28d171d2c14986e6843f027403184050c5204547c98efd23160212031c6290c4e412c08a87350d16087c2e88f8f124a36cc2d98d45231235ac3748cd300fa436c04d82690442018a345c6290c4e027408a91330d36262472a90f11fe1113e35a9138822b027422784130d16412c282874720de0454861873d0e76170c7b69099202214b6023897e822b113c587852d0ba21d1c837809d08261a2c82585050ef61f5483c81a520120452587c09d0d16141422785bb1992138426284132096164480484548e8f113c34585050e8e430c67e85ba8e8f1a2c7e5444f843e17347c785d1089e1a2c04e85050e8e2e9c26b8b0f1a9a1a0c90d4747813a164410f85cd0ba2113c784868b209614143bd8ded208230e41da87d50fa21d1c7539010a083138422b9009808e404259bcb370b853e5e12881f2889f1a2c04e8f090b2233f428285bb0b7a2b4c09d91171f2e006c23f804521b6139c2274f9789c24022784c68b1d571cf48fa4c4f8b223aaa345cf09003e00847cb809d08261a2c627503f808e08827cbcf09013a14146a64f3583da1aa2784c6290c4e02748258f3508263c247cb8cd2854f080c153502d8ef60ecc10182d306293c2679a809d08263c22808cf331b193cd63148627013a3cd4878801b1fe3011486d859108a53cd604e85051e6a3e542c88f589e6b0274784d04b1e1229fc35c8c1f140d3c267998c1f8652011c60f4ed9856a4452753c0471d7d249631486270d12006c3a08924989f1dec6274e559792321c00c4d4d8b224192668c08b08f231da10fc21f0139310e1d98ff0966f13141f389ca827f019c2378083027d260e0f28f348e271af48b844199e7e40fa137c48b0c8108fe519919f143d087e2828982813b09bc04e87350e2608fc10f904b0a0a171459b8c430fc22ac459a8e590f9a479489c876508321c0c85e426f813a1cd4389826f0d021c0c71e8bf30dce1a8c3aa8293013509be825823f013a087c8ea8a8b0e6a1c4c518850514fe09bc0458e5919a217447c785cd143a424c6a284ed125a1d5443782b7133f246c503426fa09608fc04e821f23aa2a2c39a8713146214146a685d11f1e17346a2826f08f241dc4cf86e90eca28741148171072e3a22137c26f2271353604e821f1caa1c4e11f821f013a412c7e1869b17921c4c42fcc87227108fe10f809d0a0a08fc2e28b3715622cd42dd84730e6a1f8472c87cd0eca2fdc72a8703217a217a5fbd0231f8508fe10f809d0e6a35345fb8cd1047e1a043818e3d19722dc46a586a30dce44748a390bd01353346282808b1cb217447c785cd1a8a0d9c276875504d209cc1388abd18b2020a11fcbf71a9a027439a821f1caa17447c78d45047e267e1b38505011a11e466880870dd2267c06b809b218108fe04e821f1a9a39542e88d451f1e08fc7cb4e59966a16ec2de8473025e351485a4bf7813a1cd46a68f890d021c0c71e8bf30d461b9c3aa809b056a244211fc09d0e6a087c5fb87d50eca08fa72ac505166a10648df4bf78a0a400c14b841917ee17442e68d452231356615b87549a9b412c04e821f0e6a3f0c5e480690e12408c27687550eca0adc72887d497931cfc23c8af521cd1c4e2e78713070a1eb233cc6791ab1087e825809d0c4e184c39a821f19a6290c35f86b7140e29fc15a86810e062fcc3aa421f813a087c3e3cf890d761af4340870316ae27e23b9c77b1791087e04e86132266188c10f86bb147228f45078b0b122e2d1c8c346658dd209a43aa421f8c52189c34d913c820f0c9418740b98ef61f5204ec21f0a0a041c04e85c50b762cdc3f080b909c633248f2873d21321634332421f820e027459b813b0a0a17142dd87e1017213a4271847f222e0ebc89240b98b8a1634816409d813a1de408387c71ca90276825809d14861f1c3b980b90ba23e3c5ae8ba716e207b4354876d20de0bf435f821e8c671afc503421f865e281a05cc1070a0a16ec2de9131226a41bc2498c6f1992430c04584bd043e18cc82e832521060b2405c4773a09602743e3877314c240d45428a8b0cee290c0838505071e39642e88f8f1a9a045c2e186b714fe2e9c26b86bf140e0adc0f486a904fa332404682549cb3412c04e87c70ee62a2c5309035150a19dc52181070a0a16f408b8d4d9462287415e836514ee27a44da89792126491c493893109f613f443c88e520c6419c2fd8233046a1fc472c47c7820e1f1c67ec54f1f1d1f1e04e904b1486041c28285bb0b7a04d46a68ea70f8d))) (q (ReplayFast.packedGroup 6 0x1aa562d0910d4a0794826446985920c8c7c190850ed611a255ac9b912fa27b477b8c470bf6030c55a8a81210a373255ac3f700221fc44548aa91e0208cc3958ae8938703a453c8a630ef610e44f983b513862c2c0838a1e938710e4074897f14c6236c3bd89f3076a13c4083823e92ff03a446d805f152629544bf8a2493130c6c18f8a11128b27ec164894492ff303c5a78a11125a0b245ba87830d6a0c7c52789fb128b07ac8a59083019e2dca46dc05f01d210e404e8fcb075a0b4439d877315d604ec3a3835b07da0e040dd81c103922be43c283231e651da60f586a88e8f04ec1d8835481d302746cd877b087202743a380e91e462b7c91b47478ef63c8c56f83b520723fbc00c88f481d302743bd8adf0cee017c04e84390e8e13c43bd876911b62e2c7768f23076a3d940748b0a91b71dec48383b51e451da63bd83ad1e451d1e3bd8f2315be0ed456a474184d6094234dcde323f117de21185f6822b01f408a4107859203bc0834173807a00e40b989a08bef17dc73340b99fba006400e801b1eca473c42984f1017223d2313ca4307f629fa311ca250ad628aa2a7c4291ee511a681b85bc88730274755422195f207a40354115859242ba04ec05f004a18a4313809d003643c400c8885004e00dc48386231fba017c56a85ed19a608844f987731eca028e05181150201088604e86270c52334c00d90f1003222140138037120e188c7ee805f15aa17b43b98f651716214c08ac2bd0aba3b44585831b06be245c48a891f1242270c5928b811726239440182e904b6399c0628423197a03941cc882f1e560452107c853165245c204ec05f004a02720bbc0391979027602f8623152605dc04e869b00620ecc3bd820f14c6303c50986bd1fb627f2107c05f0c462a4c0bb85ed013a1a6c018822104fe083c21c87830d761af418d84690f8e283a234c8db128a028c4bf443980be17b4311827f013a1a6c549803102ee088410784f1122e10e45a386bd169e2512107ca2b041e1ad458586bd145a28345e389f6841f28ac4e48995122e245448f854f164a2e4c47284231876096c2fd820e8443017c311809d0d3600c435d86bd0ed228da0bbc09d237605da107ce45197905de3a087d908d1027602f80250c46017c549820f013a00c40bb8747236e24b45ba8783063e307c4fe41778c46017c04e8031041e2a4c2f6859f0e8e088416d81770d7a25fc46d89450cee028c517497f91b62514080894f983e27da4a2cc1f1411236e60f8a0082ef25844e8899d149a29448198a2514aa05dc3c1831f0ed3307c4fd417786ca245c48a8b75168e219c5c98cfb17f21be437b880702ee21ec29f82c505861da20bbc8350ec213f4611823502ed088602f87470c460274018820f152617b411084f1128a08fe48b8915168e08fc5178d89143508fe33b90f5047d1d1e39e87d906cf1dec8e2409d841e10d4311805f152609fc2f6809d0e8e26d44f48a8514ee29845298a8b0cee13c446d8a1d06ce29fc5fd892d126222e45eb88e51b1e399c32085fb0846346246dca6113d225e45ef892d12622f5c70088e511b6399a3a3c05f013a083c3118a930e8e298c6078a1306ce21b635a8a5c8e8f083c43683670e8e3cca20cc6b5149d0d9e1b386290c4e3e546018b710832253a436c05f041e188c549886d128b307c6e9486d80be17b43118a93013a0884278820f086a09fc48b8915123e2c945c988e516a6399c12d8e73219e21b467786410c8609bc25584d902de2ad246dc2c1057e17ec4db486d968e13c453a8a1714f21084557890b1a7a1be437b82c1057e2ae2110c96113a226745268a512066284452a837506362c2c4948917122a2dd437c86f717022e4c67d87f9100e209c110881f0a7e0b0415f876988422afa110c76109fa3ca2107c05f0c46083c018894500be17b431182211716083c0188d0705b6199435d8a411446291433b81008ccb1aec51e4439922e24545a38b93230e25ec040420f80be08845c58623152609fc2f68665041e25e44da8a7714c2290c5458e0711862f5c5a388e30f3217ec1bb8ee6841f188c4a2866504420b2c1d7805f1716188c54986270bda3e241078f05062e3cf421c8ba906a60d6c7ca80851e7e16d45f9871708163ec221cc29b0f09083e2788917122a247c5928b471726239488880811cce42c467787950c8230ec13784390df2083a332c05f0cc90886311805f1526088401888db0e7a189c3ec849d052e1dec76f42218c4617b402f8665013a08845308a431516448c6998e068443188c4a2805f0c462a4c11087471ba5088631387690442017c04e85ed0c4619945498917122a2e4c436808084431d941108f94928b1aec51c486d8c4617b427880a921611da67c48b5c8e8f08047ce409d875e02747cf46659a0e294a2a7c917122a2d1c5c98e67236d0d9e39e83af027a2ea43f782931e7e139c3aa8059092e3d52110c02100be0ebc09e82d91dbe40f460c41158fe63bcc32040e9a33e245205cc671233d027643685b515c902065268a3d1c0e296a02fc09d00be184c3f0915c80bf02e47c781150e6a17446a2836723121d1c02f809d22ee44cc28280810a9e03a404190b5059e035c060818d0faa1d9456286e701363162074c54f0102027408a8735209602e47c785d11a8a19941b391890e8e44cc89c80191862) (q (ReplayFast.packedGroup 6 0x18c401386368bd713cc2788a588873008c21c446989b611421f6c5ef07d910e6020843183ba07fc11143ed8ac2245c48a891f164a2e4c4728cef201619041f8874c87030ae4149829706a50d467da90b2869f2fb487a42758a2e009209fc7e71e05027686a8fde80bf189c529402780be009404e813f004e184c3bd87350f99086e38489470ea5083e0f686a282e3137c6914149986201f41074139922e3c1204ec0270c26027409f8e0881d305b40a4409d827e09d409f8171004e184c04e850b0ef234fc07480b8813b04fc0b8809d0272093a04ec21b027e017c0b880270c261dec09c8f6515aa007403e8c3100363f7404e86770ede0c4418b8efb057a214c1918712843705c409f821b0ee609d6013861309c6387c39d87510eb21d9c13a908f0cce16ec2de815723b90c1e37b86f910150c163bd83ad0fa1093e00e8019003623d211fca510ac2297a10dc0270c260ec409d8de31e3e1d9c2e385bc82e3009c309813f0ef60ecc3e8413f8fc2009a09cc77b0c52336a08ac73d06cd009e02f8025004d027600c89cb18ee006409f847e8063215c2a1402788720274013824f00620c1409c81712272045418341718ef2142c02f808b02e21cfc23c8b4d156233440998c6d0bd647847af41158872093c89c81390062009c3bc850b013a1cd472c81150f1a0e0209cc027027203cc58e4139804e00c409c824f060a10ac52186b7043629fa09cc24f004e1de42858439013a44e407480fb163a154c654834f14fe08fc214844313963fec3548139242e3b5a1a7c24f004e1de4285809d0d6e094c5214305813a4754182430781e22c72182c027013a0fb412780270ef210e404e913901d23c8a018c24f08720c1c18280311c7a217a018c305060e009c1a78030860b0c1c12780270ef210e4182885f0e7e11e45a6817115ea04d409e83510cba2412182c24f14fe0c1c01387790a16027401884310d6e0c12218ca7f0856239a018c24f004e142c21c809d00be00c489c4307849e009c3bc8439013a1f6434d43059ee6290a127c0270ef2142c04e824f060a10c47b78d0f08d2086c58e8fe3060d11d638c8754843702747b7850b01161de421c805f0856131421684bf18ee16ec2e18f6d20fa31b45d78133174e1d5435482b90436084c1884431849e11a471e802708d20c14127834f869e1cec687434f8ef2142c04e834f163611d4218465d9a8a2af2234c027013a142c3bc84691ee63e22234c24f004e10ac7c444318872027402f808715a631b4128912f205624d21f6c77915bd0c1612780270ef2027456f424f804e1de404e850b087202e41278305022a06346439003163a0e06129842e860b02748ea824e84a703c4777424f813a10e4013850b0ef202e40748d0f0fa21d1407d8b1d0aa6093c11f84290886272c7fd86a90272485c18a424f804e027421c850b0ef202e407d8b1d1f1210a44e58139008a3fa4799423f87d62eb435040e98a1606340c48b37163902e600c9014806304ec57580231395009e02f823f006208fc05c805f152610e404e80e9004e1cfc23c824f02e21f34801907d1c7a0c143b58fbd1abe094c377874b0e92355c21883810f06245c5a390c917f2087a1c0c3171a1235d2182c4790e7e017c6688ab10b8631b40998d451ebd094e23c873f01161bb483b91d30136144c8438252849f11e43b2876712261bb4668801f049d009e04e843901721dec02f80e9047e04541cb900320720ed47ee89f31eca2b5400c8907110a009c01b83650146249477282c9062e010a129c96f205d08fe05c8439013a03a43bd83ad02e22b043b941158e6a1f52074c09d23aa02e60748439013a017c05c80311f960b4439d9139022a04ec1f68746822b0b2c5458a8500be10e404e913915d604ec1d8874700460d6c1ae8381139608a40dd81c90f321d9c49787d511fa1c947e38af9221502e602f80e91526027446d8253017246dc607892d14262dd416487830d6a0c5c18f8a5d13fa41841da84688173094c46d809d12fe1dec02f80e9152610e4278823f0f060c5c05c83050592022c04e877b022a3cf482690911ef211a4075801488d3017c23481eb18da3dec86c44dd819e421208ac08b09e202746b88ced1e663e242d8873b125a138402388c311720452182c6bb1ba6022c3c1831709e2027418d8a0d141e011c39d836509c21e6449688b917ae045677b8c4701860fc432e40b995261e0c18b877b01720c141648f3d08d6041c08a446b8ef60ed47f7801900850c163c1831b1c820c5c18d8a1b20c219dc15d924681732a4c3c183171ae233b44968927107a0aec18280b9076a4182182c77b0d6a473c181c3b5020d08fe4bf84f104a6236c074805f1526245c11f830300be2d1c67682c9164a1dec21c809d1dee311c3cc8795235e1cec06183f106ba1bbc05487d5210a11ac17d876b1ef20c1463680c1057204cc3aa84dd0bd50c0e5a38ced087202748d780a90ed61a0c34289cb121204e47b0425391b602743bd805f01d22a4c21c8a6314f2270c39d87d506061e0c35a8b0b063e2a0450f8a0904a642140678f788607167c074805f12fe298c46d8a331386129c543867709e229e45498917123e08fc59288f910f6239416282c31569094e164909116e2413412981e51e7a0c0c0e5446b958a1dac7bc85bd0b7604cc2358ba71e6a) (ReplayFast.packedGroup 6 0x1cec6454249969209245a94cdb825a0d6a66ac6852009334e2308fa499a30af44214c779dc2052463b446ba07211aa043c0871495332e4fc8bfd13f923565fa85d9234e235265ec08b01121d0a654cee118ee04540a44c87873a28a2060c0c1010531de76f861f1e4531963e781910f99071e0ae8e3506aa071c1284c598d6e28ea07aca35057a2882020c0f50081315674d8a688cfb19f43d34c4b85460a543a94c3d968e21a43cc85a906ba045c1ab4c39963e12c2618c5d922c121fe1a4887f0b59244e48989969847301c5f48cd5003130565098d7f0bf2009c5104c0b81b239825ffcf370b5103ae20586a6808703ac894804301050b3e16682cf01052fe606c8bf7864a0bea390c7a90f561c842ee40d381a6020a5f9c721041d2fc622090208c3f187430f4bed899e184a39fc73f05f1187e30f801890ff216443f42d985b2020a018c03110852f2634086a10d46490c488897309921b9a175c7370e72006200bcedb05d6005c17782c106e633125ddc2cb06b12eb6665893897531ad45464b8b8ed62dce37384c90dd52d4e3b5850d0a16125e37386ed092e11f25a4c50f0a1a020a59cc19100312cde1d48f24966b022c04683b6965317ec3208125114f12a44534b1d87620ebc00c4b0f8be631ca06ac0d501052b4e59a8ad301052bae695878c8a23144459c4513849a468a1e7c6811c7a1c0c76390230dca1b9c00c901b079e144c569916502ce3852572c73307461eda56ace8b0f292b163f087671c5d2af6284850701061dac5bd4ab5880a1132558d121151527ce7b58fd8810f17cc52640858a261444041c083010e021400c49eb9516201454649e7864a397a4edc7e10c321f4a4d9c71516ad25fe06e89638b1a2352486c4f3190103b621480ec920f0744005801705ce054c72748cf90ca249a45bc047055603cc45b81851829233636785a68ee718b431580188dab1594321469b803218745ff45df8d362d2c2ef83870f5519f624f8bf08ca72a343bd87ce889f27044f48d2d139910e615b875a82930ed400c40b98f56177c6ed407d8daa27fa022cce10a71010e4f386a0807f1a0c1154037963e2194783402f87121ea200ec6f70f29006e137851c803300648b880430d7a44e200cc03f0cfa10e405c8fe5003a006c00c802f008644e446887831242200c48b8b811e56219c16d802713b6081c01b804509f21dcc46791ed06be0f5443d82e9014a1fb2022c01b003a00640a4890d01723f940228c311fba1de4329403f889e473c42981eb0036007400c803f00fa0cbc111443981723f94103804322720c6c21c414981723f9401389db09e6010c89c867d040e234400e801b003200fc61887730ef6233c0a4831b06be2b8c3c180c312420ca440189b3021510e63bd8148849f3c7448b40b9986201f4466897f16ea02e44f98fbf122a2c7c3dc85ed0f62081c4f583b70292093c3be89db180a3f72127c963049e10e4483820710a605248bf87671a0527ae05c89f312fe2dd4618807d06160c8c7df885292c725fc48a8b1f18ce19f6618807d119902e64bf8915163e10e4483801d0036006433e80b90e4a2ac233ec39d13d502e621c89070fce00744bf89211006245458f80432272319c127870521f6214c18d896313b630143dc8fdd0bda1df405c876b0cf9258e3f385c90f5e1d4c1ae89629563007400d8019191a27ae78c88ce92ff010c89c88d112fd10e6021913911a225fc48a8b1f087230c403e87b9119b0e5c194830a887310e448a8b1f0f66233221cc0432272234421c8ca312fd272e1c192548873007400d80190bda17e42f98438889f010c227478b8f6e36e471640438eee0cb402187dd0f15270e2ec8da28087007400d80190eee010c1688c3c9327036c0d1810c91ab176429948d18ab6006c00e8019008a00fc46891390d6a1aec4c948d18ab6006c00e80191386235435c8cc311a1270e4e190d70ab6006c00e8019008a00fc22a84eb120e114c6188413197e009448686350aba15447ee49c3803a006c00c86bf11a236a43ba8fdd0ac638944834993a39e435c2298455082613ac486856b120d25fe00e801b003200fc03e8783062e0c7c18d88d110a61ad411181eb239d25be38a8c328cfb2f9437244fb89f619f443d48cd803a006c00c87b9171a2cfc2f684399fba23343be850b18a903b6023832f01da10e4022494785923e0a49acc650f69060e19982c91896397c0c190448e53133422a46ff88c21ca436b468f80b21a1c35146738a0e103429b80590d4d19764ec802713e10fce5a38b2509e61e643ca851d04ca054c24788070ff2015c413889b12060fcc34780c905ca1974339887a8d1f0034053868e87e72c94279851d091e21a41fd83f30dfe197406480a7014a21ec367912c8cbb2c9428e848f1c16197455f4925801a02948968e990966119a489cdcb127d2426473802711b5241652d84f1149923d62fc8b8d1622399a42fce0d004e17ae42f85eb1491239e4c98a8e91b729a453786f114d522162748be290bf17ac682419d81de067406c810a8f1b3adc60583548e9b05840bf81a48e970b5c80e4747a18a01aa39fc1ed00d51c4e30b8fcc8d371ea43d383850bb919ce339867d0dfd197675782bf0dfe19fc43d463786ea0f6a318c41d13d518a6207853888d3063c30944038806007421384688c27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c75680b70caa309a32fc3fb1bb634242b080f31bc503b6214842b008e156c07681110226033c0d081dd0cbe2342684c3fb1bb60d1c6e587831e660c5c18d804716b210c44cd8dff0aae378c2c28b49116d266e023843109d6165c176845707be033c85c81108a4f02f405b811087f70d1c6e58f330a4e1e0c18b831b16b216441fd45278d6a3ccc3bf83471b961bbc2ad8d090a06141c54a84eb008e0bb47668ebf1336103c29384cd0cc61d540d1910e9a13156c35a8f330efe0d1c6e58d09152a38be19488b69c43156c3a8875b08aa32f4266829911a134262ad8d091e652ad62148ab493bf1df430d89de9a130d1c6e584eb008e115c202840f0652388406d80d100d607fc15b8d089c430d1c6e582ed008e13ac3d88d55034601ac13c8c1f099a1d0a1fdce75008e03747c58f7f022206d47b58f8d21d50d1e3c9843507f60d1c8854cab874232aa688c3251d9d313e688879887f71adc1fd49098bf217bc484433b81a204420b7c429080a313a0a8c5ef122e245448f8b47172623943cc826510d2159427c854102a21b548c8887b0b5205bc055880706763fd270fcf6b1e053856275875a9c1b1f84672861f0f991bc651786f1145936e637d86f714f936ce14b80189aa715946a94d9f89f234c429f4c55968619825b0c6250c42006256dc7531ab61d0a1fdc3fb0eee0cb45b0802518aa2b6c8218b231b65315619683fb0fba367c70a4adb8f26239c9038805193a17b462a839715b50fee6b88a7d0dee1be44f089ad0f26156c2cc85870b26166c6ff8de31bb600946e58e0d09e2107c46d8db907f62f5446188c7014e2c9443488f319de169c55c86cb03621aca70bc6cb0b4d38563ee92289c1b17e455d802711cd382621a83478d820d1a6ffcdff14e527967048a7d0dfa2792704c6f90de232226ffc6f114e9324e3058c929bc7297c3788a5c87f736f42f58b2710860fec42b8db89bb729443788a4e9b9729043788a3e9b732aec8e54db39a4a23da5accb59143135de30f87d29a5f34bc0c3801e9a5f438c0c3802099331d946bb4aa78c82190c2468aa693871f9c4e14bfb8b022a72590cb2118092e1630383a10f712d6e55e8f58968306e40f746478bfe191a1eccc5b07b103862c380e087b30f649278a2a87b32d040128a29144a497c5198a230ad22fec5ad87dd146a17cc1ec88b5164a22e458f88e1125a1ee45c2864297f7288c5a080251452497c51990f5125a2f5c750832d17c2289a5c2c3bb0f312d067a689f718b64142568c947210a3cf4041c683010524962f78ad11d411e1e2fc893b1c7633e440944bb89760a1440943fd859e0bfa1fccb490122309c1008e7e87b3145c279851f12b2272492f8a3307b2288c1fc83fd17a6471a1fec4f311862f5c5a3886911c633ec3cc87950b52190c13280a502da3fda1ecc63b09e6497c5198435145625644e483d9116a2c9445c886511c224b467d85a70c821e643ca8489095209943c343d9a4be13cc515851d086a0f641fe89271262219447285a70c8209bc1e984a90b2b100469784d887fb28b451984f30a3a0fc43ca86ef1fda1a821ecd25f146613cc515851d1df2145c21a89591392363c1fb83d917f631343ce8807106a0e441fe886911c224e47bb92391d4a28d21fec4f30b52169c492812500ee119a1ecca2509e624b4493893111722f5c43288e51df214741f883fb07fa288c2ca85a90b4e02940a58b4114560dbc320812509520f625a0cf81170a32645134595968228ac7c08595144e32fc3018a34968317cc2f78a35144e1f745a045298a5207940a04ca98ef632a26d4cf05122e2d1c3e1848f0f290076626801d100e31e478787b69b371ccc6cd4cf9874233e26cdc39f0f6d36268d885589aff17fc030864287e72c941f98ef89ad7038c0844d678652161445b4d618c3e1f426afc5771eb1355e020812b018133562c6853305aa0342613c581055510ee21b843b0a392ae60148ab886d337fc1b448f581ae42ea37fc55d11e90c262fc83088d17008c66a463f8cee1bfa2fbc55d0bed153e14c868a8a1b14342a742d385a618fa59bc137204d2bde2ae8c26827f176409f49e78a0639f2316c2d1166d142616489e685ab141c71041418a0e0b5206bc2d30281020e06b8082826304c4041412b8256020a09bc13701050336066808281a3034404140cf819e020a09ec13d010502d605a8082817f02fc04140b7816e020a16ac509010502ce059808282830b5404140bd817a020a050c0a1010500860108140803f007c0a044dd8592279c0798091076a0ecc6b38f3d040a1374041450f8ede1df40798311169240b47ff830f2072143c28692170a061dac57b8555885616142a842498ef215442aa862d0c5609226a8c1950cc516ce04680890c2616ca6a6c0db0bb6104c29c4aa1808e2a8269fc2d917951a6e5f483b50d3504ce099808297f30b245fc4acb89e215845658f04953f13c42b08b628f8715842788a9f1e090b6616b82d88e2715f438941c58ec215ac28f41838eca1db418881c5002905460a886d481c303cc196894d0f86060c0704d2d81ba420a695ce4712752ae62d485a702960f4c55c4d198f56178c6ed4b9d973a0b9a687cfbf06ea3542683c0dd0369341670b8a7a85ef059413b82f7071933f61ac8c1904a130966128bde99170dd45084b538c56) (ReplayFast.packedGroup 6 0x1bec0a68266911b01e44d284f9007200f43018547118e23cc92f89b900762de44618869168e250c02587950f32169c2d482650912053476e40798fbe26d403c89a90aca009c4de803d007217e42a28857123e1ad44d6803b118e23cc5bc89b10e061a0435e898d16ae2c2c4c847918d76266203cc7df136a009c4de853b007600e401e8079133a158427881731e161af435a88c7131a26b44798b7913621c0c3408b570f2101e63ef89b50d76266403c86b513591e4618d89908b17162c3c847df963200923e0c6850d061f02318c08502660302238d06b147215b45244137982a285a096c24d048a04dc096847100d5113e0458b30812f497c53640939152119a025c04b13d222344e080931c4a2772049c92b13aa012c4f489c5004a276422789f10c06274444689c10126025c2ae8c45124a238c4e688b917ae166c0238cef0c62399a227c9c513a2012c4f4802513b2223449589d501261f7c4ee855d124a1f7422749c5809627a44468f4d138124ae02589e9111a0cd44e048b78aee104c55e894890231dac5a4865f83721a8a32ec16f1eb2104c34287c0812b1f847068ce50e76197a038cabd1c6101be041853680db07ac17c876d17220b3a027c13100d501363b3858d1faa036c4f9404b80da01bc02680710096013c74d89c51d3a19743c18921100620445f989ed06ba02543f387211911197644689c10cba27542b389cd008e15844e8855b012a1ad45e689e08cbb1df404a8e9d111a270419480f305a62d246fe8c270bda186430b89f100321f241cb8e4b22e9025644689c113ba02542ad856f0ad615944e689d113aa0ca428188b6812b3a6c4e28e9d111a270404a80930f0624ac490865d1006275440883cb06be0e5c4e48eab85a236d2495ce9d12553a6e44689c106463a6a32ec5ef0bf21972568c32315a139b66508e6c9d3b0c6c4e283171d3722344e086b513c234664a38d192109328665081dd028139b606e8ca103ce3f5271cc77d07f1239e06b840511cd223671c888d24be27b2614c5ed1bd92fce1ba8810911b223418b87771a4a3a6a446ce9d138a081c446881122ea0d741b2839713922ed61658c291cda06e4102808d05362cc2446ce9d138a223447286bf139a1eec5f98bb49d3b0dd418c8f2110213a6e35f89cc9d1710142984bf38ab646444ee444b9c1e112c5f9870b0d42490c6dc849320d233d48b7444b88964562744c26d0bb939fe2028534841f1a041074e7d94f615ac52b4ba997522a0a6fdc24506b134263408dfa97532ea42c9c5930fd23c4c92885939e26330c2c9859b0b0e34245234e75974e1c648704e618d82291a72cc3f10a71395630d8018808b008c022410f8216043c2cb894c955726d44bc8aaa86cf1dec1b34e518d021cd43734e4f8e761d42723c7650fa1322635a8c889c830b24048808f1cbd38ee3418685019d2c0676482f905fe0c5c0618b009c6b1a147d641c585ca0712710d1b1018137fe44c84009a333cf434180ce8beb14a434f913086df17d41b746758cea0b0c40f4ac7958e3e8468c4ac7958e1e9a6fec5811692277a6f1c0230d122d626edc27702ca01aa6e5c4e50822115a6a7cd4f1491026e04d808d12e536e63408e0f0e16490c35089730822101c046809b16b134ee16c87709a1329ec92f8a8f14ae29942b189f1130226f40128a711d420fcc4614d0781ba19ca5dfc0d10a652d6637386eb099211f25aac60310092cc61a983ab0752006244bc8970801279673390f911852426279890a91cf1dbc298478b86320ab41cf872f0f15236e5c288131e1e3a72468c6850d061dac3e0c0d10a6919ce33981ed16aa14d417d840d059d19ce17e83010eda19cc16743fd87fa1a7e67a83890f810ff629488d11696037c1c585370d3e10341fe48d191b6234435080838d0a020a46dc5290a6e234620a916e8f83178c67a8b4b03da1f0417f876d059e223e20686a68f8333d40f685e3169614bc35381e301051bc659882ee8cbf187c6ea80188cab1a0c8d843f985a60fe225bc0bf111d0d9e3e683670c3d11ae35f89fc868f08a41ac40b78f260d1c6e580b718b6442a05bc0b71e650c0e1e6825b85521d5a05bc793016e239c1a38dcb096e37fc12d856b0aca376c6f18f9b183e1de43b989e704a6006212dc793016e239c1a38dcb181e2d6412d830304b61e4c05b88e7004e236c25b8dff181e2d6419783471b96011c60f82c9075a11ac67684e1125a11545eb841d0856402c6f14303865e011c3bd8c1f08620b240838019061e138485c842708a9096e3c980b711ce009c46d84b71bfe303c5ac832f068e372c6b88bbf0dde0c0c2c885850caa376c6f186130bda2fb427081010ea21ad437887c10f8a26b44f082cb061e0fcc07188c304b519563c980b711ce12dc6ff8c0f16b20d1c6e58d71065e16442c28ddb1bc6242408086f105920eb483043038f2602dc4738c0f16b21dec18144b7868e372c2cb8793016e239c1a38dcb0fc213ac671861f0dde1d4439d83fb9bfa0062143c32f1a0d03b61d08d3a816f02dc48a8b1f1b362474479891711f235c45df8db90d6a29f44f08c5f0df2319c68d8c8d074203b440389e5096e2134259828716f103b68b380b79e660ca41fd83471b96376c684856b1bfe13ac2ad804708ae15846f182ed0852106c03386ef0f623884076865f0222)) (q (ReplayFast.packedGroup 6 0xecc0a44be98ed63ebc0a04bd58efa035c3b842f785ee1a9a5e6c6bd13f12e7e8c78a209723164429c4b87a33a3a5a55cc2d1157200624ebc1eb0646275a583c7170d512c064c0872712e92afe79f8c1895730eac5674aab816e1e52554c0f322923e1a0f3c0d704ee07840f38325019e42e48dc8014954f03dc06049f18df21bdc40349ed94ee298481285ef004e29b24f4cbc3136d278654583db143927760cc8197160e201a4edcbdf14291ca6261872893b30fcc461409380ae024a4eacbfd147527463fb883a939f0dcc88449cd942613e450a446b88d628e24e4c88d100d27164078806938319bc7a8404b80962aaa4dec04b1db90016002804b1e2d26e6002804b154d236e002804b11b526de025800519a512ee025800509751e1e02580050f0d26d6002804b15710fce002804b07e50076002804b0039241e025890683a7012c00281d2802f012c0028016936700140258cc481d3001402580e88147012c00280a2860f012c1834177809605da0edc0050096076a4d8c0051b6d22b6002804b115920760258005103926b6002804b18f126a6025800522d52696025800518392686002804b1b5d2676002804b1e1d04660258005023126660258da4932b00140258da68c9700143254991800a3b8a4c6c04b136d250e0028e22926b00146f94369809600141b4443f800a012c21f492b809600146cc4925800a012c70e4011800a00423fbc0050fed1fc600287f0918f012c0028dbe8feb00143fa488d800a2afa40bc00500962aa2409c0050096205a407c04b000a204a406c0050096203203dc005009601ea3fcc04b0ff1202e025880e80af012c02b48098096202a3f9c04b0fe5201e02588068fdb00144e74791800a1fb23bac04b000a2022362c04b000a180c5bf86af17aa399c4f288c307ee24d2361c41f0abe2f52359c4cf0c710b1e00282c68d371b0c3628a028cbb1cf44ed46178eae3f9c15c457f8ef61cd45f4869b1aed125e7b58ed285ff1bb4263849685a728c45138acb1449099e5c3806a849f133c3a8403b859e1dbc2c8803a80f30b3c3b7803b81ba39fa009c6171ca9001600289a10076004c5cf406d822a1dca01dc9b50f2200144d080f30b0a01b438986bd131a2a840d0803b003101b600289a100f22d2403681738efa0ca41694079800a26842c286bd1c5e263201dc6bd183e263201cc6a50d521db43428683174e034c17f40138072264400989b5007626e435a89ad0d761af44cc898d13661c543f381eb0eda38dc35489a9133a0fc4208856b160100f63418c908077004c4da86b50f2600e44c88013136a00144d089ad00760c5c18f898d09ba38e43f5403b935a00ec4ce803d00261e4c3f58039132200144d08013136a1af44c68073864638e201ec027134a13cc00989b50072264435e898d0fc207ac4d48e110ad6245c5928b470a3a31043ca403b802626d435a89ad00722644568806c8073004c4da8039137a1f843ec89a913720c6c5ef892d16ea004c4da86b5135a00144d087831c22156c2b786bd133a26644c68f9b0cb900e600989b5000a268401d803d007226a43f389b900e626c45bc872711de23cc458893d132a1edc16886bd072e36d44c64073802626d418d89b906ea093c00989b50d6a26b43818681000a26843c1855b0d761af465c86a3133226340ef84eb080e2d247e491b113be1c4c00c4039802626d435a89ad000a26843be8039133a3e6c03989b1179632e420680d680e700144d0803b007a2de4479893d1852346a01cc7b1002618ec01e803b136a0c6c35a89ad0fd61c5400289a11c22245c48e8b8111e62de44d88681007201b635e898c80731df419482d30d462d240e68cb718262652009c013135a00144d087750d6e1ae4036401380e600e4009925f0f6200144d08775007600f42bf804907b201e45bc89b10e0632e45e289110d021b9c375873707c225cc2858d3e80f326444dc87fd11dd01ce3ee89bc807300145e989a08027001419a89a0800b00144de80130fba00e2036c9992476263201cc013000a26f47a4898d0d7e48e44cc4013800a26f403c89a509f200e401e89b50d761af435a8999131a26b400989b900da01cc38c81731ce6151c80585610bda26a470f899c82e726d435a89ad00f2269400289bd0d76266435e898d002626e403680730e0626c433b871709f2230c48582bb04ce26443bd817284cf07ac1978f3a80db13e401c803d0fc226a480585650bde367c4618f0b13222d1c18b879906ba01b2039c01313721ad44d686bd131a1aec4cc8079134a01cc4ce8b991c6e104c55e866d0eca07ac0f4899102e613e401e8e732016156c4d4894913e505ce00989b9000a26f401d803d1186231c45888f3132a1acc3928c7a80e714ec2b0817311862c945a38c4707e21aa40f58bdf1321004e35a89ad0d7a263435d8999000a26f429d803b007a1f6438a87a71eb619b43b28007133a15840b988c711e61acc39287cd1b861f3c3a98c65098236ca004c1eb00261aa2003ce3703d233d2002c079134a13e401d8039007a180c2a388c710ae23cc48f8b79136200144da86bb0d7a1ad44cc898d135a1a043818b57173226444ce831b1e09001601e803b00f2269427c80390c06151c46388f316f2230c4348b4700e6002400380051286497c4dc85a70b5222343ca87990dfa) (q (ReplayFast.packedGroup 6 0x3134132848f1379309650885091491302671d90068dab17bc36a4bd38fc2393a5dac0991747307c00c4ba181b238ec57c4b0392022b4a57fc45d0b4d2a8e6b38a3d82e62d224ecc91f11ca245458f8d7e92bb126c3a847af89d61f9c2cb866b032a068c5be87570f5e0aa457f49058aee407a460cd1b1409229663a882317be24b443783751136002c15f8f2891372f7c49388650f720e8444f837518ea204c41b864b0b521f7c1ed8885858204923ddc1e91c6d162e20988d11abd0f762c58e25010227ec3dd83dc8ff72e14752880e8fbb1fd4452476380d22212345c1a101de044a040d24f0101195645c8ad68973226c20043bb8aba276475040818ec6020213ac3ad05a21ddc19588c10d16143c1878655160502a63ee84b88103164c040877704ea025c05483270ff62e8416d85f311321ee43da889f170a1c9448288e10c8607541dd88130f32209407e49058be613cc5a388690b621e5455585a70cda31f244cc93b127222e446e83f28ff70c9c2798777168a156c3fd8939185a19b42d847fb85b617cc70c83d90f72227c5c283970ff60d743cc893101fa239441081d5101d1fee1688331176903f6279892d124e24c445c886511ca147c2d48df9014a0322054c0810b2609d404b85f31c3213cc054868d01fa2f7c1ba892d124e201445c8b1f10ca227c5c285a70b5212d4409880d113220ec3ef8c250ff6148a07ec5f31c320f643bb895501fa24e41968ba107e503f616887770f721ed41cb8725197633a43818cb90d022f2c3738aa3017e092c05e8c088153020413a809712ba255450c80fd189a46343ce87f30b2617cc48280a90e6231d207ec92d1172337407e495d8102164c13a80970be638641ec82d1090d24162c985f30f6a02a662d80a8890f17cc279879317be0dd44968927100a22e458f88650f72227c5c285a70b523c1c1cb84b5022e358c40788171d6e225441b888100d61f7c0a38c250a4604942b483d3090e0b042008e7708cd1fee1e984870ad210023efc0a5029604920a6c127106e205a054c59312722d1c55586c90f321e54132886909e617cc2d385a9091205343ef8e1901520f623efc971137902a62c98939168e167c3cc835d127622e466e895d06ea26645078a39066a0ccc054408198b6020225cc7fb0609020651e877701021f7466c92108103145c3bb85930102161c5d180e08103020450b85171b7a296c3ef8905004a0dd44b68097184a26141f98805018a0e841cf88c3097205dc0c040818a2e009404b896d17a636f44ec87df010132c649c8869127622e428f814b0b5131d65c2889f102d2106420819a895b12b44078c749083203442047e9832201fa361c6c318b629143f48f4923fd316609880c08d871ddc7268c591962423452a8a6318b6291453c856320522a3c01291bd17ba2f6404b88c317ae0e741d0839f0d8621a447188170b5220dc6fc8f0c99630cd45048c5b196131663bb8c5924763722111c5030445325e842801498f306e41024c599eba4802617c08907622b3a605c683192d0b361668c2e8e2f1c5c9244beb909e205a3efcbeb0fbe1f746b64be182b634ba599c0c5018e27220e8c1d105cd2c8e8d881108e97178c5be41458bc233d42e78fa9028a1d2a54cc41311a22e624eac5e119ea173c1218de28f831af40da44e789ce115a297c10d02ae0302112c32921720c420dac2250aca28042ad8a990efe2a4c0da80711559089e1ce8f50836b0ca42ad8a990efe2a4c26d8047044a15940da852f0f82089c0f48aac844f0adc11347c19532156c035849b08ad136e06d81631aa90a1e023832f050e31e2112c77f15262a642ad82248677011c197828798160a1a112c86d1f36088e20987c11eb10266023832909b601ac04c8405044607fc85c833a8447088c138822489b7103c26d8456938f33ac2348613030a044a40ac3291aa916662b08c0e82b3056c31640a985960bec17c81f11776113c0ac801f0042033a04bc0a913fe025c35c8a688153025c534923f18b1025e40a80970fba164a04bcb191cd220543d8809714de16643f48a67015229645c68939168e24ec5eb8d6d0eee292c2f5855d17be27544e38a1481531ddc1cb8c87065a2c641688be114960c3c52c80e3067e230c0548af78d0a341a3c3c9111ad116663bb8b33142a2c8c2ad81eb1e9a292c91f8a3b012e29bc3d88969066a166452c85eb14ce35b420f8bfd17ba2f645e28af717ae0e7c53586f90f0d2cce7a68a4b012e29bc3d8877717460cd42ad859914b217ac5338d6d17be249c58f8b63113e337a04bc77f012d20563bb8dc514761afc6df47fb875a205426787fb1666063c0c58c089b7f33644ff4db78e061b9425e87509b67023404486129b5f059c1c582fa9093204c42481fa9b4f1c6c3d749b7846608bc4db489b80ae226a229c0d723620052219c41308a6115c25f84331d9a3d620dfc1bf03e21bb26d2c77720ad310662084669b330e444034399873226da6bbc5e119ea1e8c92e40078bc6001a69fcdcf116e001e5a58006956b15dc55a49e78c56279a4c7c503131d341e34190b90305334e046873b0f1133161648d10991303746838f31028131e606e832f0b22011c7a58f8d022131963b78ca09883220440b4b07882a2c1a60ec06508ea09c457c4bf3a3620432339c50301ba0c942bd86728293) (ReplayFast.packedGroup 6 0x276a3d2c7a510c3236453747af8d7221223d2cb4f14511ace2c68325191111b604b8a6d08da333a2a6c1411d162a62236ca4b0b1213ac5e18a690826115c668804713fd05b604b8a6d0d7a05b21fdc09714da01c466c416d82da28541fd89ff07f30c8c4cd416d93fe0fec236809714da153453883f914b217b42cc8a4b0b121ad4534807102da24545358b1f1a3511b604b8a6d14de11b418d86b288db11b45378b3d122a2c7c2a68a710bda265c430446d94de025c536854d14e20fe452c846d0bda15842b38a4b14763c647498a29132e01844a08a1510061e943d74b3d812e1e0c536454d812e29b4667809714da1f842a6861e9673092c3408d008ca31d4c328875487f30fe459c8a2900c2142450a4b3980260fe416880f3012e29b48538c56935f0b44598894797c20d6a46cd0fb142a0184430cf19145115362758ce318ad0fe62a683b30a9a0a8404681910c720fe45148061012228521fcc09714da333c1cb8a710bda15340c8808d0c723c643dc8939168e29bc14b846d09d61d543778aaf07f228522a6c3970bda187c0098a7118fa2d94038446d899e2184236819b0e4a17b42a68a290f6a24e45a388d9169e29ba46cc54d14520184359d0fb1429153604b8a6d0f62133c39285ed05a208343da893b16ea1e0c2ad88d9197a1d0c35a86bb0d6629a451d90a7135e13ac2a691b1080e113246cc09714da1ad45348739002601c2430c2a5167113f627e887a907f45a45ac446d94e21cf430f412d89d61d42027c24b048a04b400c846d1e36013a3d2c09714da0c7c4ff82c91cd90836106819a8c7b07ac38c420d8c7a2f0c53481eb062e083238ccc0922950a1e2c882868c7b025c536831b142918362c88bb487f7025c6678a6c851b0a34424420d9812251a0cdccd113fd01c604b8a6d18ae025c5368a5903361e0c78280710ace292c38c8ce48337025c536831b142a05e60f58ba1210901c604b8a6d14b21e0c782855b0f82159c5258a3b1ed601c20b6c68116b505365f0835280fb299c04b8a6d0ade28ec04b8a6d15461f02030c35f057a0cdc04b8a6d063601f45388c87029e32344cb8b6b02960f1c1e2806109760a14410880d11b2053448b831d1702219c30682e906d20f540cc8e52829b025c536807d14e20cdc643814f191a0d7c18d899716d6052c1e387830d7a05b20a5c35f057a222c444886f10ce0ba41a083d5051605e4052814b029905b604b8a6d00fa29c419b8c87029e2dac4cb8c8d06be0c6c030863d02da22241e284bb050a20fc42e82b100a2066a0b6c35f057a219c1a083d5051603a20a7c35f057a0c6c49d8939128221bc433880318260ba41a083d5078e3cac1e2820d029e0a040b6886080fb0cdc04b8a6d0f4a17b403e8a670c32187c52c83fb056a315a3d2c7a5032a0cdc04b8a6d06362e1c53788b1122e1e0c2ad863d14ce1f8433484eb199d18f631e807c8f4b0d7c19b809714da0c6c59e8b8714de22c444483cd05520fec52c87a5149638445338c298fc23d4a3d2ca59066e1e945338c2900f92cf648b88b1170e29ba3d2c0f316790fee04b8a6d06360c74585878314ce156c2b387e1147613ac3ff87590e7a187c1fd431d9452245c4588a6f063a17b45c387a48f97217415847a5812e29b418d8a29057a0d7c48b8b8105d224844018915163e219c5388c870c160f141e383d5029e26440528e5680fb28a404b8a6d0f4a296403e8b0a8f4b025c536831b063a1e0c708855b0ade292c51d85030d6a162c534431d945201f648b891511622c7c537899714e228a43ec809714da1dec08a8b8719521dcc5338a590f4a1f3c39a873b17da29ac23481850cee1f2c50a82bd06360d7c5858efb122e0c745258b8110f6107c17484ef1476030c2c8852d1cde01f23e5c77b020d1e963ec8b8702921f2c2608d07142a0b247d983250f4a1d42683cb87029213043e58397012e29b43ec8ca914ce04543b98a5914520c6c1af8b0b1242200c1e282a90eb12e1e3bd8f23239a052218ec9171702025c5368c13039a22c453789151726296418e85650a7e17ac04b8a6d0d761ad451d8a69170e38da18ec09714da1f64537831d16152d4e1d6877b05a21cec5f6846903162d4a672c8c714752e8e2c08793012e29b428b87830ada28ec02386b514d213ac1768dcb08562e8c2c0861b01e20684331810d02ce17a266ec1a10031336635a8a6899a3025c6f743f9812e29b43be832507f2315a667c6bb147531f65e18a6898af1af44ff4bc3812e1ad45364b978f0624545b18da913892dee52a8c0f14a52b7e3428b7a953305042988533081e035403548cd87622fd20a8c91710d22d1c3ca88cd02a1226e16a85330a62034406d84150d0a38fa25acbdf172e0dd45ce8e5b05de1d8415f85a90b4e20140a584b51135231e2c88a988beb10542fa474b907a231a1cccfbb076228c40138a6d06ba29dc2f1874b19ea095c139826d15be333c62b8a850cee316c3bd81151e4600647c3816b14c213e450e82bd12f2334441e8859118e2f0c1cc85a698b744348e64c578e6a3d8c7ba4adf99ea09cc3a5877b0292443456f43b19f423e7a1a5c3b1075e006439d870518ae2b7c263834b0dd1315e38287650dce0d2e1a587a896a73ff462b831492131de45a98ce500321dcc6ea44b99212294a000c00d000212e2616c7950f32)))) (q (q (ReplayFast.packedGroup 6 0x293408e8a11064e347449d8bd71a4a434208ecbdf06ea0c644938805163e219439688a50b52169c25a8c75023a118c0e787f0865714546eb4275817a0c520cdc13106b1060692f86c30102493c52680250336293c4b0803f06560b4419b87770152164c043878f0ab609d40c0918d0f321e741bc87f3066224ec5eb83351a4a17ac86843319d4a31d20c0c92d124e2f5c58f87b9072e0c3c0718181184909d61ba8bdf100a31c4493873103322c7c45283bd0f71066e3618081004a00fc3bb832b05a21dfc66183310ab638945268799125a2f5c0cd8361075a09d41878d6b1491066e36180811c4a009404387b105a21b0c040833106561ddc4028725240a1a0465c87031a4a066a198c08106ba0dd41988a10879b065c1d083c687870f6451843618b262a320bfc46308ba27220b7c16f05b203448d8852d018205fc85f431d8dd61b9c2648b3085e30adc13e421186ba3ea41e684830332201a03ec7f30e4500fe03e8a15007e14ac537409f8e061a045cc80978dca36043a840718d1239e2030c98d058213f201fc09714da1ad4038803f00fa285404f8915163e018451487b114d208446b682f10f6e0e5c168809714da36d462b42f180e200fc53482110f6235b40308a290e4a1c9c53587150d021b9c1268b49196d084603e8a15013e245458f8061145200fc3dc87b51a360e5c3928a6b05a238a438286810dce163c0278355041b352c7d4419ba0d21b9204fc09714da0c6c0388a671c222c2c3c18a4b14b215bc6688a3b13fe34fc66c407d833601f40f58c7c80fb01c403e8325013e24b45ba831c813f018451482cb05f20184514835d07061e645374061812e29b40308a15013e0c5c18f89ff041a0b2438c8c7c841b025c5368061142a07ac66c40eb85923b245fc8746813f03ac537809714da01c45338061142a027c2b5856f149628ec10882871e9627fc34f8b14813f025c536807114ce018450a80eb14de00fc1ce83370f6225a41068a4b0f06245c48a891f124227645928867163e23944018c8d132e1c946b68c7d05920c9404882f103320cec03380690906027c12c83c506ba0d8417d88071c7626747ba8a6a84b30e744c883c3106e1fcc12c8e6486770c941648ec917f21cfa178c3c7079619241ae836106c612ec17d88070186122c292420d81d629bc04b8a6d00e200fc3d88783122a2c7c4cb8d6d18fa025c5368061142a1a7c7e940eb807e0e7404b8a6d00e2299c10683651dca386201fc79f142a2f0c534803f14de03ac48b8b47169e28a4538879f142a2f0c534803f14de03ac48b8b4717b61d72041c0830d3a4402075c20d012e29b40388a671c220c74525855b0ade143435e8a3b067627fa01fc79f142a2f0c53488e91d920bc401f871f01d6143a037c76b0d3e1054037450f8d0a1d9471d90b9064a325a178ca710f3e28545e18a6911d200fc764871f01d617d43bd83252122143c28a80bd019e325a01fcec90e3e00fa075c76d059e0bc407548e9990a29c2466c509029203cc3158554912f225c40b475d85961dec19283ad17f22e3c697830e84c72c94474851d0a4a1d7427b80c9104e1fe413182650d2d223e28e91a50a4920fe06e9054842308440a0479f8a5629bc538883f0f3d2186341888e8fbb36cc8fa44658fba119241fc6c900e2018451483ad0ef61f64791890916a61f3a3d2c7d911991e7e2958a6f00c228a4538834b14d5162e563879f0b15178e3d6858b976e091467a45658f9e2b9c566434b8e6a1f643828c3506961f3c7d483870eca2b9c4d3454d85821fd2295c52b012e29b40388a67178629a42a68b0b063a29647cd855b0ade162c51d454d978629a4295809714da245c5a38aaf0dde1aec672452b812e29b40388a67130e292a286c07114ce025c536856f0f8215944828a3a88db14348d843fb8b2215321b6c6f906da24a21d8cb49049a2e2a1a8c1f31f96092c3b9431d812e29b410687828423025c53680710a061f0418e8a6f041a1e0c48b8b4704221dac55587950f322f7c377835d142a0b340f2852b0d4d0c7604b8a6d00e2140c3e08f9b042229ac533831d14e20ec448a8350876301c461c8a66828b178c0a2431d812e29b41fd8f9b20021f6450a8bf507620c721fdc09714da01c47cd8a6720022c2c50a43518f062c2c2368a14842308441a883fb142a01841d68a2888db1dbc04b8a6d063e32844ff421186a20e5c344807114ce025c5368a7104220934106846d0f4a245458f87b70e4a1b9c3818cd88f4b08340388a67012e29b43c1855b0ade1ad451d8f5914d111b62818f9b0f822d9a108c09714da28a41088cd886a3025c5368cd90d12008c1088a291a2e440c0ad8ea3107e105465c421186a229bc381846d13aa07948b78415042111b60308a1486a30cdc0388a67012e29b4106846d122e1e0c35d83fb0ab615943818351179111b64588a1507f7025c5368cd10d6a1f1c4ff8adf14d10d461a88a3a82db056c00f407190c22f0c534816d14e21dec04a8a2907f63f4403843fb82da30a4538416d978629a4430809708da29b435d86bd147627fc1fd816d14b216643d289d7142905b60b688d9947a309a1fdc8d914d605b4496892716ea2c7c1fd8c67072e03cc7758db491b32184106809714da11b446c892d16ea0fec35e8ba313fd23665e18a690e061a04430819b16ae) (q (ReplayFast.packedGroup 6 0x14245038a1d22461e6463883191e3a24b40cc8197111223844378dd10c821354407880d100e220c45083a716dd01e60128735023a29dc2ad8079206a290c07985690492294c6f687730c562aa41f58871140e43343818d8680f300942ad811d0e6a1dec0138079184603cc55187d90492281c545842b0852052406b87d50a120c5472f8773143a0a6c18b82ff1cb61a046fb4079804a156c013803f0e6a04743bd8a61152613e46848a7f00f22b7454583650f3224b4337883d057a287435c8287140d01e6012811d00f2030c06d80dd1a8a28741af82bd030e27843ec8da3073230d203cc025023a05345038d0914fe009c01f8a6109f21cd43d8818f0ca605246ca84c7143a01e41928d2d037e248a0c7c025140e29fc3bd87d90f8a2a2c1b28799125a21bc48d8a1d00f20c948518d2c829b0ca40a64187804a047418b8319140e2aa40a6c047138d04763f0857e820b10141f7409581fe0eb4168877b004e04140448095062a40b414d835306b612dc0ad8020812b03cc082877b004e02341d689af053e3f2c04a8db2820b009416883ad023a009c082814d01fe36341688027075a0474082814d01fe3cca0b6c02515162a145788a7e829b0eb43bd83291da9041656781050299047608e8025202203fe1d682d10ef603fc18a816d038607cc14d820501fe04720b6c2d1075a1dec07f831502da070414d834d159d05b616883ad06b6056c3bd80ff062a009c5d3811d030e063c1028773004606e40b686a9011620442ac8553088610ba0c7c0ff023a056c5d3877b012a0b441d6830f062a023481682a3052a2d240e387550d5212640c784ed088242a20e3c2f30f0d063e24c89bf09d9061e3bd809505a20eb418a8187040a0a8c6d98fca830f1dec16883ad062a1a1432f411d8ef60b441d68329061d03fe1d682d1004e03fc4a3835281ff03fc1d682d10ef6009c082829f1f9638346d991b10a961a0c65b4105959e09440328d2e81ff0eb41688027020a091c07f4105a02e05b207fc2d1004e0eb408e8785064a061c30f8fcb04820b4401383ad023a1e1407780ff020a071c00c418781e60b441d68027023a1e140e4818f1f9608641688027075a04743c28317034e038c1968783122e2d1c3cc835d171e1cec0c38018865b0094013803f12f22a1453089ed14ee13e46bc88c317ae21a47eb85a90b4e1be4367887b19f602b40bf4219804a156c5499035020610ca0c7c02505a2009c1d6811d0f0a0c5c071803f0bda063c3b98019064a040c08281cf14c228745ef892d17ae35e46759034839f009c01f87c10f0624545c98d79181e284a0e4c025075a0b443bd8027007e2a2c0e4832d1f96073c0b682470382187c3b983150f0a29e483d8a6301c60c94194810918a2374a0e7c3ad05a21dec0e7831504322b3c14d835a84330094168877b039e2a2c10c8c431b9908663bd82d1075a073c1968fcb0392006426085eb06a6056c5d382188bd70cb47e581c9003213043bd82d1075a073c6a08218839f0eb41688027039e0094071832d1f9617b454583ad05a2009c04689af053608f43c283170c9233f48718d2f02ba17aa324c027075a02344d7829b0f0a08f4324832507291926012832d004e0eb404689af05361e1418b80e31f9617b45458169217217ae079810505aa298c7478a54865b07241d682d1065a17ac3248f15159d19260138d2f00ca056c67b81f28bd70eb4168877b062a1cec4f1432d83920eb41688027065a05b61a9816d06b50cb60e4829f0e7600620e3c32d0302071c00f8b8e8b370b040bf41c9875a009c04580890b36063c0c389af1f96470c55c845d03921d14351459b804a1dec16883ad062a2a2c2cd8b3703fe37322cdc2d100461dec1d6830f062a02241948204809f1b9c02786e484330c3c18a820504321d522c9c0cd0181161e3bd8c7a8b0700945458a63036a04222bcc6872312349a296c085032206342e19183018114ae0428b61169a2ef4343813c8a4b092c1d48ed88993011c194802709d6165c30f868b0cd2198422b8163093e18342f444c3804a25e45188a850246047c0bf43d9883a1abc22887bd07e224ec45c8cee8667164421940438ef6009c38a87d9118e30cc61a8f5b02d21db434285e50086314c6794087941a28cc60783c2810326842d540259632497c36180810992493c1998a11004a021c1ec877f007e0cd41b0808707b2497c36188b1118600940408cbf0b0e166c2f58d7d21a10cd62f98e188667132404383d90eee0ccc92f8d250d8636940408025146e2d3c01f892d17ae3a84524833509851436013803e89fb1b644db86d683b708bc0ed43cb911624ec77a83cb16d62e1442044c9a4be493c361808116322932261d25f0d86130c04383d90af232fc5d8924f2429130e04091fc896b04841a2445d83761d021eecbeb046d0d5e434817f0b4d0cb626784c30cc50cae16c86e11a750c9e059878c839f2b3c697806502b63e5a0c0c169072904760e089470385038641a8806810f1ddc7268086815324448958356810f0cb43bb8025010e39a4195818105a2005485c86870ee20f8c6928cb911ed021e054818124be1b0c012811d07ba164c3618081010e164c040877701c2160c9028b4519162012070c77701c1047619b80250302497c92786c30102164c6a785eb14a227ec4b0803f0eee) (ReplayFast.packedGroup 6 0x14248914241804a25e43cc892d124e24c445c88e504de36d4284851d140e28740db8942830f009470c83c305a21ee41cb889f01da0d2c4bc880706ee1e6449888e50c8236d431984ac81370094529834b12f21b2449c893f168e23945ef87950f3219041bb848d137a1a441314093804a29dc5458a5300be0d844bc86c9152629844f684f1069638641e18093007e03f41bb809b0906201c5ec811d127624e44cc88b9168e30b4677411d81da227c40740fd89e21e64638892d124e065c45c8bd7163e2d8c28f85411c8a028e44f8176813700944bc912306ee45b41cb87b90dfe24ec49f88b911ca33bc1378641086e12ac03e4093804a017c1b08e190786226416887b9072e2dfc3928e29113e13c45ec83310d8a337c4118a7f01fa1a043818799009e3c9a02fc0250d921ec4013803f01360474136805f0146217c549834d048225e453b8a8b14fe29844f68a530126243c1a582ff07e2061c62342418f62217c013803f16ee43240128a9308322ab41208c0f07e6238448b86430c821e0c1e08799125a249c07e88b910ca208480685a7072209bc1e98df48127009454987b110be009c01f897914ee2a2c53f8a6113da294c17f834b121e290c0c3900d07ee092447188e117ae2d1c43486010f3a024c0df4249804a25e432084d307e6011c4618451083a259a0c3c8b5164a22e45c988e1125a1804320879d00f9028e02f80a304da047404d8735030e1a1c283824921921ad43e08c0f21222862124c0250d0e1b9423b84590046009c01f8a8b14fe29840df80f70cde13e44698859009e2c7441e893105763bfa0c3c05f014609b408e809b0e6a0e340c3824900e21dec2d983ad040a23d20c3c025071a009c01f809b023a09b402f8735030e29dc5458a7f14c2448c50e866f09f21e644968bd7107a3a8415e8a4307860ca40238591138e3f2a0c3c38d0136047402f87c1039e24545c98186839f1e0c35a831b1431061e1c6802701360474136805f01461cd47c480470b220e9c0e786e50d1203440c341cf839e124c27343a78ed63b34372840f039f11f425e9260830f16440238207004e00fc2998535081e179c26d8163062e043407181870f82303c09b81ce871b009c01f809b023a09b402f834d071a0a1c7c4438d804a0b3c5458a61004a29dc143883f14860d746998ea086a300941439034869b0094808434b86f20cb60cc8c7085ff1bec7eb8ad511c2121432041259af213e40558e2b108621642d4405f80be049408e809b00f10636551911280f32a8c7c4405f804a049408e818d14622a8c03c805e831b049439a8fcb0a4a1dca092c0250ef2028c136809b0e6a009c01f8125031a1f542f682ff04962edc37386e906ba1db422c8ca7022e16ac42c89311e661e6454542ff831a026c1368509049300941248f331439092601289ef21ea24b44378f3314fe267c518418d824a02340518735004e0ebc81d829720e61a1c23e84910ea904963bc87350ee61f54092824900320634051802705fe3d5c03484910f110bfe3bc87350faa2c7405186e50dd23d7c3b583eb04d2111c3aa424981461cd426284bf0dd21d541348cd2824b1dcc3bc87350faa052409280f30ab1049605187350ed62d245c586e5048612f466940e181c204920accb4721e903de0128a8b146206fc4678b4e81470094013803f0136047413686ef02b203dc051897914ee2a2c53f8a3114c227b43ca807906ca19bc27c8fd718e224b4493883d0cea230c0cb82c51a6e35e4095c0e508421fdc41940a38f8243243ca892d16ea1e0c436831b1e661ad451686b51f1225c455d8a731432028c1438a4e81ef026c07b812b004a0564518809b14fe047403c805f0d722a8c503412b82561dbc06b82490b0a3e22124ca9d08523e22095c7790ee22d240b98f3281ef35143448687019a1a2434391b11a8a1db434386890ed61cd43bc80f70f9e1f343b98297180e047409582490a5e0fac22487588257161424e40f78e6a04746a2876b0eda1a2434380f70dba1de404d874905fe18ac268842b2362154c2ad8f8900bd03de07b812b0b250bfe01280190dbe026c39a83b31db240420accd450e6a056417f811d0f821bbc04d8735004e00fc3bd82d11f960eb42f6832d0f2a24b45eb8b750f060c5c18780e31af221b2196c26d05fe026c86442ff804a351404d873514fe0cb433782fe865b0094013803f09f2056453042ff9a8a1cd417f81599f960d440ac877285ff00941368a8b01361bbc08e8027190200fc53b8795126223944938865125a2f5c53f83371a8a051c39a86c914c227b40df85a9015a3f2c4bd86b91486281c0a686410a7e12142108b28829b156c0a6426d8e0a30d43ec8da305fe1c141a58735004e05a41c6827304da316c7ba868717ca3e4217fc7050fb20d2c39a90130f523c447648565092a3d7a120c6b51575086602385971d7d072608f8806838f3e240e1c02516b90706061810c813732e404d87350e061a04372802712e6131c7e541878b0629e204dc6810e6a1c0c3728187004e1a8c04d8cb8837f0094013803f14c213e44f685a6831f153c3aa41878e06394202fc0250ef21cd4013803f148629dc61187d91516061c3ea8fcb1bda28c452983650f3213cc49688b90a3a0fc48ed805e830f00943bc8c230fb22a2c3d889790bda1dcc3e28aa904fe))) (q (ReplayFast.packedGroup 6 0xe440238a0d173e0e7449d893f17ae239435a8a190afe284437f8e03083a038c22a8aa109a6342a04ecc1f008e1dec63b8aa3138e2e1a021cd75008e0c5c2ad85970b0a164450b8a13142202745108027007e010c1f681ce813b16145098591142213c42cb8a17026e156c4aa8d75062e027450d8d1b0162360c49d893f01c602ac5eb8b7511ca399c0e7842100fe283416187f1105e17ec072407f8e2a108415d8c1f066e0b1c0d3807f0d42300c35184071f52088422e819a80ff011c3b28683193208941cb83ab00fe13841ec409d9aea0c5c04e8e7b02c71c1402386811c1e32e460181df080e3ea411090b90f5a03340b1810a813b1c143d885851426164450884f10b2e285c09b855b141a2e7c1ce893b0dfe2f5c5ba8e03039e038c35786ad0d02383c6b78c031b72077c04e82bb0442033431841718af200d402f90dd02e2165c2c28591142e0c9c509417182e200d402f90dd1aea0a74506834f173e0e7401f85ed180a30dc50988d9142d05c601a805f21ba15e46ba8c1f040e24ec0b88b75142e2a8c0da81cf14261c0c46383278aae284214ec03500be43742bc8d75040e0a7450b8aa3036a284c60a8b8d07720ef4638429d806a017c86e8d75183e011c18b81570d1613ac176829d1426214c13c8427098a132c1938af5072e149c6028d03007d0d3e01a80271aea307c0238317069e2e7c2f68e27026e1a2c27582ed10a6115c21384c5240638f482c841a869f0d3c2bc4171853a35d418b893b127222e45a386bb141e011c2cb868b10a6137c2cb8d75008e00d40ab8a130af20c5c0b8845507e2109c26290f515ea42e408880c301a2284427885610a410c9e06b831719d242e41938110853b35d418b86bb141e011c2cb868b0e52214a0abc0f302e62d246138bfb002608043e48565053a0a943b680d707ce1bb201ac5791aea0c5c01a81570efa05cc5a48c270c32004c86e8d210fae43dc5064035806a00fc2bc8d7507821aec5078aa30bce284a1e0c035007e285c50d85791aea160c86e8d1d0be6164c49f8805154623941e08a0f0ade190a2c1ca1b012a0564461858321ea249c4328a0d142e00fc33b89551426273409b900b248e26542d4842105861bdc37c89a08bcf285c690809502b2230c357900a82af00d46ba81570bce34820abca131aea055c01f4627942217ae4638a0e82af055c51085e78d7616ce50784c9983e1f84264415796fe24ec35d8bd7141e011c2cb8157083a3b020abc6030f0234da01aca1b0af235d418b802721ba00d42c98e5d008e0bb427585971d7e115c30884c5099a09e484785bf0cc6055c03584111cf5164e5098391142e12c42ab893b14222dd435d81cf0afe283a01ac0350b072a8c72e457f918e104c2c88abd12922e9a2bcca1f0636098a25fc4cd13c61d0c1528314888f156425f8447085d15963be80f306520c422a5c6830d0a46c2297c0f30f9114b68d88ac28a570a5c18a4025804a390a1ccc025073112e601284b88a2300945bd4507804a27b2268c025199913060128aa88097009402542d3804a0b4a25bc025105112760128ab0893300944f54487804a189a242c02522151126012917a888700947004437804a448a219c02515290f3e0129066876700946ef43af804a40d21d3c0251c650e460128936871b0094503434d804a29da145c02512f109be0128a8484db00943f54263804a2a2a125c025148509260128a60848300945494187804a294a067c0251439026e0128a7e8127009402f8a7715160d84049809b0ab6033c5188e19066a17b4713803e819f00940498a5314ee026c02f855b15160d84067803f09e617cc0c3824112722d1c4348bdf0f3216a450e835d022e0b2c2898d49169218d42658a9c8483009453b803f0be60cdc3dc839705a214242438a1c830f0d842f982411c52061a120c3610be613cc49c8b4710d21e642d4835d022e144c0c3cb490555033e0128a8b00be0d8428580cf22461e644938b1f055617b45b08be71c521ee4125813d05b20e5c1ad40cf8a160b2c480818717ce04f40678e20830f2404165824916060bac6368186813700940498a771516017c1b0809b0bda17cc01f850b04821c941758ab1158204ec1cb85c30b7a327423986e318da3acc8914241804a017c53b8a8b14a6024c04d83610be600fc28585ff0bfa17b44bc8241125a249c45c8879049228c4558839d06ca098c13781170b8616f4136847318da069c035814705161ccc40b428b906e250c09380a50a3d09be0128a310a160d0c1a28761058a0b0c145851d0efa494c02583f714fd09b628585c30a2216f423982cf18da01ac06991b10c61098e0128a8b14620d9402f8361073a29dc2f9803f0a1617b40249067022e170c288877d02e646c455191368493142c136826f15a6098c1248c6d0302144416c835484df1a2403889ab049a0b5c811813506b201647e0424995a6098c63681810a220b64124426d8a160b2c581890118da098c2e1847322da3cfc1244263826a15e409e4249969a3064288852d003109060128a7700be0d842f9803f0bda024c545897917be2d3c3cc8a1d07860ddc1658b0312020f3c6368a7f231a26a413f852b0032061e560813b0fc614b204dc02514a6017c1b086c91c320f0c04d80ed0f72227c1cb82d1194a01ec08e881710aa061c02a823b0482) (q (ReplayFast.packedGroup 6 0xd8401282bd019e0b0c19b82c5057609bc338834d0516323419f893b127e2f5c47283b70bda141c285877d0ee2038415585090ab2161459a83ea876f0d841ce833709b6142c129c77d0a120a841db8cf10d6e094c12544db8a2e0d34145824904821bfc6fc84211391038607180f301c10cfe3b085f3132e1b7c49c40e1867e0922001c68d090a061c137855d06c21bbc00185050b9e1eb41ae80e107860e74633893910ce136c29b8533020a00fc08b83cf1d92103c03b44db8a0a120411885310d6e164412544818b7642ac01f42319b2e332482985bc820b365c2498c6f218616f48b789bf02b6335a070c5cf0f5a14147d48ac900ed02061a6826f0962092203bc6b70495000e346848504de157437a86f3069a1bbc04084ff00ee03841b085f3073e1ef449c88691282200c47c893b04fe00641e1818704de0a2c1688449023603bc0678003062e0c6472f830b071a09240ff84f918d22ae2070c34d06c217cc1cf87bd127221a44a0880311f224ec1e181870516022c08d80cf00060c5c18c838d0d6e092c2c8860d070e136c3d6400390de19c400189cf0ff2202441d864b020a038208dc2d107063442082c59b1079038603a86db0462192c2d58885107901de27f868d090a061c040834d0aba0d8413786f50de619c408d826f0be61ed449c886908c201dc1e1828b0b4e16ac082850103320382082c26f08c2129c2f987b5171224e426a886911f2092c2d385ab0db613bc27c81170452092416b8fa909020d643b682d90852041208dc4ff069a15741b085f304de1bd4379828b1a3624e449f886911ca26e43918b890d6e01f426c88ab115e203c449811b0b5213e42b947238332065c4e244ff8aba00941b04081869a15741b087230aba0d841ce8337069a17cc13786f50de619c4145886710d21cfc04086d309fe1cd2040c55d06c20d342f9828b04de1bcc37a873f11f221a433880808e7f21a42f987308e6b16a43878d6e89ff1d842d2834881031b6c2d3823509fe0202398c72d0e5e1b2c2d58121023e271225ac6cd096a2672391c939186d157634684850dde1f642ae818717ea0e64619471980da09022aec68d090a1c642ae806d04911c6628685170fb21bbc6198c3502d225742e0455d869a157413786f50de619c429d85070e7a1cec00c87230e311ca635c838c8e47143427c826f05162c94434887b0dbe30ec28e8e9905760f0c05389b5022e069c61747198e7a1cec00c834d0a1a157427c826f0dea19c429d85070516230c47081250d22311c59388b5057621942d38e99022e1c3c61781a71bf205fa387c3c30586130a36fc8690dbe118c2d346ed8ea21cec5f68149020d1b8621083f713c91b7e434887b1d320b0c4d046278f462b622d9ca6304c62b2c52a4159819e056473d406d8fb201b45c341598c4e056436f85b284ab0adc26b875304aa07a41784255853e0952293c527174e231a2d9c0cf0d7a1aec2d989f48dbf0f640acc50d02b21c54642896f19e605a403585c104ee38dc6bb4159819e285c0218a1f02b2245c35e86bb1c2227d4507857f1421189e02f80ff0d1a033c78c87d90e2a1e940218a171212189c5088a13026e1e0c5658423083e1f0c48f842111ca16543204627942e033c2b5856f0c4d054627c891702a21bdc7eb442d8ee603ec8d88c95085a006236ec4f312b51b1615e92588543024415085088d87068c2e586628ca7163428286528ccb004c46c4003857e000a31cc7370cc9013e038804e833b0c940ce450f8d06143a31ac0651b75167e2cf86388bd3167c31a45e58b3e17a22e0c59f0bc9007e2cf801e8043167c01045158b3e1452240c59f090111f62cf847c8287167c0a1403f8b8200fa2ddc5bb007d16f62de803e8d5b432c01f413d827a00fa099c133007d17362e6803e8ba3174401f45d58baa00fa097c12f007d16d62da803e826b04d401f413b827600fa2dbc5b7007d173e2e7803e88df11bc01f45d38ba600fa312c625007d185630a803e8c23184401f460f8c1e00fa2e5c5cb007d17262e4803e8b8f171c01f45c58b8a00fa23cc479007d1886310803e88f711ec01f447388e600fa042c085007d142e285803e8a0b141401f402d8bde367a001c003120d005e01680168d3b10cc807468b89e632c2332c6811b6d02662c880988ca71f9c46a418d831a09020a6c14d075d009e013875c8b2b122c2ca464989e62bfa229c77d08a518ce0148b32844b035c112463181ae355a315c3251c81188e2cb844c83a700ac0e945e7805a26ca2e1c06921fd16fe01689b08b27004c82d40eb864a03aa287c2cf0a1d163e29d890488971a04225458385a22cc2218c3230861149e2c88d4c87db16344c943e78ef6310a1a8c35104810b5e2f08ea8828b0b5c0a2420f8e1e083a1ecc7d919510f06332834c8773188c1e143919f0a098a1a7d15b07850c9e823826e858f42941e1429da1ba0d820dac3df17e1066e0b98b4917f5010e18d804282e336d43f4856482c743a43da87250b1d02762df803e8087010c72e407f8b8600fa021cd75183e011c18b8171008601fc34584eb05da1f9c42984cd09961d446e182790cc21c145e0407f862e35d40b88043013a437450b8aa307223054509819b1cf625542bf81631422286c2788d1b0162360c49d80e301562f5c03f8e6683372a8c5098a17182a) (ReplayFast.packedGroup 6 0x2d240fa8b79083a14b4341840718160fba0a9cb4908da154a02dc6ef0006026c342865f0006026c37780270a2e09041a685690496016c1378685034e0d843b082bb0516135c35086a30822077c0f2806b019e01240a382c1078603cc18a83972282319c2aa8621127217b41ab405b86c20d3401385690496145c120855b0576000c04d826f0dde095c02d826504c21bbc6338941100615241e48317032a1df40798aa1062200544088ae080b70d84120855b072e0e746da83c30efa03cc28483151682204435481f1153a43f47fe84bf08823cbc102402780060b94131833d06c2009c04d834d04de1bbc190815304ae097402d82fb0ec214741f8851f01860aec3778c671282200c2a4831705c2033c4c182fd03d618aa02dc3610ec21d7c15d826f072e0e7c1d08db50efa03cc2848315019e07d45a082bf0582009419f88b500b50cfe58f88ed15de32945bc86db07ae012a190c7610ebe0aec13784830912123c28e88b5163e2bbc0128c67191a1b6c1cb83c3046f08a47d4835282a70d841a6823708be1d84145870100ae23fc481889103320cfc43b893b127e250445c88e51006147c6fc81530bfe17f41e383c9102e0ab4190445f86c21d841458c6700ae24ec45c9178846f0d841458397073a0e7c1d08509019e0b0415f87610ebe1c0402b88ff22f22134446899d101e22d411b845f15de1b6a172c33d06c2009c3b0834d04de0a2c37c82e5057e0b045ef892d124e24c445c8b1f11ca45e40768c6703aa0e7c49242e586c209bc06783250a120b9440c448d804a127219ec0270006026c19e83d10877028c06743f58d7e092a1e8c7930ec21d7c54d8371812a0f0a19ec027052301b413140a3864a1372013c7610576000c04d834d0dde092428384ff04c60dc406780a306c2009c45c8bd70a3e14742a080c307e2038c4c183250ef6325a013c50d019e1d84137828b1116234c47185a90b4e0dbc05686cb0da6118c230802707861c3c161833d04c2152402587f1052221d40fc8320804f0e0c01340a38006141c2c3850704921d841a68bd70a8202ac1e880a300650f465eb853f095622e428e843b07a216521b8c2630a0e09243b0834d057a0f0c1b888ab0ae60d841fa848d0aba24ec45c8bd70a7e12ac21d84d8891b0b0415e83c30ae60d84051850704920d34323848d17ae161e49d855d804a1ed2246c2c1057e1d84145853f02561502051c2490ec2238c46f8bd7163e2d8c64980a287eb12342478033176633ba1b8c2bd0786141c124834d1da20b0415f82630ec2000c137828b111a0fd41b882610aba0d842b9c7d9170e2d4c2c3455d8a02221c2ae83a1032e0f222aec82d01ca26743f24501963e2d8c08e43f585820afc2838249069a0a2c280850d06c2015c24683f5176600ca02bc05712061c02280c76102fe169c46988b917ae0f4428e44ff8a0e09241a6826f05161e4c1a589f109fe0f0c280837501fa02541b04501819e13fc1e1879304de0254192836105ca30ac396811c89ff1d7c15e8100811f14240488f3d011d028e3b082490a0e028c2a042e58ec21d7c49d893911722d1c2d8851f0f320b940674155804a126201ec77d007a114a08cc025100900864328e16802f1d842f98bff0f69003e09e85b70d061dc2001c00f0ec20464001826f0aba0d8434684850dea1bcc338834d05161bbc0108155057e319c49d8939128222e443788f111f2200c00b82e505c2031c31983cd078a0f1c4058807133a215457e86db08be0f5c391828316f113d612085690496121e5518728802f1a3428b851f0a4609042438695002e2a8c18c838c82ab033c0aa8325019d10962e9806a82ab04641e1868d090a1bbc5d5838304de1bcc37a855d0006003c01082bb06c20be46d78129034a05521b9cbbb18321172135c0ed16d6205a0aac2bb1b5e0e0c17c851702aa174c035826b03c22eec04285b503e22b6417dc8b5163e319a0f8c55b055609020aac2bb05f6030c17c87610a2e0d342f985c10f7201a449d88b917ae2b6429180e10ab609042438aa11cd60242094c08908ba113a010c2bb07860d84346826f072e04a40678bab07060c947a38b5f02ba0be417d81f108ba06ec0758089016600842e94129872e145c3b082bb069a0a2c15f82c102521094120412987420e7c27a8723101e2034403883b22f2031c1b98b251172055447081290be637e227ac72d0bfa1ed449d8939117223e48bc880b100e2154446823708be2ba2212cdb50e51003e3948003001e13c412481af954601da007c55d06c20464001826f0dea19c441e893b18ce0d841a6826f004a360c2fe85ff0bf219c443d88ef107a23ec1f5839f102e204c427889d09ea08dc0d7800f16f21adc21244f5902e22043388ae9182e003c1eb87af16f10fae1a683b78be613cc6c1433f81da26743db4119800609bc2ae86f50de604641b0834d0bfa17fc2f9833f04de19c4145839d004a319c49d8939107a2a4443388f909ee0edc119823500950ede1a08c1706c63662129c6250c42006208cc26f0ce21bd42ae80030de60cfc12980cf051609bc1a68361004a0edc19b90e9009235cc1ce835f0c5e24ec49c893f09ee13d44ee844310ce23945518341049608cc11a856918221fd408c4253866e0d846c184ef09e2094c12443b789e620f46b788d307460e944f485a6867f))))) (q (q (q (ReplayFast.packedGroup 6 0x121404d83d90fce172437986f506c23c6487d87a90786033c1ae839d057a0dcc00f4193860a000c3778193033e006407d85dd0fce0f643a1812d036a1d5c32b89df03c715441f4842e836b09cc390419f80061f9c2ee86ef0566067c32b875a833f17743f386ef184e03cc3b78b49033e15440f181b51fcd064e00186ef032600641f38361004a1274168844901e6067e3be831504060a8c14a8b490aa6196432b87568327000c377830508760f44131826f011203ec0c985e5093e067c3f081491c8e1a820cfc2630efa09bc1b08025093a0b442248315061e07d40cf8799125a23c45bc841d102215620cfc35d086e34a41918c790d4d064e0b5828b028e067c0ae89f1032611241da83c306c2267487b443b80d201945f78c26884b32f43a843ef8b3a148a182c0030dde17142ec8f6b090a37b418243e782921972182c5270496098c12483e70d6610dc5aa83610fc20c141c783eb84aa07ca1f3c725004a0d840a483dd8fc21f4a1e8c5c70b9601aa1ddc455099a3afa127c4e3049d0ede27186110ccd0eb678c800286932dc42758be2823f1d9457c405789e6015c08f837310fa234c1a486d30b590dce2798a91107a19fc36886cf134221fa00fc87d1276007a013c5c90f4d007e1a183410242047c3668233100e1efc302880e800f13046f6400384de19dc00383610a1a007c001809b069a1bbc17282f104c6009c124850709f2207c421892710ae21645ef8b4f0f323a842d480cf07860d74125811705960dcc71b4027800e0d8400182e5003e1bbc04d82f1012a009c102829101ae46c41f387731bd9009e13183c306ca0e3401380cf06322e740e68e3710c20cf643190e51bd90bc63ec896f07323212172c26f0cee001c1b0850d003e000c172826300da07be1a6818709e609242838443048207bc33c88e318ba311420f84230b290b961a6800706c214340c384f304de19dc00f800305161bdc17282490a0e09040f7867906960eec6ff830685cb007c003836105ca033c001809b05e2023e192808e85e3033c0bc809a85cb14340c3826f0cee0dd436e41ef84822c9a020c041062906f635186a1122219f424f87a30b8201940ae81ef037a0d62093c2530b79001e00381870f62007c001809b04de1bbc01282e5067a049c17d82f104da0eb415a8753054a14ba1d6c1870f62009413782fb01360cf41788263076e09b456d82b704a20eb41ae8c9d07930e5c75543b78522026a1d6c3ad193a0e5c63143ad8136495421b42f18a1619dc190829106ae17b41298d1b056a24e447c822b075a17542e987a300d607a411e82f0875b1eb401f8fa908b2302c24886db05b21d5411482a506b508ae2da813d0f5a1a0c1158fa886af0a4419f8135027a1a0c60586a10442127c2dd433f8b7a01fc2ea85d3181611fc8fb806b097a065e15b8474824f0f0c001809b003e001c172833d040e09bc33b80250f62061c1a6828b191a0e7449d893912822a4441e8867100612743c9812706ba0d7c92a80ce824f13dc1a083430466097411a89350fea217447f883905621c041e48053032e049a19ec26f07d6061a172c007030e09bc00f800301360d3417283c305f60edc285877d05a232dc58d86830a96114c09e82fd0b7a188412984491fe50bf63be850b163632dc341813d05a2152c060832d05ea0bf46b2432d8a160b443be8cb71636003c60c8ab904a63f8c03f842b10e10c867d387a905fb174c7d442fb8492141c6e342e584de007c003818700061ec404d804905370c941648677069a0b9449d8d1d1a36141c3be850b05350b961648443107a1df4277829b95c200f2148c68519cd098614483dc840b1a0c6354007800609bc00f8205069a098449f88e51272219c49d88f117ae098c04d86ef074e001c1e182d1118e092c14887ad1f52105414d824900b6107c35f84ef16f20e347f586a103ea0ca43b283108537140c6f242918496173c0a28ea1028209242bd8cb701e63fe2003c26301361bbc1ce82910d3e33d4067835f02ea0d0400381e9045235dc1784291873a098c04d834d05161bbc3d6835d0682231c119825d04960a442ad8563075e0b54741898f0efa035c57080d08523244c26a89b8846f120c11b8dc0840b09bc001809b069a1bbc10280cf17be249c58f8261874e346a102c8c704962b440f9c6bf071907c64d68c66810707ac5ab80830d5106ee2ea842482ff04f406040f7827a00fa013c38d07ea104c731401f8006026c1a6826f05161bbc013818704c214340f98507003e098c04a86f9078603dc46382c505860d940bf83af0659007e15d81f10ef614341d682050ee205047d58145037206ec3d6831506b60e1c077801e840b1dec341868521720c3c18a8329040a0a8c3ee41f38ef60aec281857b10c619cc6f680f30996033c3b98149057a0c541e1829b012a07cc65b8fa9082a2342130c027030e0aec14882610a0615ec3be80f31ff21dc2148c027030e000c04d86ef118d0986124834d004e061c1b083a70ec209bc02d824a83e30f0c15e83fd019d016e2588b1112f5009e001809b004e016c28b824108760f44148405b804e145c120877d06c21bbc001809b004e156c28b8241069a15a41258025057609bc02d8b4902a617b43da893b11e207c413091b10a5a10ac5518091062a012422483c284c31a0c68a41f18482) (q (ReplayFast.packedGroup 6 0xad470a4039803e000c3778953090a00e4377801f0006138c046811512a6098c1b080250ed61a8c350845d07c6010405e84d705220ae41c687550d7e133c1258c0300d6165c8f140418ed61a8c046811506c21dbc3b38041102231e40dc8249042a2d5c042830f019e015e1cb898480831dac35083e309c604541b0876f0ece0c541cb8b350f6e24e45a38041071a1afc125852718061c4c02b851509ae184403585970d85015e3b780bf18fd01063b58b5717be033a01cc003022a0d8401286ef00821f9c131810300321d0c0ae8263022a0d843b787670ed61a8c22e8155078604a480b82770072015a0aac76b02aa32320aec11506c21dac1cb84490f6e0f0c0aac93902aa22c412580cf09d62d5c5b8878882071f9c131811506c2040c1d48297054a0f0c0aa824b09d61d52081c7e704c604541b08103049605541e187e70ede1d9c3b586a304060a7c151815d0b05080e3b586a107c61f9c10184e90e9e105c0a08247054d080e3b586a30ede1d9c3aa8c1d056a0a4c14a838102bb0d6c18682f31d71040e3b7876709d605743aa8295062a0c342cb80f302063afa0aec76f0ece0a8c18a830d0b2e03cc08183ba8083000c00f86ef0082057410189510495080e3b787670ed61afc1c686a30d42312c0ef83e304e907b65a480f321a505563b581551919057614b82a50ea5010608a87a704c60d84012876b00321d0c096824b00820e5c22487b70786055649c88b1019e2d5c0f94041822a1dbc3b3876b15b61a8c350827105720f8c10981df008104563b387e1158a04540a48d6080af022c1c7839505a2112466d403985e60c3a00fc003007217743f3801f09c61bbc7a186ef0006007c01c826f00ae0d842e485dd0bb2061c01281550c0609243f3819f1e32092c03b83eb0135055633b8257051602a478c83c2815313cc1ce87bf127221a432486de8073000c00f86ef0072193c127403980ae098c2428361003e023404580030dde009401c85c51ed6055426b85928073000c137801f00ae12141b080250152196432d81ed049619dc13186f70df2129c046828b030e064c5eb803909e620f40ae81f10492199419280f31f9d07c63018e0680730a2c137801f094e015c1b082630df21bdc0c381931172009424e8485000618ec2e383d10072098c1b0828b019e10dc24c8c9d073e0e8440e880f0abe384c4f841ed84de19dc02b8361004a098c37b86f9090a000c00f84e3094e18ec14586ef0a4e061c24e819305a222e40f885c707a200e40678437093232741cb83a115d62054253808d05161bbc1c6878b1e822074407875509e227c426680c7196a113201cc1ed06fe0cb401c907504920fc406184f10a4507c624e8187094e023403284f3107a05744eb82b90eaa1334226841103930c944b2415d84c60d8487b80cf086e2f7c16082bf093232744978607073e23f4130804b08c61b6a054c2630dee1be41b084e3094e023414586ef02ba061c24e82d103262f5c05482490392092c0968d5b099a07c40328b5517c6275c21b41f187a210e413482731e82188c1ac8397080e04f464e868516e210da0e4c55f0d7e32cc1c68ebd07a102a61b0826302ba1274054850b03921a0c3428fe3027a131403f41c9893a06d62858cb6833f03cc38940a980ca0a2c2538263030e023404586ef015224e45a38bdf019e0fcc271808d0116156c07986650a121544576861681531df414582630df21bdc0c381930dde2e146338397073e203c4f881470bca127c0cf855b184e03cc33285090ed6347c05486a6833f22e477c80c70a12033a0c9c92d127607c20aec5c51bda05561248b7f12722d1c5ef86b3019d015e001801f09c61bbc5e9401f80061bbc00f864f0c9a05542e28f6b02ba015c70d861e82bb064c00941558006007c326864f0bda1bbc0c381550c1e186400984f302ba17740c9c2b30eb505763778fe706c209bc13180251a36127449c8c3d053e1d420aac003003e193432785ed02ba14342e483d102aa0d820aec2490dde008402bc4250b3d00861378677030e13c42f6800305161bbc1ec80950c3e098c1e1873d0df21bdc09686df0496230c2af8bfc803f000c0cf802106c21f840a48e470e2e0c1400f819f00ae000c01083610a1a01940a483dd0e7a0064035815d1f6d019603480650bc90086182801f033e015c1318249030e000c13780210b8e0f440c98bdf0f32033c1ae82c903da42220c9c26f04c600840aa86090c161ec449688b9091a13c414586ef05a2112475b813b003209fc11e880f0b0627c413b8f3f019e031c1f7415584c61ec470c83c305a2112475b813b003208f42c1835d02a90086278828b0c0638641e184490326033c010835d06f227c40da893910d216a408b87ee836b227c46d40218c062d5401087988327180c1ba8bdf16aa0086010892680af1a340c3824909e2000c137828b0f260f643f385c90bba177c1b082570786180c1ce90fb019e0d7c15e80570326192436888d710b60d020cfc305030e007c12484f1000609bc1458485013612dc1ec85c90bba1bcc37a83610c06064c1d683c3073a1b7c15e82c5058624e43df86cd0e62234c46b88b910b6067c1a284b50391067e27883631012179c4128d0c832720f446985a90b4e045c3658d6f072e0e741e182d11d6d007e1828187000609bc14586ef0326) (ReplayFast.packedGroup 6 0x29ea082c11b0426331476485e100de09c47e981dd075e1e0c48a8b93163e0e0c0828143052e0c2a14fca65132e289a14bc29720920a7a185ca7b073a28aa0a1c915163e09ec13a4105864a34b40ee8cc51d9217841098fd304e20374037838b070614140a185370e36041417985bb0e9a30fc6d98cf102160c2c10b894c860f1c442f0850508e616ec01f8db303160bac7e241dd998a3b242f0827100de07744a94305873a437c87441438bc2141415381430a650a9e28282a70a650bde5bf87b50be6296a179c03f1b2e16f216ac29721de29d2159cb7d0f590a9e2828481046214c2152c5ef0be6299214fca3f1d42297214bc5f321d109fe85086c121d9077606e858d12fe077429c427b967e301452d42759cc22a0a138c0dd04e109a68f4872880df3b241c185290e3e1054037822585ee14da0eec3e319c1050e2398480823709a42f090fb00ce084c16483171a5a037408d8cc51fa609d463281dd0a6e124c20490b901821d340858217044a0c2c3bd9081166a050c30985ba84eb09a42f080dd04e2084c2fa869a84e70c7c5054271881e2e42134cec91989084e1fe81c31a5a0374662859104ee3b2467a862882fb05f464140a9873a1efc0548939045e23e47e3402f8e4e19dc2e485d9030e13cc2ee82570d920004145802f107a21f447d86d71f8e118c78c83c3073a02a411a8607042500be2ee871d0fce3c642ee83c3057a00bc067424f857a0f0a123c6b9013508f68cb8343144d08ce637853684471e9c3d5827b0b7616f457391ee842b11e42dd4213878609bc00086d904661b5c14584fd08c2130c1b18de90095082e23986ea841346a45d34203826a07e44d5813c83f311ec34386e483ef192c74687f483eb11e431a869902a9074e28d8d3c8327064c37241b98dca408c0c9c47300d5057602384df0b2e35546758d3482ab0f4404280e588f218442dd40bf93e6036c24b40a788e616ea050c7251ee9010609a803e8073011c1994021812a28ca00fc5770445002e7d4835480073be42e440018dde000c00f803900820004613895304c609bc2f686190026183c1b080251a3624e4005818709e612741d48c3d05260a7c328400b8a4e15d416a833c80031bbc001801f007201040058001030e149c125802106c21f8430f873d1b6207ca010c2490a4e092c20f85ed12a6098c13780251a3624ec5eb86bf071a2b44148815d040a05541e180d719661514308813d01c611243c680c08003008400083608043145c0058249000614343f08020800309243778003003e01044a98263001617b4137868d0516009468d893b12722f5c5a38e07189a0c1c00088a30d8d00061248d1b12762f5c703824b09d61a3414581f50142107400040a18786346c49d8bd71c0e092c49c8b47189a21bc2788d830dee1be4346828b0c46104400084210392033c21b8319057e18cc16081d305dd000668d8939168e31344f8882d12762f5c70384f11b06151c00080ab07420392005c26f0dde000c00f80390082254c05f87e106c200940dc838d001a002c0c3400d8a4e0fd2005c38d07ea098c1b0838d03ea092437b86f90d1a19dc14586ef086a13ac006841d0842108c311819307e2101c45c8443014e319c49c8b47189a0c1c412800b0fea0b040508e35019d002e278800b057e3432053c3c306c2098c37b86f905160e7c1d089ad101e249c4f88b1f014e2dfc0d38128801b0a2c13186f90dee09241b0820b09e219dc5bc81f903ee080c0c9844300020e84006820884070d8414582630df21bdc1058b7903ee13c430482031b0602ac1048000841723cc478893d1aba064a104c36107420e7c13186f90cee0a2c05389f11036203c1ba86091009029e1b083a104c60de46268b55093224bc30488fd0b7609848a1400d89e21bdc37c800d0156029c1018193101e22e444a84010a45080e6ae86091a55000637b86f918ce24ec49c8941117223c45a3880316f23134104820b03ee27c4716881b014e000429141f5849219dc1458365073a323449d8939128223c45a388030d7e092c29381870886313416282c313e222342108b790412082c1e241b986c2098c37781b9093a09244eb843716aa16ec1488c0b025106e612482630496107c0ae83c30492098c14881f5086e06e46058b550b7506e60dc824883eb0a445ab92550d060d740dccb5502510576646893b127223c44588b79019e07d45ab9085179e0a448ab40bf8dde000c00f80390082254c13180bf02ba0f0c0dc810306c106e60128c8d127222c40679255071a1afc125850f017905761248953012a0d8401288470496107c0dc860316fe24ec5eb8e0702ba061a0dcc5bb03721634298866109c633220dcc5bd026a16ec12590690d7e1aa41c681e903be01ac2378128817f254c05f83c3012a0d8401283c306ba09241318b550b7616f40ad81b902521a14101806b072a2d5c3b1420380d209cc6ad847e837311bc1f0833900d505761248527040a092c35f838d052204a43018b7f127e055442b8d3682ab156c5df4129827a16f2081c77b0fa20d9c39d8148817f254c19b838f0a1e2d5c1c683f5017b2d5c1a4408d8ab6226a020c01f00061bbc242809b0fce010412784e30fce19842cb80768083026c3778003090a1f9c02083d90e8604b403b40418006121404d86ef0fce1ae435b838d0496))) (q (ReplayFast.packedGroup 6 0x2841e182bd073a009464686770c5e406449d883d022e116427785a50b9e00fa050c08d06c20114030802504961c540cc826f0cee00041a682490a0e12c402d893909de13e447c85cf0d7e1b5c1c68459040a0a4407b408d80c20234050896f190a1c5467a82771c6d0286022808d00c225bc64287151aed02360308715118e02cc050808d20da018438a806f008a010c08f886b122a1e0c2ad87c1058e05d46098205052207348d88ff90d45047e0228061078217cc58f8b93186e0b5451186811d42058c513887110c50236030806f0086023408f906c811b14142e7808d0f05047e03780450166173c28280610e2a1eb409b8cf30f4e245458f811f0bda1894129862121d20bac2768681031d047e67985050b7a16ec0ad887100d630fc2ac8277023d04de02187c10f06245c48a8867163e04dc4cb91e68167018438a88c700de01140308043016605140be87150333081419e417d8f820a943c18915163e2e4c0be81990e2a020617b80810e4a08320bec7c10f0624545c98b1f054a05f468e8199948e3a84532417d94be326c520414d857e15320a2c045078102ce05080610e2a01bc02185cf0a0a1eb41ae8fa9082a14dc29880c30ab61bc40e68b068143018403787150d7617aa030c04500de0184286815901660284145809b07860af433787d900be2e1c0368bf5000209bc2f6824907321ae427c8c33071a21ec41e8b7d029a230c43e88fb028e34dc09786af09f904be090839a8143018402f806f00c2056435a80b3008a010c286851700da1f043c1891717022c5c48f88e5122a2e4c5398a5d145a29f42f780a109f20af4609835f233e13ec17481ad1c8a223418940b38f4a0182050c1990da901865d4806100de011405085050a06080c7388144814301840e3804500de05f4067809b07860d341ce81a5014217cc3dc893b10de246c551838c8143071c0d2857700de05f4067806107860e7404d85cf054e14cc2408479014217b43dc893b10de246c1c688e702e102862e78b69080a15dc29982a705ae16f408b90370166274c097862f0d12090c05041a580de05f4067806107860d7c1ce82bd008a026c0e38507049201244cb893910ce0f3c08b89c10b22173c153803f0b7a11e43098469030a2a820bec06f00c2069473d80430a2e05f449d8939128221bc4338803162e087c15e839d06be304c1ea919905d20d040d5812305023a1c410884d111a37ac11c417d808a01840d2817d0be62ab20d2c1c7034a01842e78b69080a15dc29982a70efa375c06841a580de011402180610f821e0c48b891517022c7c5c981a503ba09ec17b8b1721420c2c14787b3132e2e14513900b09f208f20d2c06f008a010c3e08783122e018448a8b1f10ce173c09b817d8f7205be35a90a0826f17b409b90df0b7a0e748cd4061975201840228e7102821414277876b02de38a412689390e0a21a434c8b7308b245042d78117220505be0378045038e10d40308e71028a026c067828b0a0a05040d3876f09de1dac28b800104de12dc0128d1b1b0624ec49c82c111d623e435c86d90dae0e34114846303fe072c44681cd112a2d420a2c5050282069c281876709de010c7cd87c10f06245c48a8869163e2e4c5b1889f0f6a324c69c8d79102e09fc25787f101561ac443d406180c22ea2040c7b90f6a0e5c39285e280c3071c040804500c2121c04d4081808a01840e382490a0e020410984f9028a24e443482d1042e2b1c67a87a30b52091408b8358828b2b1c38287b90f6a38a41cb872505a2178c6a187a307f5020603080450a0e092404d806f019e071c13784b7010224ec49c8869044e13e4758883d058205141cf83a10b4e118c230804a828b01bc0678081127609bc124822709f220f41608eb11282200c49c88f911d600041458337086a145c01286d90dae118c3fa888d10a2225457e83e50d2e0b8c16f83c481030114040406180c201140e38f330aee085c0a2816e80c308cc03780450086071c3e08783122e245458f827b05ee09c403081a5042d01863c18915163e245c13a8a97051e2e4c27c8d3902fa1ac462f8b011d5e018213fc3d70b4d09d650984b1143509c658f82f7051e2e4c4b68a7314b6285c5c284f91a7208f6757866f00c108ce0e382278b9e085e2c88ac90a663ea406d82b28427173c38287ad02863ea2101c0cf0492026c1e182bd073a27020d2c5cf19ea0e14022806f00862cac17b827b0e4a0e5c2c5414388e600fc09fc20302760baa022c3d9008a06941ff40458bb204fc74f8044827f194c2c687e70bb204fc275866b034606845be859f099e04b2022c06f13863c6432982170b1a17640a1814112a60694022414384ea01bc0a1831b04263e8c52e42138ca613e40378f191386050c4b180db16fa30c41ae80c30426159c5208a3f144619c4362421786c2033c12483c3096e0af4113421380de1e0c48a8b1f122e219c78c89c303ba084c13f87b88427180c5138e0506be0e748cf85a3047907765098603173d06962ec8e95198e257a0a1cecb143101be800806e82371dec1878311076a39ac0d28105842e042a037ccc51d9217841098fd304e2037403783890706046c0ee83af059234b41928783122a2c7c5c981050e220c1c0a1839706160a9411980e31e8a0a7a119cc99061e490c3b38232828709ec5238a651d42) (q (ReplayFast.packedGroup 6 0xc5c5eb88b9014e1c5441e86270f5a089c57b8f711995089e38a90850ed20896118848080131aec8c9800922c63e62111c30518cd085e096871504272eac2e981c8841b17b46f382038e2a0d5c148808483ff011452b8003149a04b40ff804303621e0c48a8b1f2116346c25883970bda2924285877d196e43f4341854b19320bf403041ff8d7a25120b8c77d0a1e3242096c003008a04b41a68187013605c412085690496000c2434171800604b41a68045030e05c41b0809b05ca13cc2f9826f0516009468e8d830d6e005c49d8939127e1a2c05688b911f223946c7851d0c7e3f1c1b7864107ee01f40d9822d009505c6096809b000601140b8834d09ea061a0b8c12d06c2026c1378003008a061c0b8876105f606ae35c81af071905c60968361004a026c25b826f0006011417281870156142c05885ed0c42360c15d81710e5102c6155858500ed02ae1a6828b0492141c17d80b109622f64055893b127222e45eb88f91b1e399c7e386d7084206cc23241a58542094a096cda1034a06ac0968003008a1ad45398a4f14fa15ac70881cb89e6072c0eec93b127224fc45c886911ca14742d3864107a6118421e8594839713cc3da87b9170a265c39683bd18ea190c41b88e311c222e40d6c8690a3e1f7c74c41ab9ae204b4001804508320694556856b1c22073c18d8f331c121ad44b88a7d0336346c52e80eb127624fc27880b109061c6c2e988b917ae20f44728bab1cce02ac6fc8a2d08420b0c2df888d117614820d2c12d122a2c7c35a8d1b14f9067e076887b015605da096c12d0006066e03c8f32825b04a42fc886c8253000c55640a79f66404c0dd402f8ba6029a013cd7b22f1008e7d383210baa2d2a001c04500060d840c38023004e43ec04d80cf1e320f0c017812d09e63654094402fa1f6033c1e182bd073a19bc38287e70492110c278893b1b5a230c0d2819a8047000c1b0826f005e01140c387e71e320f0c0128023033217b4301824922be092c35b8e9f01350666137867700020a2c054402384de0094017800121f6033c09682bd0cee0e74124844309e221f447d8d6f07aa1b5c2f6811708b20272001c0230006009c5d4412d8a1602e63078c268007008c01390fb0e0a1f9c02280031e6639ec18d81570331000e0118003017215b478c819b004e43ec38286c90fce245c48a8b751702219c58f8b851b363a9440b884f033e087c1ce812c833f18ec50681dd141e45441ce811f09d61c9412d83ca8007008c78c80b9004e43ec36481cf122e24545c08867163e066c5c28d9b1d4a205c4278003073a058e73d812d857a0d7c7488c12800713cc59290fb0fce28b45068da31d5e020400140b9804e02d60228418804f1c143f380b8804701140118a570fce02d438a802709e63c6451a8a8921f60a7407a8a2106be19dc35e881f0d8a282c43580c30522304c35d81cd0652291c35484eb025a101c2cb804716460eea0b0cb81161221ea05acda100471f9c0118715004e3c6402281ab21f613cc05a85610ada06b40b081cb191a24e40b184eb025a1d6c65e8299033e00620b1ca0f02c60c9a0e5c34f0327072c35e894f002505860b09197165e297a05ac19303fe1e0c6e9831b016a39720ffc91512422c7c40190e90bda072c1ce8c8d0e4a34848e4875283971af446c89f68327058449d8b750f06374c18d81931cb906ae0118f190e2a1f9c0228a25240a0e748a98941100643ec508919905521aec70a8a3680473c640118045035610647998e7b1f12072c2b086b514ba07ee60f8664839713cc6b881cf122e36b410f41c780e63cca0d5cf33034f0fe47c44161a1d2180c52f909d144d056e279917880071774001851d04ae0fdc31940238fce17240d58f1921f601140d88023039e158443640238fce172487d81a7122a2c7c87485ed044602144a98e9500462df40ad8161013a0edc23f41b1944a2844902839d029e454a05cc7a7017217220d2c60303e21efc1258725025902e687d87050fce3c643408b130f4e02e467981a50bb902e63f38da31d1202e20d6c725025a48220d5c50b0c1e088a0d3ccf31b4d069613b8b730dd61a3c23e419b8fce17246d141998f063ccc2ad847109d6011c1dd8750832713ac09680470b2e0eea0c7c13b0c2a16f20bec33b0c561c7c208898282e7183c46c40b58afa0c5c0798173008e066c46c81110e2610a405a817082eb011c5f9416585a236d41d4866482c719dc6d64009a10a07ac92a81650f422d2c0044145829e245c3dc8c8d1702219c1b440f789ca104407b4137863204a60ab838c823f055c6ba406f956601bc034916e81ef11cc25240db836207ea059cb211e0902863168018811b055c4fc408189e6363a037cab3032501860428128808b01bc046804505e20182037c06100de1c54463406f811a0d84022834d00de033c03080a10e161a0404083c3057a0d7c1ce80b3186e24e4433834104521bac5b982050d42105423e40b380de0234040804500c20284340870b0b9e141445e8cf3044a10345ea836107860e74067835f0d021c2c125834d04920ebc20f8b8d061224e4071886700920f3c11081170522036c06b80c08103018405086810102140c65b4081808a02341a68361014202cc2f980610e16092c1248ea117ae24ec04040b38a0a084a050c08d06c201bc067800104de) (ReplayFast.packedGroup 6 0x2c12017c0410006026c2f685070a1602c2008c0410012008c1e1809b06c21c140018045059219bc02d831700c201bc03384830ba611cc008850b0efa00bc01f877104a630fc8398c9880230e743dc893f11ca24ec0c3834d05160904124844309e21bfc5ee8bd9058a0b0c210801111661364323807480c30b2428380610a161df4764916f0ee225ac2ea868700d647a4229405b8082026c004866f06c2008c1e1839d00060d34382804500d21ee44a0880300de174c3d6835d079a016c0d280758f7224ec5eb8187069a0a2c1208249088613c437f8541058a0b0c095406f80820d8400480230786000c1ce87b912762f5c1648045030e0d343828ec922de175403591e901c20c940c182f903ce11ec92140698e0a0184764916f0baa09a403540618bda141c285802e80832ea4004802302de002401186c9016a04a42b58041039e245c48a8b8110ce2c7c10f8ae504d6213c0b14041816a04a400480230e0a010418f86b5140603ac03485d308e6016c7c48c1f008e3f1421882eb010a062c01f40418ad6008c3828783122a2c7c10f8997191a2e342f68725008207e42ea85d300d61ad452e850b0efa25ac8d884471ab23cca02dc4730ba61c14020802f013a0bac3b38189020d01068b78067005e1dac03740238e0a04fc01185d308e6050c34c8084804718b41688fa90a260d541ac80850756091400c806b08f217540204017805e16f42ea806a8013000c022812d0d1a0024145834d06c2061c172826f00b609042b48025049619dc01185f309e634740548d83127624e449f8aa3002e22e443488f911ca05f405685a70c9218fc36c80cf08c606cc0a685bf0fe220e429188ad00ea1f7a011c00900060d34022818700b615a4125812d04822a8c011817d00920f0a02dc00904de000c02282e5030e0d841a6828b00b617cc2798061019e009468e81991b0624e449f81dd014f23941b74061830e13cc1a683610be609bc16480250cee34740cc8d83002e24e41e1811711f20e0c1a386d880b700241378361000601141728187069a0a2c096868d00b60f0c1ce80a7019e0af41af804918ce0bec49d8939127e0184551886f1522219c47285ed04960d046fc88c5046a076a053c36107860e741378187014e009433b8c67127624e449f88f911ca1b6411a822f020a1d8414d4105820a22e41ce8187069a20f4162801b02e2136a082c1710a0d016e004826f06c2000c02282e5030e0d34096868d004a008c33b82490a0e12c4278893b1272016c5ec88b911f21b5c57d8cee8013000c0228009031a33fc2b58d90801300240968045020a071452b8a8903961e0c021817904e5072e2798917164a147c061890b01ea42146f341c5820a00240968003008a06ec0ff81c50f06010c346831f039605e450241cb8be6072a0ffc003025a07fc3c18043063e05e450041ff8006041400481c5922a2c7c16a41bb949a289461b893b16ea26243c14105825a06ec08287830086272c1394105837600240228a57000629ec2798a8913020b4419b812d0e2a245c48f8921164a2e0448588e51006147c28e836f01860fc41138a21038a0afc0ee8043054a009c08283971b6a379a082c3c7078a065408241dd90d213cc2d381ad08c6053441c410593020a942f8810514160abc156843e820b03cc2b28329020a1aa20ddc337001204b438a868d037613cc0ff81dd040224ec45c8b750a3a1e0c35e83f100861da450242018be62cfc1988b85106e06b447089170c860ef43c141ad89e62c940d641dd8be613cc0ee8d1c83ff06ec004812d000629d468281ff12762dd43c186bd0086272c50041ff8cee000c4b684f305a2319c5c28ea51b360e5c409881703fe010c50b8783122e2c9447c890b02b608dc0a687f308c61b5c12e86da83ff000c4e58d90837700240968003008a29342f992050f6a1af435d893b13f628dc5ba89d700861e0a0dbc4f312322cfa004c12d000601140048241031a023c011804907710026096800300122a240db8a2f213606ec85687b9042e17b40308048837728bc49d814f16ea286c3c180a7063e28120dbc12d00460cdc001800914ea01145288a8912ea04b438a8a5f0bf2084c0218a1b0f062b2c7688917122a247c2118421083e2e0458f88e51482227c2fd81bb102e204c502884f029a252c11d81b7087d002633b812d000600240ff8023146a080c0218a2120be01843c18253122e0ad41008b8118260ca46894203825a05c40ffc00903fe04b453282031bce088c053c0a70e2a2d5c92a90850ed21dac3d18224840700240ff8a65000604b411380430f0624545c9820d1c0e291c6f381bb8e2a0a4410180851ffa08ac3098bed09c2131c3aa803f056e06ea113c9cb1bcd088e07a80431df5002609680030012085c0218783122a2c7c01190e90bda01840248f6680c3142c096871500c21db406b86a10816302c11085d50b750186285812d0e2a0cfc011877d21fa1dc4341854b1fc6111c09986ad097e1d5415b8cd700d6174c3d640238a161df487e82d1196e1a0c2a5813d0046018412983a91fe5008e01187a30659085e09681718a1605c2004c12d000600240218783122a2c7c1118783122a2c7c68d85ed04062e6c2fc8d90801304b40ff82170e2a000c022822312762dd43c18317063e3cf40428009044e3a042878b56844f)))) (q (q (ReplayFast.packedGroup 6 0xbb419482491d4e0eec21384c500e209e437290b902aa015c64c403180ce026c018807680a7000c15e83708063019c0c380cf0136014c040803109de13c427982490afa183c1554031862e061c06780030cde207c49382630d720e340188e850d222aba018c0c30b2e011c17681fb0222107412480e3006102060c3876105c20b74001826301021a4405240819d8622e428f405380a6019c04d86b9071a061c06781fb0006098c337807588863efa029c00300ce026c35c838d09d619bc067826300a61bf40ec837b125a23ac34b83f10b2e348a029c067019e026c35c838d03f6000c14582630136061c04e82bf0ec2014c69e80c700ea020204ec00305820afc3b0838d0136061c13185e7013a029629088b91f7d027600182490ec2098c0618597008e0bb41948111083a038c698854281230df406383da80eb0df403a851e81032e544d24075917e22e4439892d05de1a543cd406780ce1062037c00302b20af404a8a2c80cf019c7c4406d826a351409f40679e6607ec03340698ffa2a02033c0031cf61ad479984eb150225c452e85610b2e0c6c02382ed1d4e1e0c22b84c519d6109c48b8b4308362d1c45883f3009e0274250813f1459018e0ca880300c501863c1891517262c7c6498b96809f000c54080b7155d011635e89568083142c6ee4037854231e4048402f8a16094c011402788f601fa011c2150b7a04ec00c4017942213c4509401189e6351a004c6031471000e0088003190a25bc0b4805f0012143402283d900da17042b98cf28023000c02280170e32005c011834d008a061c001850d004e23841b788c300be09bc172809b0cde13cc145800902b201b412485070ae618040928109078605dc15e835f00220a3c3a540278046000c02f826f002e00240ac850d008a01b42b9824f0971008e00b80450082000c28680170012010c3c18917164a02d458684f3123e239448a8159004629cc1b7805f170e29f46b885ed233e07744854023816a005c00480430f0624545c98917000600240ac8b250a1a056c58684f300be01b45c3866f0ae617b443d82bd0582465c37087ec802f0f640014011857a13cc1458443103e21f447d88b5025e056c27e400b8ef6187430f81491fb5002687d80030a1a01143bd82c9170e1f640368fb3064a36bc5be85c109361bb2001c045000600243828011002e008c1a68187001609042b4824b154601241c683c30d72009c04d400b869a061c1b0802f013600dc2f98c3700160f0a01bc68109e61c1432a893a80171a0438287b50f721c941cb8d4b001500be2798361019e0d3414586b7005e0f0c6c98c36805f17cc19b82d1006e24e449f80a7005d00de19b84f30be62e1444f87b9005e222447081d50c86190408e83bf095a015404088b5006e0ef4108402f964a382c0174023802e00440048705000601140118241031a01241dc8041004f1a040de8026808306347994023802e010c00880090e0a01143c18917164a008c52b84f30a3a0fc46578ba8805f2c94279851d07ee3abc4e881ac8047011400b800300861e0c48a8b1f0022002438286c900461a0401785f3167e1ed41cb87251a96002c00d81ba80170b44027800a805f002402280030e0a004400b80230d02010c3c18917164a29342798ad6804f22f43408705196e0e1c7d48b491806367434c402380862ab43c18915163e30dc0178418802f000c0228017069a061c01182410ad2092c551838d02fa091a011c009004e008c2254027802e026c0088045002e061c279836100060d342f982db00121b2401183c3186e244c49d89390d1622e4434851f0a3a363c74c85a707ee02942548467019220ac45440238022011400b818709e6000c1a6836105920e0c01b88b5004e147a00bc009002e008c1398bc71b41008e0088045002e295c0018a7b09e639f400487051c22245c592851d07e232bc00b8ba8803717cc2798917122a247c4ec8b2510d22c7c472801b0a3a169c44f8ea507a6310200bc003008a005c18f8023031a425c4fd4023802e0c7c00880090d92000c0228023008228045e38128808313cc2f98041073a30dc48981b71272122c21e88690b4e0f4c2548467156e1362020c5f309e6080449d8939127e22e443488e50036147c28e85a71d320dbc32083d3114e1f7a017c915163e0802011c9fb178e106200bc003008a005c8898241031a05f479940178022000c0228783122a2c7c0118017008a000c00480110f06008c094844b002213cc164838315c6009e0618bf68047245458f891710d20b6c5268b3f186e0e5c5128b5f022e2ee46124017986e0802008c0090006011400880230896005c02480270785005e017804100461a04382829124ce383c35080851806490c0f48407044211e42ea81330f5a005c6ed805b8c62184a013c04500120044011844b0006010c01780410f821e0c48f88e5122a2e4c58f891717022c9451a8a2b141a437c51385fb113e009a020c50b0efa2f2a017c0230d021c1406b847b2486383a013ca25004e25648188a2705a6006c2fb8421102e204c0a68e0f0fe6073477440118012000c022804106c2061c04d802307860e7400880cf057a00bc02d8319071a1ee4337893b035e110a02dc02307860d7c15e8361073a1b243dc866f127624e44a08161117221bc41e88671006009c79582e709ee) (q (ReplayFast.packedGroup 6 0x1546f38055009200147b380630f821e0c48a8d91163e03540758023028239c4714406380aa364402a80491ece001404e801f00c5027628180eb122a2c7c011801f013a03f468e8026813b009c48a8b1f122e2d1c2f987b5223e32ec5808775241215bc4ec402785a21df42818cb716361a0c2a580d102fd008e04f87250e721ed43db85ed0be60e5c011809d00da3ce4013832a81ab1af450284b113f902b635e806880c726ec3c14055800a03ac02a80631442285c5098d530e4a027c65d406380aa1f043c18917168e018c5ef80b680c701543e08783122a2e4c58f80eb040e001403180ad018e04fc058812f12ce025c02840ad80aa1f04464409785a21a043818cb9015a1a8c04b8291040a10543b381e905d601ac06a8630825f049468d80fc80ab03ac002812f00aa3972098d0f501ad015600280eb025e0154065407585b2140c3408703012e088414882eb026203545534055800a03ac09781710f06245c5a38055029e01d420a840d19820b44281829124b646c415b806b01aa31620b8c5030ab62a7419e83df00e9053e1638c0e825f104c2bb858f116e2e9c3dd8e3700d6139c10e84a281971aec05a40ad8e062f2c148814080eb140c2bd88d112922cea031c57f0009015615e836b1162245c3c1855b0f821df4281806301e60cf402a89a280c739bc02ac0c307b500160028055015a1f8404d80310d720e3435b824b09d6162403a4055815a00c4002809b0d6e092c2c486b906c2033c07080cb086e0154000826f004a053c5578af3125a249c49988eb10de2c7c401806319561ed463384b304c20afc0e8405581c210dc0678361071a162406583c300aa03e412484f90c0604bc08e40cb81c20dac065412f878603847b58799025e1c2412289270e4a1ba4096c86508b2169a08ec4eb008e3a9c04c8ceb23c503e628285c50143063c03680e5014101562ba850313be1df41758055002603e400c8c8f098a2bd2065c2bd11620e7444489390f7238b43db8d0f195612ec14281d703b21f2a056c005015a026c018805f096e1434070805f0002033c0298c8109f2092435c8007071902b6075800506c2026c01880e1086e033c1458517015a24ec49c886f168e0dec8c68d3d0f2e1fe43498827019502b635c838d0cde038421b834d019e0a2c65280ed0356141c12489970f72227c3da811d07860e5c39280250d5e2abc6748525125a249c5eb886500b613e45dc883d0a8e02b40bb405b82820b4404e806d025a3adc1aa806b02d2008c01f847b08f2016a0b7c3a7132d047637d86fd0dde03b4652889f0f6a047439188170e4a201c03281d31266134c401830280cb0dec8c68d3d0fe5000e001806482db000c2644163800617920b0c0030b65056e0018578806b000c01a40938006024a0abc003219102560018094829f000c0b640ff800603fa043c003010d052e00181808287000c288413f8006451209dc0031ef904ce001849c825f000c24c412d80061e32095c003211904a60018390824b000c814411780060eca088c003213d0176001805c820f000c6b24105800625f207ec003150d03ae001826c81c3000c13140d78006287a064c00314a9031e0018a78816f000c54740b580062912058c00314c502a6001838e814f000c1ca40a580060e4a037c003150101a60018a08809f000c519400580061ad450c8a81000a143402f806f1ae202dc557892d107a13e47c48a5d1852000c286805f00de35c450c8a81016e2abc496883d09f229745518f32800b1ad40028a5d014a2a0c01880691186245c79987831f12156c27582ed008e3a9c20e808b09961314027860309f2151c30680e307d9013e28285c50b75001600186b51502410c052863b150628644b8853b000a481c6b88a7d016e013c4978927126623f458f88030dae366c68d8cab0966204c40e84630b42053440f4005800600c429d86b51502410c052863b1506145c0348889122e24e43c18d9b1956382400287fb119615c2002c5030a7618ec2e2860f000a16f403690a080d3000c35a80691431029600186b5150228640cd87c1181d02762e68707028501d6671861f1c3e19a415b87ff19b9015617585248043000c48a919f00410146001897d1466427c15e835f029e32344cb8b6b0296466465583c7050a12ec42e82b100a201547958e4904b1019e373821b0ea60a4c15c406384ae076476d8f6b1d6a030c72c869680af09040314031800600c402b8263019e061c0498001096e019c28680531219019e001805700620d3413180cf17be249c58f809304de026c1b086b70d7212c4125838d15460922031c00306c20d34131850701fa092202bc419000600c473d86b51502261c539403180ce026c03b800300c6019c04d866f030e033c131803106320e340fd80748063000c27580630062156c033809b0cde033c16f82dd06320e34023845707e20274264805706c102760018263154a1a5a031c0670136018c00180cf00be014c0008263030e1434279866f086e3b12031c067013601dc0188067013619bc0c380630006033c131843707b6020628c923080c7000c033809b00621ae41c680cf057a0f0c27583610ab6098c02b8165008e0bb41948ea708ae0eec675842704f22d0c21b87971802198c031893280af000c35c838d057a0f0c275855b04c61bbc0008157008e) (ReplayFast.packedGroup 6 0x22c449c8009932e1aec0044081802e397400b906d002e032c00b8049801e479c45889390d7601249048c8c80931aec35e808c802f003c002868d0a4e01240408a2101ae283487980168103012400780050a4e008c0408097816e28d452b8a65116204e2040c597000a149c275863b0082027c0274041800a025c04390f3111201041ce8e2d0e060bac4bb4049801e13ac2be80811442035c50690f3073a38640248c4e8103003c04080a18d7a07ec5054081800a003c2be85270046064c15e809f21e622c404089390cda1a0436e920522a5027e15e852709d60444064835f09e602448cc83c70552065433185ed1b0603f438182eb0ca102464458887107a2c7c3558c8c8103003c0028193116224e46d5857d09d6198c0d18ba70efa054c26b8c0300d501262f68d50802f0e7450980d712aa28446d485611e0a24a448b89151242459c5928b471006005c2a489bc802f2e4c58f80d706da284c4aa8a11002e36a454f8ef119262e5c4958d8a808301044588889122e24e43c1823f073a46641e38c8d0e5e2dac15480e90e4a2db47a74041944a02fc5134023801e00140248023066e010407080cf06c2061c040824905a201ec1378001004a19dc557892d125e249c22188fd163e0afc7e38cf91aba1edc1308229072e095c1a9835b026a029a03dc2d10d021c0c03681f51316112400c8eb722060f44042818e8083012403d8a57016e2884020859914c90106007860f0d760104523407b80460124007807b12aa284406b80911426005c2b08f05122e24544908b25168e2c7c5c988031de2324c6cd8b9704ae0ddc1e889290df2152450d839700da027c050409180f6003c30786bb0082283a03dc049001e0014048808100f502fe6108f0480f702fc08280c9016204ac09480fd1e0a2f6433b891d122a3bec4798b1f057e0b046cd8cf9131a01ec35e8b791096036a05fc0c518421e0c05c855b017e11c2062ca4918421e0c35e855b13f641ac05fc4eb013a0bb40238611099a372c361819700d5027e88180848123003c00280230122012404f80cb001e001438181f5013a045a04fc09f08e2232204fc70303ea02fc04f80ba817f292461087830d7a41ac04e89fa8177308405ccf051735027e38181f5013b13ac10c40918e0601b4340860f0a1616f403f85c70b960f4423d81b9048a0b64392831d06b60d741cb8c9d0442045a011c049001e008c52b80b706c2288451a88b1122e1aec5238f0514ca183c02040238092003c31d8023019e061c1e1806181c222c449c888906d60af4048839d191a32ac1e38b6b0e662102011c0490102018401140979162021a011c0cb1cba11c401140618102012400784eb00c2035c06480b1009e0444782835f02890186879809712aa28445068a13002e0e742b08f0522ce24a448a8921163e200c572854900c1025e8798005010e22c4444891712721e0c2ad839d132e32341e285ed0e4a0aa43618fe0810f289c5128561010d020628580b9001d01464588b2c809b1c0c34092448093003c0028527009a03840678361049610dc028804901f209241378001083e1e5c4968927126621bc4788b1f10062de435f8cab1aba0a0c0d4884880a3038400280cf07860af44588d0f127207346468bc500490136007800500a217142828e7519aa2c6c26b804c80931714024405d8b8a0172028c00f000a149c0288081004e007648b8b470262007406540818b8a001402ec50500af39d41488cd480a3003c2e28005009314142ba8ed30c1e0124028857509ae02fa028cba702be3cb2024c5c50a0a3352016c01d004f1e0c23585671799008e3c1801d922e22c48f3401b80ae061a007c00f0036012400e80e1019e0d841a683c3086e024c5ef826f0002009449782d10cee2f44587880511fa0e5c2f685071f8e1b5c285822908b20d4c08385ba803b003c011801b1b22003c00d8cff015a15ac00e401b801e006c0708361086e024c000802517a204cc40283971d56141a00dc00f0036008e05b8a211cfa303a00dc00f0036285c063818d181d006e007801b031a1e0c48b8915163e2e4c011801d1b3600b401380fd0792319a013c783122e245458f8b931b3600b419b820101d600140368639004d00b665280b1024a04ac02e8e670f6a1ac40cf40278f06245458f833704020b44316802f0032041c1d58354803b1e0c48f88e5122a2c7c48b8b47164a001434680bb11ba27643cc81d504ca30846268d9b003a203c4de8821091e223a011c1431421006e103801b142e2934063830b1456465431b88b11a1e0314444891704be1e4404087828037081c00d80230f06245c48a8b47163e04c416a8026804715ac1dc80c9066a06c200dc2070d9206343c18917168e04c4011801b004f43d40284023819222c4512400f800a008c07080cf06c20d340078049078610dc07580270492025c124834d019e038434087031732027c12583af0e6e1ce420f8449005a01b4881805a804f0b4407085030efa009c5e585f30231015600f83f4801f0d341b080e101d601541e1800f049201d603a809784de00045d684b080eb1a043818b99012d003e075834d06c20384281857f00c609bc00080250cee2abc587892f124e23f458f86d71a3611642f6877d05a201fc2dd8b1b001d018e3818cb9040a105403a405581c222c449c816e8047))) (q (ReplayFast.packedGroup 6 0x110c58f817b16f20afc1468c66803f061c125855f003e230c0f8807b0099007e14580e111620fcc03d83c2802f007c00b805c803f1c0c340820505221a8c0a080d103d23f5200ec013019e000c18c838d001e0014018809b003a01da009c013001e00140018d75003e00a472e401f802639ea00ec58d013a02642ed811c80270c6c0014005801e00142838249069a0d8406780e10006004c18c843701d60e34422801b00ea0f0a009c00f000a026c03b809b0062141c124834d06c2033c14580e1000610d418c8437071a307c42283c3002609bc60d84b080273ee4337800301da227c3dc8ba51c52205c4098397077a016c03284f9125a249c498883d10ca23940a685a70c8a116c256400f8006003c00980e1019e0d8418c8437026e0e3400b81728027003c001811f063600d2007c013000a0d341b080cf01c2000c0078319086e03ac1c68335002e2a8c1e180630125003e1b080e1062e003c0498001004a2f4409983971891004e00280cf000600c404d877d062e03cc6f6857b10c6132c00785e9011206140c88113193e011c03b400f9bda0d341b083a701c21df418b825306320e343eb8e190785002638182eb0ea9001602180038012038421b800300be0004137815900a6143433b8005049213e476240058006017c004826f0cee038421b800102b2014c28680050dba37c40c380c30a06007c2bd8535081a0cf2004c00f000600240ac805f000a004c00e86bb016a149c09487828027008400780090006056402f850d000a02548798013005211c46064013a1e63c7448b8f67057a1e0c009823e804300240028527001e000c3f0815900be025408a80a9005a39d402b82551ed5003e0018c290013000c0ac805f000a003c3e087830012007628680b101fa13e433b802080131f043c1850d01fe0022009c6770dba33fa007c013015a004c001805f012a05640028f67008a1af4500801f001d004e001805f012a00145518013003a1e0a009c1710319003e6ec8cfe8013245c5c088b1162e28ac5178a270bde0542001c023001e0014004800301c2033c1b08437002e1a0438180130492180c27c8b5517be1c94493812d0dc9004e34087031316004c013802b0b020122015c77d13160bac00c80710dca0ec443884771b11009e34087031972300c65b840716920ec423e8698802f0a2c070826f0002009433b8aaf125e249c47e8b1f1f8e18fc36b8b851a36319c14484631026053440040038046003c0028003002e032c72e802708e2303a013d06d00563084013402b86ea1aec51c86030082015c194802a8083175c2ed8b5504421a04904402b8ece05041488ed50dde0e5c7b440178006008c00780050d1a10d42938011002e288406b8a111426180c6d480b30ac21f0c565839f0742013a00bc527002e02dc532859914ad005e29380110056041405881290192180c0598bd902c2005c1cf83a108421ac4409814d1df500ae2938029017633fa014c4eb0b2e02741768047065213346e5827900d6068c0ae40038006002400781650089000e00780050052002401180410afa149c275861b011206840788eeb0cc61544001814b0056113c222891119721a9434282508083149c275857d0c36068407880470cc6000c015cdcb22760432014c02920da02840074029805600a4022402b801205940074029805237840fd800e8053003c0fd8117000a003c0fd857d00121af45ef8927163e0b443be80f30e2600641d481ed062a0aac15185ed1672230200bcca31e090026011800f0c76001400b800901c2033c1b083c3116224e4030839d030e301429382490aea0122004c017001e001400480b7144228d407a90f31162245c3c186bd0d76156c5058a470a4e025c0d080f1008e07041ed40098012032c0048041002e008c00780050a4e0324015861b0d7a236403440098082003c87980091cba0e7400284eb0f3243dc49987251976200c381897707890026020801702d6008c00780511162156c49c802900120126045861b13be03ec0f14029916224e4879863b086a00a43018996805322c449c8051057a3a943cc83db125a24c401480808083003c8f380050a4e064c043402b81620e7405940178046003c31d8005002e0384067836107860af4458836b111224e40548061073a32340c38c050c6e343c1e280250492030c0e682a90e06125c2dc827c802f00ac065802b1cba00ac836802b002e008c00780050082479c15e80510fb6396c2388927039a1aec2ed8a3915f213e4336881e80830124015c023001e0014293802b008202dc05880c9022202ca020c023001e0014293802b002210d43468041144228345098a110c0636a405985610f862b2c1d183a5009f2f642108896808300ac00780050a4e025c015800f000a149c275863b008100ae00780050a4e008c01580b7144228d407a8a5706d6396c36e81cd0cee2f14544402b801e15f40028527002e008c01580d7009e032415e84f302220d7c04883c7078a065415486bd00d20bb4023842b0852372c00c816302ce05d40fe81df207d00ae007802300561af40fd89f4805714ec00284350c76064c15e805111620dac3ed8e5b07b624e44968931039a00ac5e290e90c0e1814040c8b112722b94409889310620dac15e80e70ae202bc36e867b03ed005e01180170102397483680cb23ce) (q (ReplayFast.packedGroup 6 0x7401f801b00b20e3400383f4803b00441e18005007e004e00886810e0601645cc84d0801300142858009003e009c00880050012000c02a838c801300441e1803f00460016008809b0e520044021824906c20014301809b0026061c487824b007a0024049401380860014009801101361ca4008804106c2014c008802f0076092430184f9069a016c17f8bd9069600741cf8733113e32745ee893f06ee01f4630401d805e13e45ec860305fe00747eb88c311c224e475085fb095a00ca00ec02f00761bf44dc88070a02237a002c01101361ca40088013003a0014000804301360d8401286b7049609bc00480110492061c278866f048202aa002c011000a024a00ec0130022026c00e80768087004404d8729009e004404d87290022026c00881ae8027004404d87290026004404d800900ed004e00883c3007e026c04980130e5100fe008802f06c200040128d848027004404d801300ed00f6008802f06c209bc0128b8280770044145402f80220382013c77d0082142c0da8b1b0d06152c09e80c1019a2e9c013803d00860cb460c8126804f015c0138baf05e5007e3818681131601640368005003e00bc129807f092a011a001c03b00062c1c5d3804500910016002803f008201b46fd80048007020c001403d807a000a02dc351000501665e3800280af275c00140539cda000a028c20f0005013e0398002809b1424001400f801e0402024d0750005011e79f8002808b037c001404385ea000a020c2cb000500fe1bf8002807707ac0014017865e000a008c01700be0254008401f8006142c07582cb0d0201b44c58067063a094c371807e802f000c00f80110596005c022803980060cbc31e402980061c0c340898b041e1e22002c3d10009007e00b80110033000c2878c030391001600182cb00da00640024017802e3cca00ec00301ba14142c88f4b0a6a17442e6840500d641d40f0813d0b85005e00b8156800b021401f800508e62afa00bc003034e005a00cc00300da006200bc0171f11006612685130d123cfc383820a802f000c1438aa3083221b46d08557155900560018c650ef60b244f381491daa3f6c216830e802300640228003003a0064008850f059200e400b831718063cf45b8826706ba1e644968bd70082000c00e8019003e0c5c00b80110052010c7cc877b0592143400a86bd01c60424500402989ba000a00fc0290033004400e8317003d00467998f89002205b400b40119f12055c0018047003a0c5c7bf8431002e00ac02f8c1f0f820a1c2868ced125a22e420c8ef9018600640088aac8033000c16480a500d60c0408d80ef080642e2008c003002e00ac3e0850d050e004402f8ced125a22e420c851d07e22f5c0238c1f033a00642708451083a402c4364017803a005c01d82730072000c00e82c9062e3ccc57b80450d7a3cf45b884eb0b2e300c4fb806b04ce03640d18169021e198c85c85ed1a2a1bbc65640439f32158418f89fa8077000c00b801d062e0fe47c4801f9a32000a00bc01d002e007c01cc31f00d1007e00e801704e6007c7cc80290d7a28042ab89fa8053000c00e82c9062e03746628d2d04ee04ec05291a91e6600c401d8f31129a1d9c01c810a803f000c0478f32802f000c00b86b502f201ba00bc029002e007a014c0030592007418b863d00f1007e014801f125a249c5eb8b1f1b42425435a86af0d39005e0018ad1002d00c6001841301ba1644737853902822fa402c82cc8043000c19787e109d6165c176804719c6115c1ef8f7f0c3e387c62a401d803a0084056402b919a000a010c00302f2008200ec01d005600c4020c7e1006a002c0224031803a01043e08783122e2d1c00182c90a1e00c48a58044808300dc015400b80061f8400581028077000c19282c91a5a331406e81e5027600540a080398a6e103485c40378146000a01ac0030b2e13ac164850f064a02f46018b7104123cec133813b0cd500c600182c90a1e0c946018b7117b6099a016c0030d021df416484eb1972083c3518755080e079415c8295236214aa015c003005600840bc81168057008401586bd0052282a015c021005600b435e8029220e43da016c003004205e47b3402b800600843408703178e00ac7b38fd10d7a27ec3518037017100ae00180210e061a045cc87c680130fe40014007800613ac3408703000e32e410780bd0d46101c03581e501a602140aa86310032153c004402982f2000a011c50b0d02008a013c7690005008e88d80028043055c00ec003003a1ad452e8f331f1200843c18f050866293c01d8e6c8043245c5a3907e803b000c0e381571e6600740c68783122e2d1c00fc6b520fd00767998003003a3e242758ab5059e39b200ecf33002f3e24009c2870005003e16d8002800f171c38680f6800b063c07280188007000c002850d00be056404a80070fc2056c18d826f00020f0c33b8f53049213e48cf8927155d001e001800500be02540ac850d001e010c0ad8319086e014c1a6826f07860e3433b88b11186004c1258ea10492001c36e818680271a34551803903dd003e002815900be143400180311ae2010c0ad83191556014c1c6892d000e3aec1244005801e004c1248361019e03840028003063210dc1c6801d0052092c20f8017030e157c2788bd9003e09bc0008677155e24b44938bd711e2) (ReplayFast.packedGroup 4 0x44002800300021f8402f8095001600d426840058022000c000809b03860084008872880030044017800300be0004137850d069a001434680070492141c27c8fd711862384750824b0062061c3ca824115aa31142fb892d12ce042423188b90b2a14f2003c003006e0016008802f0006017c04d834d000a061c35b824b04de19dc04a83c300560924283800e800b00bc01d80110006017c000850d04de0d343ca892f11fa18fc4938865013619dc04a83c3000a092428381bf09f22ee44ca84630cea0484091872b00950016008809b0e520044001809b00ee005c2bb8014800700440178361000a001c0098003030e003400c82490c0600240088059071a0fd4017803b00b21a04364860309e61a342758c0300a200a40358725028e2d545bf8c7306ee24e44de88690912169a00cc011005e0d8400c8001004a2f441cb804c803300440028059071a0fd4002801900250036008802f0006001c1b0834d012617cc004c001004a31ca001c02f0022004c0028003071a001c1b08009000200940064013802200bc003800506c20f0c00e8133007e3864392870300b2024c301838d049200b41fa400d961e00341a6400980260012003c011000a001c004824b03e6010401c4009800a0064003c02f0022002400283c306ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449711 : (runProg 6 (evenMask 217) (s2449711,get4 s2449711 0) p2449711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h46 h51 h52 h58 h59 h61 h64 h76 h91 h115 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449711 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z929 91),Z4040,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1716,Z2393⟩,⟨⟨(R u71 Z303 71),Z3596,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1113 7),Z4151,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1902 u69 69),(R u121 Z2519 121)⟩,⟨⟨(R u76 Z560 76),Z3811,(R u76 Z560 76),(R u76 Z560 76)⟩,(R Z1321 u122 122),(R u57 Z2083 57),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z717 71),Z3937,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,(R u76 Z2256 76),(R u52 Z3072 52)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1000 u116 116),Z4062,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u51 Z1760 51),Z2419⟩,⟨⟨Z368,Z3661,Z368,Z368⟩,(R u71 Z1153 71),(R u70 Z1950 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z596,Z3864,Z596,Z596⟩,(R (R Z1399 u12 12) u27 27),(R Z2141 u58 58),Z2797⟩,⟨⟨(R u76 Z772 76),Z3959,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u32 Z1544 32),Z2287,Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z4108,Z1035,Z1035⟩,Z1826,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨Z417,Z3716,Z417,Z417⟩,(R u57 Z1226 57),(R u71 Z1993 71),(R u52 Z2661 52)⟩,⟨⟨(R Z628 u69 69),Z3886,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),(R Z2193 u59 59),Z2847⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1599 32),(R Z2327 u125 125),Z3243⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3548,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1073 6),Z4129,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1866,Z2482⟩,⟨⟨Z472,Z3759,Z472,Z472⟩,Z1272,(R u120 Z2043 120),Z2739⟩,⟨⟨(R u70 Z673 70),Z3917,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1483 32),Z2226,(R u57 Z2928 57)⟩,⟨⟨Z876,Z4001,Z876,Z876⟩,(R u65 Z1673 65),Z2372,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 Z958 52),Z4046,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1724,Z2399⟩,⟨⟨(R u71 Z311 71),Z3615,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4161,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),(R u121 Z2532 121)⟩,⟨⟨(R u76 Z572 76),Z3833,(R u76 Z572 76),(R u76 Z572 76)⟩,(R u91 Z1362 91),(R u121 Z2100 121),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z726 71),Z3941,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1525,Z2260,(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3418,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,Z1774,Z2424⟩,⟨⟨(R u1 Z379 1),Z3670,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R u7 Z1962 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z606 u5 5),Z3874,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u91 (R u76 Z1409 76) 91),Z2150,(R u51 Z2818 51)⟩,⟨⟨(R u1 Z795 1),Z3963,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1571 91),(R (R Z2299 u46 46) u61 61),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z190,Z3501,Z190,Z190⟩,⟨Z1043,Z4113,Z1043,Z1043⟩,Z1832,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R Z442 u12 12),Z3722,(R Z442 u12 12),(R Z442 u12 12)⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z2000 71),Z2700⟩,⟨⟨(R u6 Z635 6),Z3898,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),Z2201,(R u120 Z2899 120)⟩,⟨⟨(R u65 Z837 65),Z3987,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u32 Z1611 32) u64 64),Z2358,Z3255⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3559,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4133,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1876 u5 5),Z2486⟩,⟨⟨(R u76 Z501 76),Z3776,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1292 u58 58),(R u120 Z2051 120),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3921,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,Z2234,(R u121 Z2938 121)⟩,⟨⟨Z884,Z4009,Z884,Z884⟩,(R u65 Z1681 65),Z2380,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3380,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z967 52),Z4052,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1731,Z2410⟩,⟨⟨Z315,Z3620,Z315,Z315⟩,Z1132,(R u70 Z1935 70),(R u52 Z2553 52)⟩,⟨⟨(R u76 Z577 76),Z3841,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u91 Z1372 91),(R u121 Z2107 121),Z2787⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1530 u96 96),(R u76 Z2264 76),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3425,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1017,Z4087,Z1017,Z1017⟩,(R Z1796 u115 115),Z2430⟩,⟨⟨(R u65 Z396 65),Z3692,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1186 u56 56),(R u7 Z1971 7),(R u51 Z2606 51)⟩,⟨⟨Z612,Z3878,Z612,Z612⟩,Z1416,(R Z2164 u122 122),(R u51 Z2823 51)⟩,⟨⟨(R u1 Z806 1),Z3969,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1576,Z2303,Z3211⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3521,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1053 u69 69),Z4118,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1848 u116 116),Z2469⟩,⟨⟨(R u76 Z451 76),Z3735,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u121 (R u91 Z1255 91) 121),Z2005,Z2707⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,Z2218,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z854,Z3993,Z854,Z854⟩,(R u1 Z1644 1),Z2362,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3569,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z507 76),Z3787,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1300,(R u57 Z2067 57),Z2758⟩,⟨⟨(R u7 Z694 7),Z3925,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1492 32),(R Z2245 u12 12),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z894,Z4013,Z894,Z894⟩,Z1693,Z2384,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z4056,Z982,Z982⟩,Z1742,Z2414⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3635,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),(R u70 Z1944 70),Z2573⟩,⟨⟨Z583,Z3860,Z583,Z583⟩,(R u32 Z1386 32),Z2121,(R u120 Z2792 120)⟩,⟨⟨(R u32 Z755 32),Z3955,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1536 32),(R u76 Z2268 76),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3445,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1027 u5 5),Z4103,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1801,Z2434⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1210 u96 96),(R u7 Z1977 7),(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨Z619,Z3882,Z619,Z619⟩,Z1433,(R Z2169 u122 122),(R u120 Z2836 120)⟩,⟨⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1588 32),Z2311,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3534,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1060 6),Z4123,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1852,Z2473⟩,⟨⟨(R u76 Z459 76),Z3754,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u121 Z1261 121),(R Z2034 u56 56),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3911,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),Z2222,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z863,Z3997,Z863,Z863⟩,(R u1 Z1656 1),Z2367,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3589,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4145,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1892,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u91 Z516 91),Z3803,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1317 u122 122),(R u57 Z2076 57),Z2762⟩,⟨⟨(R u7 Z701 7),Z3933,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1497 32),Z2252,(R u121 Z3037 121)⟩,⟨⟨(R u51 Z905 51),Z4036,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1704,Z2388,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z935 91),Z4041,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1720,Z2394⟩,⟨⟨(R u71 Z308 71),Z3610,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),Z4152,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1905,(R u121 Z2522 121)⟩,⟨⟨(R u76 Z561 76),Z3817,(R u76 Z561 76),(R u76 Z561 76)⟩,(R u91 Z1353 91),(R u121 Z2093 121),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2257,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1001 u116 116),Z4078,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u51 Z1763 51),Z2420⟩,⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u70 Z1951 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,(R u91 Z1403 91),(R (R Z2142 u46 46) u58 58),Z2804⟩,⟨⟨(R u76 Z778 76),Z3960,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1549,Z2289,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3477,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z4110,Z1037,Z1037⟩,Z1827,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨Z421,Z3718,Z421,Z421⟩,(R u57 Z1234 57),(R u71 Z1994 71),(R u52 Z2662 52)⟩,⟨⟨(R Z630 u69 69),Z3895,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1451 u61 61),(R Z2194 u59 59),(R Z2858 u115 115)⟩,⟨⟨(R u65 Z832 65),Z3982,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1601 32),(R Z2328 u125 125),Z3245⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3550,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1074 6),Z4130,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1869,Z2483⟩,⟨⟨Z474,Z3760,Z474,Z474⟩,Z1274,(R u120 Z2045 120),Z2742⟩,⟨⟨(R u70 Z674 70),Z3918,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1484 32),Z2228,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z878,Z4002,Z878,Z878⟩,(R u65 Z1675 65),Z2374,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z960 52),Z4047,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1725,Z2401⟩,⟨⟨(R u71 Z312 71),Z3616,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z4165,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1918 6),(R Z2537 u115 115)⟩,⟨⟨(R u76 Z574 76),Z3835,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u91 Z1369 91),(R u121 Z2102 121),Z2784⟩,⟨⟨(R u71 Z727 71),Z3942,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1526,Z2261,(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3420,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1006,Z4082,Z1006,Z1006⟩,Z1777,Z2425⟩,⟨⟨(R u1 Z382 1),Z3689,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1164,(R u7 Z1965 7),(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨Z607,Z3875,Z607,Z607⟩,(R u91 Z1410 91),Z2152,(R u51 Z2819 51)⟩,⟨⟨(R u1 Z798 1),Z3964,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1572 91),(R (R Z2300 u46 46) u61 61),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3505,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z4114,Z1045,Z1045⟩,Z1836,Z2462⟩,⟨⟨(R Z443 u12 12),Z3725,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u121 Z1249 121),(R u71 Z2002 71),Z2703⟩,⟨⟨(R u6 Z638 6),Z3900,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,Z2209,(R u120 Z2900 120)⟩,⟨⟨Z840,Z3988,Z840,Z840⟩,(R (R u32 Z1612 32) u64 64),Z2359,Z3257⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3563,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1880,Z2487⟩,⟨⟨(R u91 (R u76 Z503 76) 91),Z3778,(R u91 (R u76 Z503 76) 91),(R u91 (R u76 Z503 76) 91)⟩,(R Z1293 u58 58),(R u120 Z2054 120),(R Z2751 u125 125)⟩,⟨⟨Z686,Z3922,Z686,Z686⟩,Z1488,Z2235,(R u121 Z2942 121)⟩,⟨⟨Z886,Z4010,Z886,Z886⟩,(R u65 Z1682 65),Z2381,(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z4053,Z978,Z978⟩,Z1733,Z2411⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3623,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R u52 Z2554 52)⟩,⟨⟨(R u76 Z578 76),Z3854,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u91 Z1373 91),(R u121 Z2109 121),Z2788⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,(R Z1531 u96 96),(R u76 Z2265 76),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3427,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4088,Z1019,Z1019⟩,(R Z1798 u115 115),Z2431⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1193 120),(R u7 Z1973 7),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z613,Z3879,Z613,Z613⟩,(R u76 Z1417 76),(R Z2166 u122 122),(R u51 Z2824 51)⟩,⟨⟨(R u1 Z809 1),Z3970,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1578 91),Z2304,Z3231⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3522,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1054 u69 69),Z4120,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1849 u116 116),Z2470⟩,⟨⟨Z453,Z3737,Z453,Z453⟩,(R u121 (R u91 Z1257 91) 121),Z2011,Z2710⟩,⟨⟨(R u6 Z650 6),Z3906,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),Z2219,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z856,Z3994,Z856,Z856⟩,(R u1 Z1647 1),Z2363,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3570,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1886,(R u57 Z2496 57)⟩,⟨⟨(R u91 (R u76 Z510 76) 91),Z3789,(R u91 (R u76 Z510 76) 91),(R u91 (R u76 Z510 76) 91)⟩,Z1306,(R u57 Z2070 57),Z2759⟩,⟨⟨(R u7 Z695 7),Z3926,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1493 32),(R Z2247 u12 12),(R u121 Z3026 121)⟩,⟨⟨Z896,Z4014,Z896,Z896⟩,Z1695,Z2385,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z4058,Z988,Z988⟩,Z1744,Z2415⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3641,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R u70 Z1946 70),Z2574⟩,⟨⟨Z584,Z3861,Z584,Z584⟩,(R u32 Z1388 32),Z2126,(R u120 Z2793 120)⟩,⟨⟨(R Z761 u12 12),Z3956,(R Z761 u12 12),(R Z761 u12 12)⟩,(R u32 Z1537 32),(R u76 Z2269 76),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1028 u5 5),Z4104,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1804,Z2435⟩,⟨⟨(R u65 Z408 65),Z3712,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1216,(R u7 Z1978 7),(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨Z622,Z3883,Z622,Z622⟩,Z1434,Z2170,(R u120 Z2840 120)⟩,⟨⟨(R u65 Z824 65),Z3976,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1590 32),(R Z2323 u125 125),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3539,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4124,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1857,Z2477⟩,⟨⟨(R u76 Z460 76),Z3756,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1269,Z2038,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3912,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),Z2223,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z868,Z3998,Z868,Z868⟩,(R u1 Z1659 1),Z2368,Z3293⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3591,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4146,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1895,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u91 Z519 91),Z3805,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1318 u122 122),(R u57 Z2078 57),Z2770⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,(R u76 Z2253 76),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z919 u27 27),Z4037,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1707,Z2389,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z947 u115 115),Z4043,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1721,Z2396⟩,⟨⟨(R u71 Z309 71),Z3613,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z4159,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1909 6),(R u121 Z2523 121)⟩,⟨⟨(R u76 Z563 76),Z3823,(R u76 Z563 76),(R u76 Z563 76)⟩,(R u91 Z1354 91),(R u121 Z2096 121),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z721 71),Z3939,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,(R u76 Z2258 76),Z3088⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1002 u116 116),Z4079,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1768,Z2421⟩,⟨⟨(R u1 Z373 1),Z3665,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),Z1952,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3868,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 (R u76 Z1404 76) 91),(R (R Z2143 u46 46) u58 58),Z2806⟩,⟨⟨(R Z789 u96 96),Z3961,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1550,Z2294,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3488,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1039,Z4111,Z1039,Z1039⟩,Z1829,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z431,Z3719,Z431,Z431⟩,(R u57 Z1235 57),(R u71 Z1997 71),(R u52 Z2667 52)⟩,⟨⟨(R Z631 u69 69),Z3896,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1452 u61 61),(R Z2195 u59 59),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z834 65),Z3983,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 Z1609 32) u64 64),Z2356,Z3247⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3553,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z4131,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1874 u5 5),Z2484⟩,⟨⟨(R (R Z495 u12 12) u27 27),Z3762,(R (R Z495 u12 12) u27 27),(R (R Z495 u12 12) u27 27)⟩,Z1275,Z2048,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3919,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1485 32),Z2229,(R u121 Z2936 121)⟩,⟨⟨Z880,Z4005,Z880,Z880⟩,(R u65 Z1676 65),Z2377,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z964 52),Z4049,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1727,Z2404⟩,⟨⟨(R u71 Z313 71),Z3618,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4166,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1921 6),Z2541⟩,⟨⟨(R u76 Z575 76),Z3837,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u91 Z1370 91),(R u121 Z2104 121),Z2785⟩,⟨⟨(R u71 Z729 71),Z3945,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1528 u96 96),(R u76 Z2262 76),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3422,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1008,Z4083,Z1008,Z1008⟩,Z1783,Z2427⟩,⟨⟨(R u1 Z385 1),Z3690,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1168 32),(R u7 Z1967 7),(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨Z609,Z3876,Z609,Z609⟩,(R u91 (R u76 Z1411 76) 91),Z2154,Z2820⟩,⟨⟨(R u1 Z802 1),Z3965,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1573 91),(R (R Z2301 u46 46) u61 61),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3517,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1048,Z4115,Z1048,Z1048⟩,(R Z1846 u116 116),Z2463⟩,⟨⟨(R u76 Z448 76),Z3727,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u121 Z1251 121),(R u71 Z2003 71),Z2704⟩,⟨⟨(R u6 Z641 6),Z3901,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,Z2214,(R u120 Z2901 120)⟩,⟨⟨Z845,Z3991,Z845,Z845⟩,(R (R u32 Z1613 32) u64 64),Z2360,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3564,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1881,Z2488⟩,⟨⟨(R u76 Z504 76),Z3784,(R u76 Z504 76),(R u76 Z504 76)⟩,(R Z1294 u58 58),Z2059,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3923,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,Z2237,(R u121 Z2943 121)⟩,⟨⟨Z889,Z4011,Z889,Z889⟩,(R u65 Z1684 65),Z2382,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z4054,Z979,Z979⟩,Z1736,Z2412⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3632,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),(R u70 Z1940 70),Z2560⟩,⟨⟨(R u76 Z579 76),Z3858,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u91 Z1374 91),Z2112,(R u120 Z2790 120)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,(R Z1533 u96 96),Z2266,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3441,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z4089,Z1022,Z1022⟩,Z1799,Z2432⟩,⟨⟨(R u65 Z402 65),Z3707,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u120 Z1196 120),(R u7 Z1974 7),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z616,Z3880,Z616,Z616⟩,(R u76 Z1421 76),(R Z2167 u122 122),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z811 1),Z3973,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1579 91),Z2306,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3524,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1056 u69 69),Z4121,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1850 u116 116),Z2471⟩,⟨⟨Z454,Z3739,Z454,Z454⟩,(R u121 (R u91 Z1258 91) 121),Z2016,Z2713⟩,⟨⟨(R Z656 u46 46),Z3907,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1477 u125 125),Z2220,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z858,Z3995,Z858,Z858⟩,(R u1 Z1650 1),Z2365,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3582,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1099 70),Z4142,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1889,(R u57 Z2497 57)⟩,⟨⟨(R u91 Z512 91),Z3795,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1307,(R u57 Z2072 57),Z2760⟩,⟨⟨(R u7 Z697 7),Z3929,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1494 32),Z2250,(R u121 Z3028 121)⟩,⟨⟨Z898,Z4032,Z898,Z898⟩,Z1698,Z2386,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z4060,Z989,Z989⟩,Z1746,Z2416⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3645,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R u70 Z1947 70),Z2577⟩,⟨⟨Z587,Z3862,Z587,Z587⟩,Z1390,(R (R Z2138 u46 46) u58 58),(R u120 Z2794 120)⟩,⟨⟨(R u76 Z766 76),Z3957,(R u76 Z766 76),(R u76 Z766 76)⟩,(R u32 Z1538 32),Z2270,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3454,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4105,Z1032,Z1032⟩,(R u52 Z1811 52),Z2442⟩,⟨⟨(R u65 Z409 65),Z3713,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨Z625,Z3884,Z625,Z625⟩,Z1440,Z2179,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z826 65),Z3977,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1593 32),(R Z2325 u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3545,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),Z4125,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1860,Z2480⟩,⟨⟨(R u76 Z463 76),Z3757,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1270,(R u120 Z2040 120),Z2732⟩,⟨⟨(R u70 Z668 70),Z3915,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,Z2224,(R u57 Z2926 57)⟩,⟨⟨Z873,Z3999,Z873,Z873⟩,Z1661,Z2369,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3593,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z4148,Z1105,Z1105⟩,(R Z1900 u69 69),(R u57 Z2505 57)⟩,⟨⟨(R u76 Z557 76),Z3806,(R u76 Z557 76),(R u76 Z557 76)⟩,(R Z1319 u122 122),(R u57 Z2080 57),Z2771⟩,⟨⟨(R u7 Z706 7),Z3935,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,Z2254,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z925,Z4038,Z925,Z925⟩,Z1710,Z2390,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z951,Z4045,Z951,Z951⟩,Z1722,Z2398⟩,⟨⟨(R u71 Z310 71),Z3614,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1122 7),Z4160,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1912 6),(R u121 Z2531 121)⟩,⟨⟨(R u76 Z569 76),Z3830,(R u76 Z569 76),(R u76 Z569 76)⟩,(R u91 Z1360 91),(R u121 Z2098 121),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z723 71),Z3940,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,(R u76 Z2259 76),Z3097⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R Z1003 u116 116),Z4080,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1773,Z2422⟩,⟨⟨(R u1 Z376 1),Z3666,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1158,Z1958,(R Z2592 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1405 91),Z2148,(R u51 Z2817 51)⟩,⟨⟨Z792,Z3962,Z792,Z792⟩,(R Z1560 u27 27),(R (R Z2297 u46 46) u61 61),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3491,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1041,Z4112,Z1041,Z1041⟩,Z1830,(R Z2460 u64 64)⟩,⟨⟨Z440,Z3721,Z440,Z440⟩,(R Z1237 u27 27),(R u71 Z1999 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,(R Z1453 u61 61),(R Z2196 u59 59),(R u120 Z2893 120)⟩,⟨⟨(R u65 Z835 65),Z3984,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 Z1610 32) u64 64),Z2357,Z3254⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3557,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1079,Z4132,Z1079,Z1079⟩,(R Z1875 u5 5),Z2485⟩,⟨⟨(R Z496 u12 12),Z3763,(R Z496 u12 12),(R Z496 u12 12)⟩,(R Z1291 u58 58),(R u120 Z2049 120),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3920,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,Z2231,(R u121 Z2937 121)⟩,⟨⟨Z882,Z4006,Z882,Z882⟩,(R u65 Z1679 65),Z2379,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z966 52),Z4051,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1730,Z2409⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3619,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1130 7),Z4167,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),Z2547⟩,⟨⟨(R u76 Z576 76),Z3840,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u91 Z1371 91),(R u121 Z2106 121),Z2786⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1529 u96 96),Z2263,(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3424,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z4085,Z1013,Z1013⟩,(R Z1795 u115 115),Z2429⟩,⟨⟨Z391,Z3691,Z391,Z391⟩,(R u32 Z1174 32),(R u7 Z1968 7),(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨Z610,Z3877,Z610,Z610⟩,(R u76 Z1415 76),Z2161,Z2821⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,(R Z2302 u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3519,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z4116,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1847,Z2464⟩,⟨⟨(R u76 Z450 76),Z3733,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u121 Z1252 121),(R u71 Z2004 71),Z2706⟩,⟨⟨(R u6 Z644 6),Z3902,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,Z2217,(R u120 Z2905 120)⟩,⟨⟨Z847,Z3992,Z847,Z847⟩,Z1640,Z2361,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3566,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1883,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u91 (R u76 Z506 76) 91),Z3786,(R u91 (R u76 Z506 76) 91),(R u91 (R u76 Z506 76) 91)⟩,(R Z1295 u58 58),Z2064,Z2753⟩,⟨⟨(R u7 Z691 7),Z3924,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,Z2240,(R u121 Z2944 121)⟩,⟨⟨Z892,Z4012,Z892,Z892⟩,Z1687,Z2383,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z4055,Z980,Z980⟩,Z1741,Z2413⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3633,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),(R u70 Z1941 70),(R Z2566 u58 58)⟩,⟨⟨Z580,Z3859,Z580,Z580⟩,Z1375,Z2117,(R u120 Z2791 120)⟩,⟨⟨(R u32 Z749 32),Z3952,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1534,(R u76 Z2267 76),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨(R Z1025 u5 5),Z4102,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1800,Z2433⟩,⟨⟨(R u65 Z403 65),Z3708,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u120 Z1202 120),(R u7 Z1976 7),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,Z1428,(R Z2168 u122 122),(R u120 Z2835 120)⟩,⟨⟨Z814,Z3974,Z814,Z814⟩,(R Z1584 u96 96),Z2309,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3531,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z4122,Z1057,Z1057⟩,(R Z1851 u116 116),Z2472⟩,⟨⟨Z457,Z3741,Z457,Z457⟩,(R u121 Z1260 121),Z2022,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3908,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),Z2221,(R u120 Z2909 120)⟩,⟨⟨Z860,Z3996,Z860,Z860⟩,(R u1 Z1653 1),Z2366,Z3291⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3587,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4144,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1890,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z513,Z3801,Z513,Z513⟩,Z1312,(R u57 Z2074 57),Z2761⟩,⟨⟨(R u7 Z700 7),Z3930,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1496 32),Z2251,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u51 Z902 51),Z4034,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1701,Z2387,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3408,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z999 u116 116),Z4061,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u51 Z1754 51),Z2418⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3654,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R u70 Z1949 70),Z2586⟩,⟨⟨Z590,Z3863,Z590,Z590⟩,(R u32 Z1393 32),(R (R Z2140 u46 46) u58 58),Z2796⟩,⟨⟨Z769,Z3958,Z769,Z769⟩,(R u32 Z1543 32),Z2276,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,Z4106,Z1034,Z1034⟩,Z1821,Z2444⟩,⟨⟨(R u65 Z412 65),Z3715,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1225 57),(R u71 Z1991 71),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨(R Z627 u69 69),Z3885,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1445,(R Z2191 u59 59),Z2846⟩,⟨⟨(R u65 Z828 65),Z3978,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1595 32),(R Z2326 u125 125),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3546,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1069 6),Z4127,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1864,Z2481⟩,⟨⟨Z466,Z3758,Z466,Z466⟩,Z1271,Z2042,Z2733⟩,⟨⟨(R u70 Z670 70),Z3916,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1482 32),Z2225,(R u57 Z2927 57)⟩,⟨⟨Z875,Z4000,Z875,Z875⟩,(R u65 Z1670 65),Z2371,Z3296⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3595,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,Z4150,Z1110,Z1110⟩,(R Z1901 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u76 Z559 76),Z3810,(R u76 Z559 76),(R u76 Z559 76)⟩,(R Z1320 u122 122),(R u57 Z2081 57),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3936,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2255,Z3052⟩,⟨⟨(R u91 Z926 91),Z4039,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1715,Z2392,Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449711 ok2449711)
