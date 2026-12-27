import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2303457 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 138554572243056) (lf 1335443) (lf 1335443)) (lf 12550824083) (lf 132505178579145) (lf 139104127590573)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 6510288969) (lf 6577340466)) (node (lf 1008911880453062808) (lf 292768064398032928) (lf 8523604047) (lf 1157564759124345024)) (node (lf 129204361715875) (lf 128106595147913) (lf 134705812644005) (lf 138549740404776))) (node (node (lf 13825851550) (lf 105015642742935) (lf 14698569875) (lf 7449960527)) (node (lf 120409073868947) (lf 106115557187757) (lf 122610379350219) (lf 17114783927)) (node (lf 125355601207458) (lf 7121298999747529801888) (lf 436900847076180000) (lf 3309863)) (node (lf 15906218149) (lf 1663051) (lf 132506789388457) (lf 123157785346106))) (node (node (lf 116558702747794) (lf 35737953558553) (lf 134705007206597) (lf 1144046262788145326)) (node (lf 4228128799) (lf 69823350956063) (lf 68725987057755) (lf 2089087)) (node (lf 30789547139110) (lf 112713432342723) (lf 141302345441489) (lf 1638472)) (node (lf 12819226791) (lf 15906480331) (lf 131407546245291) (lf 119860189937736))) (node (node (lf 48382269980697) (lf 106115288604825) (lf 48384015122454) (lf 132507057856721)) (node (lf 1318945) (lf 105015911309471) (lf 139103322218653) (lf 1153061708850118878)) (node (lf 128104984289417) (lf 5302198343) (lf 15772442819) (lf 123155503644696)) (node (lf 132503030833321) (lf 13893198023) (lf 68727060930661) (lf 128657491050586)))) (node (node (node (lf 110512261243017) (lf 458802) (lf 1080978823360118984) (lf 9298240007368015970476)) (node (lf 7969822190145161560200) (lf 105015911276699) (lf 119311307448473) (lf 2007219)) (node (lf 15235063971) (lf 141300197744829) (lf 123710025195679) (lf 3187075)) (node (lf 1053937981860438178) (lf 128107668906181) (lf 8707908163813707907236) (lf 109963377180726))) (node (node (lf 14161191059) (lf 7010591510958326464662) (lf 5906276434) (lf 8523735119)) (node (lf 10805813403) (lf 139100906021021) (lf 121510733373595) (lf 8389492796)) (node (lf 3154452519) (lf 9445602264933327044768) (lf 141302345490653) (lf 3342667)) (node (lf 3288719399) (lf 120410282221763) (lf 131957033566376) (lf 138550948364346))) (node (node (lf 1252030385236410391) (lf 4362543145) (lf 9003002018649834406084) (lf 62129789829200)) (node (lf 6375858207) (lf 96111964126363120197550110) (lf 123709890977997) (lf 8523595838)) (node (lf 128104447402149) (lf 125907840311491) (lf 8302034753247350751392) (lf 1867876)) (node (lf 1450033) (lf 14832738501) (lf 131407411962027) (lf 131954818023496))) (node (node (lf 101715631349911) (lf 105565532782744) (lf 5973385289) (lf 141303419314385)) (node (lf 106113677910173) (lf 140200551833775) (lf 9298167940976811344028) (lf 1148553160883421374)) (node (lf 8560081976655523119240) (lf 13423403202) (lf 7248584802) (lf 138548666662936)) (node (lf 1080961229026328744) (lf 16040714439) (lf 132507057873069) (lf 125359358771296)))) (node (node (node (lf 1417373) (lf 34638307581975) (lf 1728595) (lf 7584211051)) (node (lf 102815008792731) (lf 855787295844155546) (lf 119311240331416) (lf 1859795)) (node (lf 12013887651) (lf 141300197744817) (lf 140202699612319) (lf 3244303)) (node (lf 11879686315) (lf 119311039013001) (lf 7449894951) (lf 125356540198966))) (node (node (lf 12013756563) (lf 9076653869361651826838) (lf 121510330785941) (lf 132507192090799)) (node (lf 10805813397) (lf 1135012671898730668) (lf 120410684874907) (lf 141304224653533)) (node (lf 100616656707747) (lf 14161584323) (lf 141302345490641) (lf 3252619)) (node (lf 7449600047) (lf 129206509461699) (lf 61030211084331) (lf 119859653066816))) (node (node (lf 100615985488019) (lf 466969) (lf 9003002017000365523092) (lf 141303419363565)) (node (lf 14966595743) (lf 106115691405471) (lf 139103053766869) (lf 141304358953151)) (node (lf 128105521160359) (lf 125908377215173) (lf 9445746396616225063072) (lf 2080894)) (node (lf 1369155863667154984) (lf 6376005711) (lf 1071986469458690218) (lf 123159530176596))) (node (node (lf 119309428007063) (lf 279256166205636650) (lf 794713) (lf 9445818464107210014896)) (node (lf 106113677893785) (lf 9371810785588751548574) (lf 6510338139) (lf 141304358904033)) (node (lf 1400875) (lf 48383880929350) (lf 130307766132963) (lf 105564391079976)) (node (lf 1466419) (lf 62128917192777) (lf 139104127639757) (lf 139653010145376)))) (node (node (node (lf 148439304618014) (lf 101717107957927) (lf 14698586323) (lf 7584210991)) (node (lf 120409073885339) (lf 4362575931) (lf 52233044189211) (lf 16980549861)) (node (lf 125905424130211) (lf 141300197728433) (lf 1843297) (lf 3227927)) (node (lf 11879686309) (lf 8560226109437932765320) (lf 6577242150) (lf 139650191573046))) (node (node (lf 117108257235091) (lf 3825655849) (lf 121510599237781) (lf 140203773485231)) (node (lf 14832345237) (lf 1564735) (lf 990912328639266970) (lf 1153060609204256956)) (node (lf 100066833784994) (lf 15235342531) (lf 141302345474265) (lf 1376296)) (node (lf 16040468655) (lf 1053955576194228418) (lf 495455339819909162) (lf 131954281152576))) (node (node (lf 100066162565266) (lf 3825541145) (lf 5570617367) (lf 132507192074417)) (node (lf 12819095703) (lf 140200686117047) (lf 123709890928845) (lf 140204310388959)) (node (lf 128105521160357) (lf 1026937276696404162) (lf 876643) (lf 105563317338136)) (node (lf 106114751783081) (lf 14027448523) (lf 1941613) (lf 138552693194836))) (node (node (lf 101715094446217) (lf 279255615845777434) (lf 6510288981) (lf 9445818463007429755056)) (node (lf 864779649745649816) (lf 1581121) (lf 69825498701855) (lf 141304224686273)) (node (lf 102815948431523) (lf 119311039013063) (lf 134706081112293) (lf 123156577386536)) (node (lf 12550856883) (lf 123709085573321) (lf 132507057823917) (lf 139653278580836))))) (node (node (node (node (node (lf 1597587) (lf 139654083887216) (lf 1597587) (lf 1597587)) (lf 837769598262853778) (lf 132506252353741) (lf 9298240007368016167116)) (node (lf 7969822190145161576596) (lf 103916399648923) (lf 6510288921) (lf 2023669)) (node (lf 11208532131) (lf 292766964886405152) (lf 8523603999) (lf 1157564759124213952)) (node (lf 129205167055019) (lf 119311039013061) (lf 128108474179749) (lf 139649252048936))) (node (node (lf 10134659219) (lf 135802505322663) (lf 981901281160872082) (lf 7449960495)) (node (lf 837756402579759250) (lf 106115557187741) (lf 122610379350171) (lf 17047675062)) (node (lf 125355869642914) (lf 9445602264933595545776) (lf 436900846807679008) (lf 3178801)) (node (lf 15906349229) (lf 181425459019851) (lf 128108474212521) (lf 125356808634426))) (node (node (lf 1237015) (lf 4362543159) (lf 121510330671253) (lf 1144045712696787118)) (node (lf 6375612447) (lf 69823216705591) (lf 68725718605909) (lf 69826438225983)) (node (lf 3758432294) (lf 117111478853827) (lf 123709622460577) (lf 1736788)) (node (lf 16040452263) (lf 14027432133) (lf 130307900334283) (lf 123158724870216))) (node (node (lf 88520954929301) (lf 105565532897448) (lf 51682952658966) (lf 132507057856689)) (node (lf 53330676293657) (lf 140200551866551) (lf 139103053717709) (lf 1153061708850118846)) (node (lf 128105521160329) (lf 598087) (lf 15772442787) (lf 125354526933016)) (node (lf 132504104607917) (lf 14966972619) (lf 132507057873125) (lf 131956025983066)))) (node (node (node (lf 11275534473) (lf 491570) (lf 1080987069898670284) (lf 9298226494919463764140)) (node (lf 1269787) (lf 105015911211163) (lf 123709622395033) (lf 2023651)) (node (lf 11476983971) (lf 106115691389105) (lf 140202833862863) (lf 3350935)) (node (lf 1053944579064430763) (lf 119310502109321) (lf 9003056068993060733092) (lf 116560447045686))) (node (node (lf 10403111059) (lf 9076653869361651925158) (lf 6174736469) (lf 8523735087)) (node (lf 10537361557) (lf 139101174472877) (lf 122610245066955) (lf 8389361724)) (node (lf 3691323431) (lf 9445602263833815416992) (lf 123710025179345) (lf 3178833)) (node (lf 4228259887) (lf 129206375243971) (lf 128108407095464) (lf 139650460008506))) (node (node (lf 87421443301523) (lf 4362543129) (lf 8117540287063797563540) (lf 62129789829168)) (node (lf 10805829787) (lf 96114251527134608856825886) (lf 139103322218715) (lf 69826371108926)) (node (lf 101716705222823) (lf 125908377182403) (lf 9445746397716005191840) (lf 1917034)) (node (lf 62126769446953) (lf 15906480325) (lf 131407411765419) (lf 138551887888456))) (node (node (lf 119307817394327) (lf 1531963) (lf 729173) (lf 141303419314353)) (node (lf 106113677910169) (lf 140200551833759) (lf 9298167940976811278492) (lf 141304359002353)) (node (lf 8560118005452542083208) (lf 13826064583) (lf 827490) (lf 139648178307096)) (node (lf 1080969475564880044) (lf 16040845519) (lf 139104127639781) (lf 128657893703776)))) (node (node (node (lf 1679517) (lf 279253966913945638) (lf 696403) (lf 69826572574827)) (node (lf 120407194837147) (lf 846779546229620890) (lf 123159866572952) (lf 1859763)) (node (lf 15235113123) (lf 141300197744801) (lf 1008928926708908190) (lf 3260687)) (node (lf 11611234469) (lf 128107668906121) (lf 6644359207) (lf 128655075131446))) (node (node (lf 14161240211) (lf 9076653868811560468630) (lf 117112149942421) (lf 140203907735759)) (node (lf 12684894365) (lf 1135012671898730652) (lf 999920078253867210) (lf 141304224653501)) (node (lf 100617059377319) (lf 15235326147) (lf 123710025113761) (lf 3187075)) (node (lf 11879702699) (lf 129207314800843) (lf 59930565173291) (lf 123158187999296))) (node (node (lf 86871620378770) (lf 35737953443865) (lf 9003002018649834291348) (lf 132507192107217)) (node (lf 10671579287) (lf 140200686117051) (lf 121510733455517) (lf 141304358887647)) (node (lf 128104447402121) (lf 125908377247941) (lf 1859683) (lf 92369177608216)) (node (lf 97318524526761) (lf 7449747535) (lf 1071986469458493610) (lf 125358553464916))) (node (node (lf 88520954912905) (lf 279256166205636634) (lf 6510288921) (lf 8892402629997261095088)) (node (lf 123705863938201) (lf 9371810785588751483038) (lf 69825498701915) (lf 141304358904001)) (node (lf 96218878664867) (lf 5906178118) (lf 128108474425541) (lf 109962437656616)) (node (lf 450611) (lf 1513262256791076936) (lf 139104127639725) (lf 128658162139236)))) (node (node (node (lf 1433759) (lf 105015777091751) (lf 14295916739) (lf 69826572574799)) (node (lf 102815008776339) (lf 68723839311931) (lf 423388948615282762) (lf 16980549845)) (node (lf 125905692565667) (lf 141300197728417) (lf 53332690051153) (lf 3195163)) (node (lf 12685025453) (lf 8560262138234951729288) (lf 7382548518) (lf 105565599039546))) (node (node (lf 117108525670547) (lf 3825655833) (lf 134704738771141) (lf 1144046262788374734)) (node (lf 14832607389) (lf 35738356244535) (lf 999919527894007962) (lf 1153060609204125884)) (node (lf 100067236446375) (lf 14161633475) (lf 141302345474257) (lf 1490998)) (node (lf 11745452199) (lf 14027432139) (lf 486447590205374506) (lf 138551351017536))) (node (node (lf 1253401) (lf 106115288719529) (lf 6375923735) (lf 141303419363537)) (node (lf 14966579351) (lf 140200686117039) (lf 139103322218709) (lf 140204310388927)) (node (lf 128104447385737) (lf 1026937276964839618) (lf 15772459235) (lf 109961363914776)) (node (lf 132503030849705) (lf 14027448519) (lf 62129722712165) (lf 139652204838996))) (node (node (lf 119309428007061) (lf 105016045559987) (lf 53332287332377) (lf 811091)) (node (lf 1008894837821505688) (lf 35738356260897) (lf 8523604059) (lf 141304224555201)) (node (lf 129204227498147) (lf 114912455614601) (lf 130307766132933) (lf 125355600674856)) (node (lf 12282388643) (lf 132505178595529) (lf 139104396091597) (lf 131957099724906))))) (node (node (node (node (node (lf 1597603) (lf 139654889193596) (lf 1597603) (lf 1597603)) (lf 4026990642) (lf 132506252353737) (lf 9298240007368016167084)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 123709622493385) (lf 2007267)) (node (lf 11476967587) (lf 106115691421873) (lf 123710025195727) (lf 1157564758318907584)) (node (lf 129205167022243) (lf 128107132035269) (lf 9003074085041039229124) (lf 102266795671606))) (node (node (lf 10403094675) (lf 135802505322647) (lf 50583441154130) (lf 69826438324303)) (node (lf 981871590655615122) (lf 139101174472891) (lf 121510733439179) (lf 68726792364093)) (node (lf 125355869667493) (lf 9445602264933595545760) (lf 436899747296051232) (lf 3162431)) (node (lf 8707709976289488486564) (lf 120410416455883) (lf 132506789159081) (lf 128655343566906))) (node (node (lf 2080579607) (lf 3825655849) (lf 134705007206549) (lf 1974385)) (node (lf 2080595991) (lf 69823216705583) (lf 68725987057749) (lf 8523726942)) (node (lf 3758489641) (lf 125907571876035) (lf 141302345441441) (lf 1785946)) (node (lf 16040583343) (lf 14832771277) (lf 130307900137643) (lf 125357748158536))) (node (node (lf 101715094462613) (lf 105565532897432) (lf 1777753) (lf 141303419347153)) (node (lf 1297071879269629976) (lf 140200551866543) (lf 139103053717661) (lf 1153061708849987774)) (node (lf 6789194545579406164104) (lf 647239) (lf 1053967672365564066) (lf 128653061865496)) (node (lf 132504104607913) (lf 16040714443) (lf 139104396091627) (lf 138553095848026)))) (node (node (node (lf 13423018121) (lf 491576) (lf 1080987069898670280) (lf 9298240007367613317292)) (node (lf 155037179559963) (lf 855787295844221098) (lf 123159866671304) (lf 2023635)) (node (lf 12013854883) (lf 141300197744825) (lf 140202833862815) (lf 3162383)) (node (lf 1053944578930204834) (lf 128106595131529) (lf 9003074083391570215076) (lf 119858981978166))) (node (node (lf 12013723795) (lf 9076653869361651925142) (lf 119311307530437) (lf 140203907735787)) (node (lf 12684861595) (lf 139101174472861) (lf 122610245066907) (lf 68726725247036)) (node (lf 1324087980348211239) (lf 13356277955) (lf 141302345490649) (lf 3318163)) (node (lf 7449485359) (lf 129207314784459) (lf 131957033337000) (lf 109964048269376))) (node (node (lf 100615582834835) (lf 532537) (lf 9003002018649834406036) (lf 62129789599792)) (node (lf 10805829783) (lf 106115691405495) (lf 123709890977949) (lf 141304358953199)) (node (lf 97318121824393) (lf 117111747322053) (lf 9445746397716005126304) (lf 1966192)) (node (lf 1369129474381430824) (lf 15906611405) (lf 129207851638955) (lf 139651399532616))) (node (node (lf 101715094462601) (lf 34638710399019) (lf 5973385241) (lf 132506789224625)) (node (lf 123705863954585) (lf 7084410014100092207262) (lf 9298167940976408625308) (lf 141304359002337)) (node (lf 8560118009301034123400) (lf 13826056386) (lf 7248584802) (lf 100066832859176)) (node (lf 1080969475564880040) (lf 8781650092566125297862) (lf 130307900350669) (lf 131956428636256)))) (node (node (node (lf 1679533) (lf 279253966913945622) (lf 6107603027) (lf 8523751535)) (node (lf 102814874558611) (lf 855786745484361882) (lf 1794139) (lf 1728691)) (node (lf 8338730055520019054755) (lf 141300197728441) (lf 1144037465621381278) (lf 3293455)) (node (lf 12684992683) (lf 8560262142083443769540) (lf 7382777926) (lf 131953610063926))) (node (node (lf 7748434236364146507923) (lf 1515577) (lf 121510599237829) (lf 140203907735727)) (node (lf 14832378013) (lf 1135011022429847708) (lf 999920078253867162) (lf 141304224522429)) (node (lf 100617059360931) (lf 13624729795) (lf 141302345490593) (lf 3219847)) (node (lf 11879702695) (lf 129207314768067) (lf 495455339820105802) (lf 125357211287616))) (node (node (lf 100065759912082) (lf 4362543145) (lf 6376071191) (lf 141303419363561)) (node (lf 12819095707) (lf 106115691372719) (lf 139103053766861) (lf 141304358887615)) (node (lf 101716705222821) (lf 954875284611965122) (lf 827491) (lf 100065759117336)) (node (lf 106114751783085) (lf 6375989319) (lf 1062978719843958954) (lf 128657088397396))) (node (node (lf 101715631349909) (lf 279256166205571098) (lf 729161) (lf 9445818464107209818288)) (node (lf 123708011454621) (lf 9371810785588483047582) (lf 8523620447) (lf 141304358772929)) (node (lf 102816082665643) (lf 5906235465) (lf 128108474425509) (lf 116559507521576)) (node (lf 483379) (lf 114912858317001) (lf 139104396091621) (lf 131956697071716)))) (node (node (node (lf 1695903) (lf 105015777091735) (lf 14295916691) (lf 69826572574767)) (node (lf 120407194820755) (lf 8389107771) (lf 423388948615282714) (lf 16443547861)) (node (lf 125905692598437) (lf 141300197695649) (lf 53332689952801) (lf 3178785)) (node (lf 15906250925) (lf 8560262142083443769480) (lf 60479716769830) (lf 109963645616186))) (node (node (lf 117108525703317) (lf 466999) (lf 119311307415701) (lf 1144046262788374702)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 1810525) (lf 1153060608667254972)) (node (lf 100067236438178) (lf 15235375299) (lf 123709890896033) (lf 1523770)) (node (lf 12819226795) (lf 13758980293) (lf 495454789460115498) (lf 139650862661696))) (node (node (lf 396347555681869846) (lf 106115288719513) (lf 51682952757318) (lf 141303419363505)) (node (lf 14966841503) (lf 140200686117023) (lf 123709890928797) (lf 140204310257855)) (node (lf 101716705222793) (lf 1026937276964864197) (lf 15369789635) (lf 116558433779736)) (node (lf 132504104607919) (lf 14966989007) (lf 68727060930667) (lf 123159932829786))) (node (node (lf 119309428072601) (lf 105016045559979) (lf 5973385289) (lf 811059)) (node (lf 1008911880453079196) (lf 292768064666533936) (lf 69825364451407) (lf 141303419248833)) (node (lf 129205167038635) (lf 128107668906183) (lf 130307766132901) (lf 128654135607336)) (node (lf 12282388627) (lf 132506252353743) (lf 139104396091565) (lf 138554169589866))))) (node (node (node (node (lf 13020446866) (lf 4026990642) (lf 1008921229322191048) (lf 8855504637150434525356)) (node (lf 7969822190145161576584) (lf 105015911276715) (lf 123709622493337) (lf 2007251)) (node (lf 12013838499) (lf 106115691421857) (lf 140202833862875) (lf 1157563658807279808)) (node (lf 837765199746654370) (lf 114912455598217) (lf 9003074085041039229092) (lf 105565330604086))) (node (node (lf 12013707411) (lf 135801968320663) (lf 50583441154130) (lf 69826438324271)) (node (lf 981886983952621714) (lf 139100906021037) (lf 121510733439131) (lf 8389492828)) (node (lf 1368103) (lf 9445602264933595480224) (lf 123710025212113) (lf 3277119)) (node (lf 1433647) (lf 129206509478091) (lf 131957033566408) (lf 131953878499386))) (node (node (lf 3691192343) (lf 3825655833) (lf 134704470204565) (lf 62129722499121)) (node (lf 4228112407) (lf 69823216705567) (lf 123709890978005) (lf 8523726910)) (node (lf 101716168335525) (lf 117111747289283) (lf 9445746397716005191888) (lf 1835104)) (node (lf 8781505959783715651750) (lf 15906513101) (lf 131407411962059) (lf 128656283091016))) (node (node (lf 119307280507029) (lf 101717040758936) (lf 6510288981) (lf 141303419347121)) (node (lf 1297089473536073758) (lf 140200551866527) (lf 9298167940976811344076) (lf 1153061708313116862)) (node (lf 8560118009301034123428) (lf 113812943986883) (lf 7248584802) (lf 131951596797976)) (node (lf 864788446912544936) (lf 14966972615) (lf 132507057873101) (lf 139652607492186)))) (node (node (node (lf 13423149193) (lf 1499191) (lf 1080987069898653896) (lf 1957999)) (node (lf 87421711769747) (lf 855787295844221082) (lf 123159866671256) (lf 2023603)) (node (lf 15235080355) (lf 106115691323553) (lf 140202699612367) (lf 3211535)) (node (lf 1053944579064422562) (lf 128107668971721) (lf 9003074085041038983332) (lf 123157516910646))) (node (node (lf 14161207443) (lf 9076626847213796245654) (lf 121510330785989) (lf 132507192090831)) (node (lf 14832345243) (lf 864795044787617948) (lf 122610245001371) (lf 141304224719069)) (node (lf 96218610196643) (lf 13624713411) (lf 123710025179297) (lf 3285391)) (node (lf 4228243495) (lf 120410416439491) (lf 1080992018976014504) (lf 116561118134336))) (node (node (lf 100615985504407) (lf 466985) (lf 9002984002601856041108) (lf 132507192107241)) (node (lf 12819112095) (lf 106115691405487) (lf 121510733455565) (lf 141304358953183)) (node (lf 128104984289447) (lf 125907840344261) (lf 9445746397715736690848) (lf 2064508)) (node (lf 1369155862660497448) (lf 8707854109071898132676) (lf 1071986469458690250) (lf 119860995244116))) (node (node (lf 119307280507017) (lf 33539064487979) (lf 6510288969) (lf 9445818464107210014928)) (node (lf 123708011454623) (lf 9371810785588751548590) (lf 1826911) (lf 141304359002305)) (node (lf 8560118009301034107016) (lf 1646665) (lf 884837) (lf 102265856147496)) (node (lf 1080969475564863656) (lf 1712209) (lf 130307900350637) (lf 138553498501216)))) (node (node (node (lf 13691617436) (lf 252231819058266134) (lf 745555) (lf 7584211023)) (node (lf 120407060603027) (lf 1548349) (lf 52233044189259) (lf 1108019663920054450)) (node (lf 95119098552483) (lf 106115557105825) (lf 1144036915530023070) (lf 3326223)) (node (lf 15906218155) (lf 7969930299079227113608) (lf 7382777894) (lf 138550679928886))) (node (node (lf 86321931657363) (lf 4362543159) (lf 134705007239381) (lf 140203773485263)) (node (lf 12684861589) (lf 1135012671898615964) (lf 999920078253801626) (lf 1153060609204256988)) (node (lf 95668787273890) (lf 14161600707) (lf 123709890961617) (lf 1245208)) (node (lf 12819243183) (lf 981897982156300482) (lf 495455339820105770) (lf 128655746220096))) (node (node (lf 100066162573463) (lf 4362543129) (lf 6376022087) (lf 132507192074449)) (node (lf 14966579355) (lf 106115691372703) (lf 139103053766813) (lf 141304358756543)) (node (lf 128104984289445) (lf 1026932878649893058) (lf 7181475939) (lf 102264782405656)) (node (lf 132503030849709) (lf 7449862223) (lf 1071985919098699946) (lf 131955623329876))) (node (node (lf 119307817394325) (lf 270248416591036442) (lf 729113) (lf 9445818464106941382832)) (node (lf 123708011454617) (lf 9371806279240076607646) (lf 69825498701903) (lf 141304224686305)) (node (lf 129204361732267) (lf 128106595147973) (lf 130307497681093) (lf 119858042454056)) (node (lf 3959873587) (lf 132505178595533) (lf 132507057823949) (lf 138553766936676)))) (node (node (node (lf 1695919) (lf 135802102669479) (lf 14698569923) (lf 8523735147)) (node (lf 120409073901723) (lf 8389140541) (lf 122610379350227) (lf 138554908639444)) (node (lf 94569275629730) (lf 141300197630113) (lf 436900847076180048) (lf 3277089)) (node (lf 12684992677) (lf 8560262142083443753096) (lf 132506789388489) (lf 116560715481146))) (node (node (lf 85772108734610) (lf 35737953558569) (lf 134704738771093) (lf 1080995317913600174)) (node (lf 1302559) (lf 69823350956087) (lf 53332555817045) (lf 1139544861982818492)) (node (lf 1384489) (lf 8338874188302428700867) (lf 141302345474209) (lf 1572928)) (node (lf 16040452267) (lf 14832738507) (lf 131407546245323) (lf 116561655005256))) (node (node (lf 48382269923350) (lf 101717107875993) (lf 51682952757270) (lf 141303419347177)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 139103322218701) (lf 140203773386943)) (node (lf 128105521225897) (lf 1630279) (lf 15369789603) (lf 119856968712216)) (node (lf 106114751766697) (lf 16040730831) (lf 68726792478821) (lf 125358956118106))) (node (node (lf 6789122479188201341064) (lf 105016045559963) (lf 5973385241) (lf 679987)) (node (lf 1008911880453079192) (lf 292768064666533920) (lf 69825364451359) (lf 1157564759124345056)) (node (lf 102816082649251) (lf 119310502125705) (lf 134705812644037) (lf 131952670539816)) (node (lf 12550824099) (lf 123709085556937) (lf 139104127590605) (lf 139653681234026))))))
set_option maxRecDepth 524288 in
private def p2303457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcbc1de835a85630acc00882b09143106425a45fb8d361be448988950bf62282489c69b0d761ae427288c2922308241058235052e0caa469c40311a522561568894921f0f1c1e18584921b096c1154905920a241e26f85ff0d6d241645286b70d72138444a490190ba0eda47ac3c906a923a61e4835a910322042ff860111d123be44085fd0bf623a641c8017113f0ab435d48818d6e1ae4155883989ae20e2436c63307f619da408c2d90dc9116e13080f7010d115622d8739049e115439f80450e6e227c39d825d1219115622d87391022115412a80e711521d343a1820d04120a5c14f867d0e9e1a6c35c85d90bea018222ac45b0e72095422a890488b7116c431c74108ea0dca22dc0450e6e23d439280450e6e002402188111202021c22d890701ee1cfc106820911260a5c14f81f10cfa1cf43a7869b10c5116e47780431202011439b8009010a00e404380b108b61cfc486823d0e7623a41a1839b102224043a38471008a1cdc0048043010e0214058845b0e7e0384436888f0a461d241f78880921b010c48648e9800e2224474490d913e1cec45988f888b7093417c80fd113e007422d873a920301144808736921708f444f4901846a240247ac465091223d2436c4ef01d603dc3a384f50ea21b8443686e491d304c4117481190221d0c48588a8902323a4484890b008a1cdc4088489121920464858811121b0dcc3a0481191d208f439d824d0e7e08d402287370086002404380eb062608b411886930d2a2224408834306ce0e5c1ec833e9217119447480450e6e11c423a87470e82241c0048909849e1ce2483c235008a1cdc021808701ee23fe126873e91d3241c44f873b00860824106889303e219f439e822d11660ae4171873f0ea20a7c45e88ff11d21d3a22dc0430412224c22d4907913e1cec022873704ba097c39f873901ce1d34106829f0e9e1bdc37587470ea213d4482c0430412224c0a181f103e61cf4093873b04660ae4171889a9207183c362490184be23f644f873a91df168c38b48ed858622f244bc74b0bbe1d22392c7430e3b11ac4544709833e005a2cec2bf0d8d116e0f8873d110a08b20a2c2bf0d91039e0e58144808b094402240618ada1d22022c477008e011447788ed0e761a843a882091126018433e88fd01ce1c74384870d0e4a225c16481af0362167422d86c491ff1854362845b0b2923f627a88bd0d8a235c31588fb80320b2447bc7130e5e1c9a476c73b0d421d4434786830412083444980610cfa0a5c17d829f0e7a038c363874f11da1d1a477c0470e76010c47788f691f3224c39e48f78e7e082444981f10e7a22cc166825b04661ce4093814291e70af436448ef88ee23bc479875091eb22a43a148f3915201843a180e30e8e0824106889303e219f414b829f0e7a1d3c34d86ed10c523c62ac882691df11dc45480610e86038c3a38209041a224c0f8867d052e0bec14f873d0d8e1d3c34d88ed90c61bdc30a874c91d7156c34b48e98e9a1bdc3a343d387a20f4a473c1d906411c5e44787488e170064385871691cb0a74139486390c61ae435d80af0bb20f3400b856d0c021d22471c4f10939238634985d091bf19fc214442b898a10aa1bac3f106e92376050829491b70a9435d48d98bee005a46bc6290d8923562fd867891a717dc33c48c38bf6230a468c615119f15542ca48cd86c6232e2aa859891670b3445948c983f20b8c14748c783820082462c35f0b290f4e1e986c4918717f400b48c1869a112245fc1f704251cd627786c88e371cd438d48b983f222e245ec4f50d9122ee0fc86a1045a0c5414748b9854a0a3a30dc61b0d8922de27d86c8916b079419448b383f208b2458c29f041922be31983fd0ce922b62ac859691570d4c00b48a9882610a2453c29b0d5522963008016914713bc36248a189c61ada44fc1f30411227627986c8912f1b2436383d7112d226e36487509133106426384b4912f18ac00c48958556005a449c1f50411224630a86c6911f15542b5488d868a001a445c5a50b461d342f0874886c30d842ca48638d760a4c35c84e1079a218a444c1fd110f07ec003488585c20b7c01048838dde1ada440c351073d21fe2f586b890fb1564340437386c60dca43dc61f0d8d21e637b86b690ef1054214487583ea21ce14e8204847307cc11c820890e315542b4485d877e2172437c58b0b0e0f2c2fc801690db0fa4433486b830a175a434c5570bbe16d2433c1c5004121960c2800690c7065c00b486182fe0a5242fc3c1097121761e086b690b71a5414184b490b305d414848578abe1a5a42ac6330dd61b82429c5db0acd214605d828e909f028425a484d808e0852425c12b042521261e685ce908f1ae43668696908b1a0c37045c18b821b7c369828f0d121ae2421c28f0d1e1b8a420c511107f143c010483d884220ee20f80069073135400b4837855217c241ac5d10bae068c419c3c1002d20c631c882f8c6e0082416c6110b2d20ae2b083b50ba920a62b18006904f0d8c2ca45f18be617c400b48258766143c25948238d361afa410c2c30d8d207e2f0881d853e1aa240dc6870d0a20661b383af067d205e14584b48e1f1c3c00c481583ee1a02409c333065e173a408c1330041203e232880708920d44406c47108ea1f0a405c23d049a1e1a404c4710fd1201e23584710fa1) (ReplayFast.packedGroup 6 0x240634e85eb1202278c35b4ad38ff60fc43e349018c021a742ad86b9033e06542c685d10baa0d2c1f2890095a3104c43e4acf882e21f2566cacd0fa211a43e14acd88ce11bc3df4acb8586212a124c1cb04920bf2564c41b06960cfa449c24f11252b1e20b8680958b2ae427284e3158717c4560c8950d712afe3f484f10fbd2af60fa8ab2957707d43404ab98d6e1aec15685f0956f07ec09b4ab58fa213c43e74ab3882615543404ab1849a093c3b84aaf849e08f43b64a5f8532297a3f3c7e709ea13ec3ee47e78fe213c43f34aad82ee174a1f3c3dd07ce0e72555c18510692aa63d287b7154f0aec1394aa587060e243394aa38f26177c3c84aa181a203ea54fc605002e0d4c2c64a9d837e070c08a4a9b830a28b42e84a99945a173a54bc01f07c6175c45c8186952b0f9c1f1833e9527036c02b4a9187ce0db24a3c559128d2a0e4f48a82951f0af4161878693d31b244d089e8950b2a14546c7ff0bbe1fe2545c9a10f2a25843c94a898c2216d2543c0d701452a163ff8a810ff12a0e3cd81450f092a062ab856694eb29d43fd85df0fe929fe1f586410036145253ec6550cbe173a53dc0db00a529e606d805894ef18443f54a758bba17843f94a7383760082538c47108ee1d82537ca6d09d61122536c44f01721122530c4cf14c129ae14e86a894d30cbc1a38a6688b31a042cc8459042d299e2e788b90c1929962e88a638b1a1cc6082873094c3128426988b9002d297e0fa8249040929662ad8419069624161da833e9173173c0cb85d68e63064c08f423f83ee0aec11f884a8e5f1bec482472d859a22e238cc1b314b1006639680188e271cbc38947158e621c6200cc71500311c4e38980188597185416549e588ea27924c1c031130525462108950933710844cd48ef8df223ba519c55b1465297630888f091770b8c45d49d784ba275a47bc19311ed267e350899e939f0ef44e74a5b88ee259a52cc19103d5295e071824b05fd295605d84ed14a7005415b4a518012021a527c6130d8d29361d984b294970ecc2ea4a498a9a151c07b8490943b0d8c50e4a478bca1ae2522c3b30b9d290e1f583dd0ced290633883df0cf128fe1d983ec943328643eb487f8d3221fa51ec4f512c128ee0048088947313ec3624a3781520c9251ac345067d28ce2f685cf077a1612518c0d7051d28be0be8016945b179c2f48016945705f41464a2983e6289e11e82048e1b1c3400c4a258d061b92511c197031127be1b189ee94430f242c64a1f81c2149250ec4fb082e117250dc695051d28663ea8a178bba1aa250ac4c10f9d284e33883c70ced28460f980470476085a507c69911012386470828c920b1a644824a0d8c2a24b2505c297040d282615286b891ef04140914619821a042c14646178d26156c2af81890519163e30788a28b131624342858e8597185c30c801911ee0b2a503c3c10c1128160c2828c940717743ea4a01898226224ffc0cb015203ea4fec00100a527ee1d9802093df27bc2ca49f9852e1aa24fbc5e10d5127d626086a693e715643ea49f1882e1f3a4f7c67b08c123661a78584906b0a5414680ad106918162fc88d88c07180c00a8604930700cc4c149ed80321c3439149eb83ee0b0c13949e9857a1e1a4f3c0130022181a178c4b303460bbe056885d002d08c6178801b05dd08a6118868f045127961b1846293c71394271801689bf137c270801693c30c54184822a93bf004c00a82ae93bb037417949db87e218442ee864893b3119c48d49d785ae013c11649d58f4a0a6c3db49d38232161a4e8c63505ca1b8a399c1f503e61e12386c7330e19273e19783b8939b02dc46149cb8dd21b8416987069393093418049c783e621324e2c1270b31270e0fc82329383156430f897a92a3000c0158950926f010c49b49bf8b9a0a524dec031014526ee30785d093730ae436349b784061a5a4dac5750d2d26ce20b891e936311bc1ba49af89e61b124d6c2bd0d8d108e0008005084526ae0fa8206842308442cd47118e2200624d4c36308c1269e20b84f1123d26962fa894e9347105c22f49a185861b224cfc6ef1021267620b84f108bd266e00180a112a126662ec8997897a1a9a4cac3430b4d264e2f08566932312f4355498f8db2173a4c6c12b042d262e49283269313178435349878c2215642ca486b8ac621aa4c2c3f10902147a4b7c1f304090bee17d85208907120c4b7498392e61a5a4c0c9030ce917262e4829492ff17642b3497d8c2a1b124bdc12b0b2d25e623f842692ef0a64139497580f601c401a49738002000c2b249718826247a4b7c0e30a4125b6209845e92d711b448d49698086117a4b3c04708bd25960e5864a92c7183c33949618c261b124afc4f512a525762ab895b8bbe15a24acc1f71251255e26586ba92ab13cc4a9c61f0d8925461dc84ba929f1bac35c494d8dd61ada4a5c61f0b2925261f88648928f187c2cb4941808e25024a2c5df0d51250e095859892830aec10a493f8aae214a49ec047127707cc10b4939808e085a49bc1f30429167630f859c926b038c291493386c61662498c24d03ea0a64102492f8bb221c2496c4f50d8924ae0fa892988261a02493c0050771249614b86aa92470a743554921898a1a9a48fc36308b924762ef86a69237104c21349198bb21a9a48bc29f0d5524562ee86a68567)) (q (ReplayFast.packedGroup 6 0x12241cb4c8b89121132644c1850ba1321e098822a990b18b437982d30dc5300e16c890c91af13dc46b424b8496300a641c7030ce932062f286b698ff177440e4a69869629a263ec0c708bd2ade1168ab7045131ee2c2858d02b216b263cc10b0529213e210884e98ef0a6c35443d187a20f5c3244c75876a12ca639c1f3042531c60e5830298df15642db4c6d86c62342635c2690459237e12888df040d31a601584b486730ce41b64c678dda1aea632c23302a208b2631c0a105253186349868b04b608b262fc4c30d4d3176262891498b70ccc1ad4c59814212e262bc33306ad3156130808698a70224043802300b11c8627a8482825b19f4104401980321c840964c5183ca19c2627c5db0b692cf64098b3c989b1e143d589c10f49312e0c285d4989307fc623c201000d187617281830c721ba434585d0835706ac30e4c458d1e0a3c14a80bb032a005a270c3cd0176005a26fcc4109c2137c4618c43854e1ae2620c6bb0d6e0aa44614c3f880a12142a34c3d85ba1b9261dc2db0dc530e62ae855f000d30de37c81e50cf130d620286fd0aa12e4e20c8b93114130ce0178a7a986307cc11b8212985f1a54346822b045e03640294337873e0cdc1cd4c2d871223d2615c0bb015e0a42614c0b7007d309e30a8a38984b0f041dc4c2388921144610c489007d307e2448080983b0ef41db4281832a0a0260dc0ad014530660c781a490f3136c43c4c178326061a213c479084d30560588326982702d407d4c118dda1ada356c29f0d592d2e37d8b4a981f096c1144c0d8dd61b8a605c4fb12c1194e329854c98131a6c34b4a1f87de287a5e9c13703862f4a603c325064219ac37f4c05841219f42b54c03898a2f1433f847a98030b8c3714bff8aaa165a5fec29f14ad2fee37586e490231a844084bf98c5e173a5fbc4b317eb0fac2e740c38c6e143c37440c18182030c3644bf3836e07aa5f8c6e90caa1b925f7c2e30dd12fb612e805297d7070409b4be9838604da5f3c0d300a52f96093823297c31bcc5f04be381de15225f0c2d90dc52f7e308864a97bb06bc0d482fc961f156c5874bdb898a1aaa5ecc4c30d552f5e0c1829497ab131448b4bd3837617425e8c18305ca0a525e7c4bd0a952f362618916979706241494bc9857e22425e3c4f114b52f1614f8206978706ec0c44bc1883211424fbc29d13ed2efe34686e0931313144c44bbb813e2eec25d4bbd8a2212ca5ddc5cb05292ee61698bb7854a0a325dac251040d2ece235891a976307c41034baf8dda1b825d6c41512f10a0614081868c37140430d4bab808e01725d4c1d9038d2e9e34782d30dea141c3724ba582660b541144ba389de117a5d0c1830ba12b1e2ab8ac6973f105c24d49bb93761b1a5cec0dd01ae0a425cdc50b10a905060958140973318543254967882611b44b34b978bca173a5cac0d509752e4e1f184b8972303541764b8f81a203f25c6c5ef0bda005a5c5c0130022182a19bc33707b60db2384c6b90d6e161c05d870897130a9c15489e3002e0f2c35b4b87865a0db25c2c19705252e0e347828f17030a540ca82b696ff0a3c0ca829496fb032c2a44b7b839619325bcc5530acd2dde33e820496eb034407c4b7385c60a325b8c687096a12ec05d83bf002d2dbe2aa89929157113422780bb11552db6004839a905b15644164b6b8afa160c1e744fd89fa235a2d9c5b304ed082e14e81f504152da627d8b5689b3137426c801696cf07740104b658bea2d8e34c86b696c3008c01f4b5f83c619d25aec6f70d752c5e34d8b1696b715ac3fb4b598bc219225abc41716ab11d448f4b5381ee152a5a8c3d908112d3e1bb832d06ad2d3620c84c708991cae27086ba87e71cac1f94b4b957213845a5461d8c3a1b1a452c5ff1149252e2ac894a96972ae457082ab09bd2d264be8b48809311d40244b4991e61ee256ac29915a92d1e24284c708322c0a5a2c6150f712d0e1b1845d8b2a19ec22e4b4186a21a742c2425384a60c060718300967f0cbc59ec3bd06ad2cee58c845096730d8c1b84b3788261f6a510c55b1442156c2c685870caa167c409835496372c6458d8450966b1a6c20c84d108992cce2a98596966310643f34b2f86a2113a596c41308b92cae14c824896532a1c25c4b2787c20ee238fc71f09652c962f185849647163439885d4964310840fe8696963f07ec58ec5630d2d2c6e1a884928e3f035c25c40e581ca1c4c38f4b198156009401f4b178d3a1fda58ac12b117d2c4e2f8882296231a642f586be961f17ac2c6470f858e0b143874b0d807602f2585c48916052c261dd8406942b038c17f40c5898a2852046c0c50119017e485873a809301242314045808a017a583c3ad080d2c161a8858896071a741a8844896030d2c2244aff853a2bf612789aa95f7140446b4af9898a248a1e9c4f707a52b7634d84d10d6e1aec20c8add05e12bde35d86b90c0220e257ac61f0fd52bce3f686130fd52bc62ad858695df042c0c34aed8532295a575c1fd000d2ba6449873887a70f4c28f4ae78ac605ec2e84ae58ab617bc2c64add855a225442e83cb09722b742284ae38c2a2002178c6bb0d6e0bc425a4ac39572135426b8ac295c317c435c4adf87c6273a56ec025150d2b6e25f841508f711ec2134ac58d362b1256cc6010d712b5e2c585850342047a56ac1cb05f9) (ReplayFast.packedGroup 6 0x45414584b7096a0f945df42378b06157c16982e303fe001400082b906aa16b400983bd0786312c25b828b00b20454093815102a6010411b854d01c237446eac8011ba71f2c52e87fc9ba3202c6bd8c738f721eb452e87b6846f12340428c730f761e5c11b876898e7090c6398dcf8f121e543c989db0f1d11fe2c1855f0a1e0b4c17181ff003e0ae436a87071b960e241c285a3069e152409d80e1022a05e400b80f308fe30c63dd879718621e026e6c1f3109511fe5588d7b0f5e1d643c3847f1755372e0028355077a0f0c1b483ec9393143c4e4827f096e2e4c15949c98a1e0b4c4e485a90b4e0e146e683890a8e372a6e6c50f03fe2e4c20c834d05160264259801707ca045c37081a50d16053c08a4dcb8566312c6e4cdc314ea371e40e86a70f5e13143d949c98a1e0b4c171801d000a000436a87071b8a0e941ec82b313920d5c5c98485088e0e3414580990a92016400b80f9010a098c0af815903493716259841906b60d641e1837707d9272636882d30e0e143c0ff800505720e941d983d905660d5c5c98419090a2d3414586970a9218ec08480e1034a07244e48dc390021ff449f87f6939329d45bc89c90f6937061d280051b7a12d413f87011b7f1afc411857f06b536f63438d3b0e0136ee28480cf0a9136e61c183c306a936de45184b29b6b026405b82929b67005c1d68a989b63036406982949b5f070417a4dad81a600ac02c4dab8026005415a4da98dfa338a6d3c59f168131d620f8c749b4b07fc397c29d0f551cae37d872b0e5d04a609486238c46165a6d1c1d91b430b541944d9f88322e4c4e784b89b3b134420c869d15ee2d8c2f588a5015a02dc5c984b9139e11426cdc6750cde06cc0c885a103cd366637986e29b2f01341344d9585d614343744d9381ae07e414a8a31032a06226c8c8830d760ab44524d8f84ba08a2606c6351819363600681649b1704cc1194d8985d2361e17580209b0b113c536803e80cf114403384489b0714b429484489b03142c5d74d7f85d601441194d7d8bba29aa6bdc29f05fd35e6166828e9aef12fc23d4d75836e19d2433c3eb01ba219a6b9c1df031535c61da8cfc9adf1c1c3724d6d82da05ac0cc81ea9ad718dc3744d69802e0d4c2244259818a1aaa0a1c2590285359e0cc81e89acb121c26c844c9ac71c1c3704d61801e021403f8545091933c62848cf09abf076c3394cf58d3a33d26aec5d30b9e044c0c34d5b84ba22ca6acc9d11a9a1b8a17dc47109ea131435582fb1179355e335865f03492f3e5e784b498cf10644508bcf896602641d680168b230afc2c886c694570a7c17f891701c22f3a12bc2a71455091e26d869b18cd090e123875904861d52123c257048e1e1a6aac76504ae1eda5bac55116ea151a617cc2f0262001a6a9c1950315354608c858a84a7072c1294d4f84de16da6a6c6330041352e00583969a930a6c50b4181830200826a3c0dd0a16351616d80209a8704c42d64d418cd2152a69fc2a30542005a69ec6870d2216341a9842f1a771afc69cc2a91a6f0a9c00b4d358d761adc15488a49a670a9c4f14c418dd6310226fc6f709bd34c6166822a9a5f05e41464d2d8dc61b940df8d2b87d60082694c62f0c620082693c5cf0baa06fc692c62f0041348e01c8c8a9a431a2468fc28d051e05f468ec099002d346e26984cf002d26a623a89a89a3308ac03482329a2f067c0914d158dc618f41194d1390060afc3dc4d1182561e3a519c6991465343e2ae80069a1b17c42e84d0b883e005c41c83a90965342615482a704fe005c41c83ad096d194e32886529a0f02bc6624d0585ca0a340df86e8946303745184d03889a114424283569a0311bc48f4cff899e12e267ec5d50b9e06fc0c34cf78b9e33dc2e94cfb8d161b6c2e74cf98c5a2a642e986e319ef158c0de818699eb0d4458185850b1629b41e681a1002d33ce00283b1031133c61d68017099a33be04984b499db12fc213c415084d33160698cc499d702c407c4ce981ba339239ac2b90e69339e34480990525339606a84b499c703dc2a74ce18c661b8266fc1d70ce933760938bfe82bb05740054b0987b22c225ddc6890d0e2eea66dc5cb09753366344868301b603741164ba982062ea40924cd7833e0a32467c363119d33561df83b899a71e9c5b787a299a303641764ccf8d0e333625d84b3015e028a665c395066a0db2664c01109d9331e3d385e10f45331601580a29987245c3da47dd922e1ee2062c0c50fa2130c3ee4cc187b20eec2054cbf856612ec25980af079213b265ec133045532ee0c18834997302dc15b4cb785d232ca65ac6370dc132ce31c86e2938f071431f4237846e271a658c1b702d932be004816e8c7b070c010423b8476271a31dc0ab002d13a631d801f0c79139e273801309d1237e23f88de9443178c5104a69866629a2627c557189d2a5e1f58a969897158c6254ba584b62e925b9c1f916e52b262ae8ac895df06ec577428182220a0260bc105182d2f9e0158be6995b00e401a4cab823e1632654c69d06a21142653c1f710f9329626289d8986304ac6184ca383fe1a5a650c9cf0965327e398828c993b1cc42e8433b86760eda64dc6a103f20b8c1154c99800200fa64bc00301452f7e0e58bde992b07d443e4c9388a20d44249844c99230d8c1b8851b123d323e0718baa991b))) (q (q (ReplayFast.packedGroup 6 0x22c0518011015602b4054818b1046374c1a88e389c8329d447285670f4538e66d782b916b638543d18de383ea23926e9c419000a0d5c2af857f0b0611342328de3057216b471c81f11c7a374c71fc8e50f3a29743d24e3d86e61f2271cc697022a1a843688151029e0cac1764de38abe168450a868f03f61b8437982ec942b1a5c08a86a10275086e11b801f003a001415c8a150abe15fc2c18de307420e941d983e507b20f8c1aa8389071a168c2cf821b05e638a471ace270627151c189854884370ae410d85470a92304436886f501c20bb40fd8697082238ae7158e35156238e471dcd7b0f3538e671c8d7d0f6d38e614d82fe9c6b1ea464a87fc9c571e9c40087b905361dfc3dc825505fd086e00082b91c561afc44182ed03f6354c08a81270442086c71a8e37810a021c05880409c6b38d441687b70efa2cac3d24e358f4e1ee43f68aed0ecd38ae70c813b1c6238ac0f889f30cf638cc20987d50eea1e2c308897a9c67104c3eb49f3900e1a0421489f29c57000408a81710316004405184b5082238aa718c8010ffa1e043cb8e2f8c2238b62ac897a9c57201c7118e2d1be238ac3f54e2d8faa38ae2ac85dd0b75344668887789c4722a43eb4e198d420b646b14de3846e285400e801f1c320bdc17985830afe157c15c8de31c4614141f585cf1c3e168c1a78e271c53225435f4e279bf22ba4712c4130f3d387e0fd800506aa350c70f4e23803a001400084b70966028c2088013015a02a41aa8389070a15246df88071be7372c6f98e21912220026f9c807112237ca70fc115002a062a6f1c01d046e007c70c82f3142a15fc00280010572167c47783550026028c25b84b909de141420888071bc538764028e1b928e1ff270cca150b06157c11b801f003a001400082b90a1e385c259808b01461a540098011015a02a46df835507120e341bb83850b46167c2a483ed0c1e18dc0c58115024e04ec110821b05b2021c70c88010fde1e043dd82530ed138662cb867d0ab2275413987a49bbf377c3e94a15846e007c00e82b3000200141ad80130146385c17980150572285425b84b90a0a0fac343841119ee37e435f83090d6d385e28784b6942b0acc00f801d0572381c17984b7097213bc28286870822201c4778de2939313bc7004237803e07fc11b89c9172610641458a150abe15fc2c185a1022a1a5c111813a9c2b36bc2b54e138fe61f14708c363129528564e48b9304fe208c70883e3189608dc50a87358e6a2a12185c30d061619d2708c23713922e4c13f8a15083212cc1d988231c1f2a1415c8e0a9c1b382c54243018f6e1fac1808764950b2a144024dc59b8a1b1a705cdaf0d8e38262b58dc58c3e1fca50ac419000a381c41283a506ae16946d782e3057215ac3bd8791155e37324e4c23703fe007c00e800500020ae46e2855f0afe167c2c185a106aa004c00a83c31c122724277850507d6382c47786bf0d6e010417a829704fa0454110821b1ac21b243de87f10ed62ac450a4e0b900e07fc00f82b91bfe0b3435186970822378e3648dcb900a1f6c6f887f0939308dc6e28e09000a167c1aa83bd18960f0c2d085830abe07fc00f82b9139212dc6e5828b0c1e195408a813b059a378c2a680e10d8e20143de8ab11af5378e0938de31beb37d44024e098b3e143c3198dca9b8b08dc00282b31896381c6e28e0589de36bc15c8e049b8b001411b82b31c0e312c6d782b91b8a183c3638e02951b2a344024e078a1e18cc6e24e058d92380e2b587f89c0336bc6fd86c9151937fe0f38c829bfb1a5c08a82230d452a363fc8a8d0ad137ee44787f69bdf201427a87ee9bd3200c27a87ec9bc7251c6eec59b06c61f1a6e0c3630f9136be2aa85590fe508de11b81ff003a37742af85831b822e4c1a88353051609fc04c8115002e350c6d781a503be16b26e0cddd0b0615fc2af823703fe0ae46e083e30a0a312c6f58df908221a5c6f484b89b8337742c1857f0abe08dc00282b91392378c1c48377070a379c1d98def082237046fccdf9100220143fe8a3d0fdd37e64038df31bef37d436388bd14ed37d63f88ca50fb537ce3eb87ed1be313142124def83fe1a5c25a8de98d460a2c11181149bcf312c27483ec9bc708dc00283551b960ef462584e89bbb08dc0028de31726379c1d284af07b20d5c1c48ddd1b83151c2a483131b81377611b8de317260a2c13f8de7074a026400b83b3104607fc15c85a9022e06940a781151b86377453a8de9150a2de46f24ddd90061fb427a8ddc9bdb1fec54087f49bcf378c5c9827f1046106411b8c4b0966379c6e14de992fa2a126f3c4ef05721b245424de3846e0acc6258de30d0e10446f385051bd237ae35f86b7054a1c126f4cdc3100e376421284c51bae1fb26f3c2370566001462584e91b89379627a87e89bc7312c2598505100e22a46ec4dd19ba2370a6f0c6a30d2d377e26287e89ba337446ec4ddd8d92200a6edc5570ad537663e987d5127e1f5a6e8ca75100e37442158dd78fd224fc3f54dd192421fb2239c765127e1d8a11bc0050a1e272411b446d88da1d7423987d088db119c2368760939311fc1d28d391b7d11fe25984b70d0e09fc35f423783fe27242af8583046e2e4c1a88353051609fc04c85ad022a005c0a781a4846f27242c1855f0a1e0b8c0ff801f003a11fc11b85a30276) (ReplayFast.packedGroup 6 0x1f54750c7bf14ba1f5a73ece7d0dba0c142b98e9d0a1e273c2bf821b107a1a5c25c8031046e080a52dce2514b61d5a74fc27313aa0a6c3d68a5d0f713a7600e89cf1ba53a6e74c8e8f0e7a25de0fa89769d331f6c3d587ff1d2f07d45684e95810208740444e9395d21eaa747c87b0f6d39f610d8e7d107a12d425980d5139e3a1e00f82ec9cfb0c142b9857f04361a8441e83138d2e12d425980311c910c1618284190626086c6cf80a11c9212cc13f8823199e0ae473e89c8926704ac4994e7d85ca39ca724c32f000d0c4e1828ccf08320c4c34d88231b3e1adc6fe8309166a0e2459f84b30dae14b41798e43803e1452189c3051c9239f4721873508323a4c7438e8f139e0f641894e9385723902748cae91ce93a3e20c84b29d1b08f43cc4e8b9b3e37f42264e439c920c1415c89c91b5e390a743c3891d0d3a266fe8d9e9c8710642598e430b4a2cfa743cb3f09653a163d28e839bb61e8a740ca6b0f4d39f61828ccf1c920bcc39a8e7c9cff14ac29686749cfb0c14650c419003e328273dc02b00a539e67368c829c930c146cf80d51c92143c36f86d70a0e39b401081b71cef19d42b74e758f4a1e8c49f87a69cdb0e141e184069c930c146cf80d51bfa106410d84b3139e0ef41f2832f003e0d5c003818f0712025c22680170d061b846e4856f9b5e15bc4294dc98cd61694379812111370ac40d2447f8a0a0082182c3050566372423f8e490dae13bc44d4e6b8242069244dc2b91135398e72b84b91ca302840034e498d6e1af43438e509b933724182821b1cee0ae44e482b3109e20ee41d84b29b930c141598dd304360ae400f82e5107a12e4259827f09de272435e8e6d1c910c161598dd3149a086c6e48e751cee0bcc010883d096613bc1f58e6b0df2398c18286bc9cef0acc6e98e729ceb0acc6e982b91cea20f44e484b29ceb0acc739c0211ce3143c737c83d0965398e37c86749b93006c159821b107a12e46e484b31cc613bc0db81c5003e293415c8e490cea39b637b85149cc7006c16d86d70d7a277c0568c9706b53726159821b107a12cc7318dc909de39ae15c8e489bfb00946fe4dc985b6141c6e44e63836e0714526867505721b5c4e44e578842001a429c7f70ffa214c4004a7594ea1aa2720ce5f150911f63e3847d0fa9297e3d487bb14be1e02526c38507860d72118c377065a0d6210dc21b0462333c0108a4d1cc6390472b4e638abe160c7314e65853e1ed272bca4d0462367c13f88230832086c4e784b309de333c01082e505723802594c6c91009293610d8231199e00840de81c508322ca42af858306a20d4c2e889cf1b3e12cc526808b015a208c4638021037a157c08a81c503f607c42e882b91cca13bc72b85a11cd2388671088049cd31b2447287aa9ccb06dc0e282b90dae141c20386751c7f3754702ce3f11ca1e9a667c0dd01aa2282594ce410462006c73283890002086c4e78ccf16523812733c0f5002d333e20c84b7199e37f42264e65803608c4002800106ae004c0518d9e9cbb29d472e87f68adf29d42b786a9053a1e8a594cb291c83158c7294b29843636240db81c5003608c420c800500020ae44e78d9f0966022c0518dfd0dae004c1ab8389070a113433a8daf0e6615ac7208b168463086c00282311652157c2c18df31cc6008404f80dd096e273c1d6818506aa17442cf86409cc707fc0e08e6182fe04526f9c2e505ce0082594c231043600141ad82b306b200546f98b289cbb1ff42ed88009be7037401082e502fe231c2778c4b03fe0ae46f98e5d022a04942d28e489cbb1a1434886bf1ca309fc25c4e498d92391e3fc87ff127e200a6f9c2b9189627226ddc7f91bb61ffa594cc4b057212dc04f802105ca392a118c005000208c4348857306b60acc0098b29096508c610d8e47070a0e24724857f0b06168c1a7859f1ca2273c72980211b760374729802101aa0ae425a88070822397473082311c5237ca730c80705720b5c3828b631be5397e36486c70c2a37a272ec6951ca600846c482dd027604542e58bbf0e0e1afc72dc2971cb31ccc55882069ca707140de85d09ca30ae45268e5109de03744338021118e173c0de81150d2a07c40fd84b9011602b435f8e531caf1b2472ac783049e1e0c42587989ca70ae42838e3113e623947124e51896e024c01088c7037a045434a84b29c93086c7238385000a0d6c1598dd3002600840e285cf1c92393e15c8e4b9b5e392a726c6fd0ce9392e2b58e0b0ff1392600080a3096e00840db81c505b61b5c28384b90cea1a1c35b8dc89c8f00141ac83550abe160c00983bd149b29346e9c0dd01aa12da526c0010042231c05181bd09721a5408a423785d2008210dc237043610646e98a4d07120d4472385630766173c43384b29c8f007400f82f705e610640008b93014637f4054844d166a1a0c6d781fb0002390c098825b1476014c1174e4395d21ea44adc7a312b61e92669ce4515d2334a6fec0ab0145293600e8237003e374c17b81fb043610640008e430abe15fc2c18a4d07c60fac2e78dfc949b10645268419003a007c17b855f03f600046fecb93014600440c58dfc9ae707ec2d68d4304b604546b981649c8b2ba43d44e43803a08dc10d800500020d5c00980a3172538e649987cc9ba7086c20c8237003e0074000850f104a12cc5c983a507ca)) (q (ReplayFast.packedGroup 6 0x2ff43ab4ef3853a295a778cae70dc21a2c3478cfb1ca612a46688eef806a001a776c2e905d620bc70c4ee584360424433838507922d3c25e862d10260d6c2688d1b147e3b94775c6f316bd3b962d282b91b122ac458a888f13913906425876e962b1ea43cb8b150f0127263d188a70f69219e1e48ee506b9042615c81090436219c26889c91c813b9e17987031aeb07146ba4e418436219c08484d1098e0ae472088671dce086c2688ee98b4a39da773c21b0792219c772c419167e3afc1ab4e7795d21e943d1895d0f51214e66284ba8213086c43384d1098e12f4084850f1cda214a084c8670832086c0848003065e3282084c86708323b6c10d8d1b09a210d422184d3098e11041e48357071a0e1473b81091db93b8e4c180a2821312f40848edf1dc336bc39b4edf8de618cc5af4109897a0ae417680fd0d423b5c74a81091c320f944b98ca0821318cc2b286e10226042433581a5052e295e35587ef0f76295c3b44edd80423b6e00e80d51db3273c25d4ed78d423b5644486969cef086c433838509a2134c2208419003e006c0e281b7139e12ec05189830da239da433c21b10ce132c25e8daf100e15ac769c91b0fa5219e10d88e9149a0acc15c88671392086c766c8e9083e0acc75fc00319430c1425d4c5997661f62446ce5d0d4d219e0018305083e12f425d885381ba1b5c36f850f004206dc6d786750e6f39743538852860b02bc06a80a28437086c182873710ce15cc729888d0696333c73e8ecc911b0c1443385731ca61cdc10d8c5901ba39cc4468c5901ba1cdc18288670ae6394c75b8ed290cf219c667873718b23284739830504363afc6678b3f1da734ac7694ecd909e001a62cc21b060a1cdc4278c5890cf1cdc18282b31d9a219c769c5cf0ba61a4414584b89d9b12cc25b86910516175239bc3050e6e15cc729821b1d9a3b4606e8eca9d9f03740104ecd860a1cdc2b98e53043631d4766800718af108462b4ecd81aa3a76003842109690c4e75b831306a9316663a80068e6f328410d830518b2333c39b86851d3a3b2e54b80209d3b106462bc9fb09651cde650821b060a316466784191d5a315c001802117260fac6fe8e9d0e6d315e10d830518b2333c20c8c571d7f0d0c0034c57967e12e405180130022315c67e4b3d904a008239bcb3d0e6e0d5a756c419096612d459f8dfd1d3b0e242264ca1860a394c2a98ca09ba71b2467bc9ab0f5532862b5874898b30acc6e98309004220f42598a9707d6316c39bc01519ed0c4e00a8cfc861307145568cf6860b086c182857f06120c4c35f827f054e0aa46cf8017069e0d2462c431384360c141848313069639446cf431384360c142c183091d5a3a7415c831319421cdc2778e731c92001c20f8021069212e4282828b04fe026400b81a503c63afa759c84f1c9212ca650c3131d3a328417a4ead803e06f40db883d139e20ec25c800704fe02641a48eb299430c4c39b8e9d05720b7c6504e7d800e39ce01083e31075328627780210a0a1b246fa4c599d6e398a41dc42118b11cde4278e4910750c4e74e82e5107e0b9474e884f1c9239ca184c3050afe1cdc1898b6306121afa189c305062639f4650835105723a4c7108eab10f618543fd4e938ffe1f3452e880299430c141898e7d057216847498ca109de3ab2650ce9d19420bda749ce7d060a168415c8ecb09de1b247494ecb84361cdc16a818f060a0c4c1a984190b0612cc6cf89cf07ca0f647248097002e2d7c0f1830903493b263fe8e110f953b1e1b987cc8b6316c4762c87b1d870dcc3e345b18f561ffc40287cd03ea0a74354855906c616542d8827094331aac2628a189d831ffc40287cd1006276c3f84ebd8e662ba43d28e2510f90c4e73e8e9d06260bdc00f89cf043620f418282b9096613bc75e872e9d7f1b24734ce6910093af627785a11d5b1b247134e6f8ab224ca734c7ff0fb6200c62e87f09c6b01bc0b24c4d989a1dba713c7ab0f3207dc72a43139cfa1cdc74e830505720b54189868d1c6a39a42d1859f1c4d39a675b84b9011613bc36487ab1bc6201271ac4b31d6e167c71a43139cfa0ae418984ef1cd21cbe7378ead0d921cba713c2b908fe389a734c3050afe39f4189821b0ae6167c2d0883d1d6e13bc15c869703e212e40458ae91cd21ea2189c21b107a0c142b9857f04360c4a71ac2b9139e0f6475b83890b4638d275dc47508d61efa758ceb10fb53ae645e87a09d6f0ef419783549d6b18543d34eab8d8e35f63d587ff1afa200a73ec737060a086c15c82d91cfa10641a883531b3e022c75586db0dba1b4425989cf07b2392404b801716be1ccc71f4eab8e6e0b6418285730afe086c34b8031040539f616d82d90ae615fc15c883d1cfa1b7436884b3096a273c1de832f07b2022c1aa83890b46167c2a388071c623aa4215879f0e662392754c7ed0fd61e3c71787789cfb3a7441f83128e6f3a74182821b057239f4179801f107a273c39b84ef1d562d8c25c8dfd0a2a14b459a8ea89d573a7473e82f3003e273c10d883d036e06f418285831d560d2c1a980070972025c1588eb3834a005a758c4690f993abe4b887cc9d5b1aa43648ea49d571cdc2778e7d05723aa63648e989cdf1ff4402896110011cde74e8e7d05e6007c4e7821b1cdd011602287369d4f1e942ee87a69d4b1ffc2ee88029d47) (q (ReplayFast.packedGroup 6 0x98c71b80f90a9e1b541f68df299c705e40034c2d85c60b4c15c86970da2153c0708e31155e35ec397c7b7122a1ee2129c28704f6069210ec2e311d2087440384bd19c5087617282d303da0b9c17183c90572087441c82a7034a2bdc14382258da21a5a10ec263097a13b410e80b518a508765588e31100e094c33f8e33122a1df442587928213086c0848573043a394c11280051da211a2112c21d021215cc10d83c9044a106425288f50baa168c41e817b002e133476b422584361cbc10e81090ae630b4263822501ba29841f58514985b086c08484bd11ea168c5d98ebe91db12842e783eb0c810c1e21a8c2c844b1cbc10e81090ae6160c2bf821b079212f415c8ef106a2110c21a84d11a36089477d85a1060e397c3d54307924623b2112ce5305723bf42d0840f1c4e292c179825b03be0da45758697044a088c0b2800d000e020c0108035060e28fc04581a50c1e05c477f87a1125a1eaa77fc1f504f13bf615c8efb95d21e8445e87aa9de312f447a85a31de13b5e25e8ef08e5f0874084857304361cbc650c4a10dbe173a397c21d021215cc2bf821b079212f4234872f099a131c265801711ea168c6508421094a17540bd800699430ae476b8ca105ba2ac458a846b9df611ac491879e9df73b2c48d88a70f5d32867298efc8e5f086c10e8469021215cc729857f097a1cbc20c835109a6110c21a84d11a363b5c6508efb05ba3bf677e869713f633ea77ec9bd11013bee15c82ed19a22ff40678ef78102058c0414ca1843a04242b98e53043612f415c85ad001e18b42e785d10766064473686750de62ff41318cd1010911a620f84688e5f087408485731ca615fc10d84bd11ea168c2cf8ca1094a173c31b872f1b130b740104ca19ca60f2425e872f05ba2a5c2768b2b815e22064fd84ba8e5f0ae4403891b0f3e1dd43eb8b2b0f5d11a600183b5194108766c481090e5e0d2c1a28005043a037410d85830afe0f2423488390996145400f82f3031e220444a8311034911a625e84689deb141429485271de9261636487cd0fe226144014eab899a005a6c4c1090e5e0d2c1a2821d01ba086c25e85070dae143c0108e6d1aea36226e0c5dd1b813626403891b1d451cbe77b821b1b121344084821d09de0ae475585a10e5d3bde10d8d8909a204241a884c7043a12f42878e6d0dae3bdc77ccdd51d4f248c75386a69def037477acd750041362610e821b021215fc25e88f50b46167c6c48ef509963bc277ac4ef05721cba6c4c4bd0dae143c77a8a9715ee0a5c6c48e589deb141c4038ecb12461f644ec87ee9d7f2ba43cf48678faa21ec3ed446988d2248c433421d843a107c1978ebf04353b760fa8bb488d31e7c3ce84691d95219e3ec87cb08d2246a10ec109043608744338edd098e0d4415c8e5f1d253b76433810905721684755cae90f4a21ec3d54867843a219c10d84d102120d4426384bd101a375471e8923122a1e92501c215008e1d5a433c21b021215fc2b9821d08323b5c76d84d11a36134c2638583097a0ae42d088671cda19b400f83d90976028c000818f034a0a5c55786ab1629219e68d84d10832219c16d8edf1db9219e20c8edb10ce0bb210ec1090b0615cc2bf821b057223d4616838d06ee0e142d1859f043a280c2658eaa9de3201c766cae91d971e7c71284249d57397c74c4e2b822a001a501c4bd0572388475586a712463ad47524867837a06dc44d421d897a087441c84cb10ce2a5c4038a0319c710442128cd38faa1f5c599c7751c5e1e2a54bc6ef1101280e76d82ed037a06dc72d81a490cf132c40384d7097a0bac16c86a101fa3b54210804105723a542088253884a1f5c3e887750eba094c3d743098dea338a10ec4bd043a38c4355830908d60bda417c47708d61d72317c9250349087610e86a11daa104425282d9057236241f686d50a9e0384715421d879212f42768807017202d410e8e310d560c2648d82f7853a1e7a110c11503e227cc71984131405087640382b905b21a8474a88890d2e10442128a570f3e1f6414d87ae8213086c084862f01ba1284184821d1a56204a10ec109043618bc250830901ba20bc68d8a4b09a2110c26384a3093e0f241ab838d070a219c54b851505ee001c1f588890ba600d460b8191043a08840b28cd2952f037441f486781ba292c2d288670a2a2a5c2a98ae90ad61e8a433c0dd0dae1b7c2878b5f1b120bb2417c3c911d2316c0028eca8c5f042410d83c9169e219c1c4838d070a3b3420c84c709a6110c2688d1b068620bc3178b33098e134425e8ee51ddb1ea4476c7ef0f2e23b44024ee58d4e248c6634eb9998e1a9a599cb331c4f007400d8ee50c822b9a599c6ff1c4e183c0e282f300420ecc2d484bb03be096c662808513fe0cac0cf819502ca17540938b32949705ec01085631495389e15c8ef11ca6154c72f8e028c5f346c26884c7083212f415c85a50c5e1c865748eb91c4d18be77686310c5e1c84773c2d700411c8677380cf1d2a2ba43d0879b0eae1c843d54eed947e2b9c7728ee705aa0082772c0d901aa001c0fe8034905f086c08488671d9a0d0c2218385071a0e241e48b4f1dca3bb416e82db105e3bc651f80209ddb13442638eed1a3613442638419097a0ae43838ef1038a0bb466880cf01022ff65fe8ef38f521fbc3dd8aed0ed12ff677987a10f36) (ReplayFast.packedGroup 6 0x1a7c6068020822715940898021021e18d4371866b038d1a7e6d78b5b02121a845f8850f0a22008408486a10e6a1a7c44486970882367c045834d0c6a1b8c3358e4b000e00ac04b8233002e06ec6e44e4b826a071c0b88e219c2a1e8c695c1f519ff0a7413b49858f4625dc3da469f91d20d6c159869f177a12e40098ee292b723344ae87d31bbe2eca466c9d5107f1f545ed87ea8e6b04246d78b3f06ae0d642d58013002a0f0c1e48cff1c0e2ef404580a3000200840c6863503b6071c33a812702661bac379827b8e5e14dc3998735053a09ec55487928e6b1e8c466879c8e5f1fdc46687ca8a6f378c4ad43118e660c4423fc79313aa2aa2188ce8304f70a7453589451546086e15d87b484272724355891d13a907a630a861f0ff5058e28283ec8213042410d83c9097a0ae40b1841f065e0cb46958a57042615fc2c1834503d220e426582a715ee28ac010827b081e11fc3828311034a0a2c25d84ef130911fe41f86d507d909ee0b181091a56084c10d81e910720a9c2bf84cb06960d1425e82b9129e24dc68441e982c6084c1a583450b0615fc084841f1a56295c199832d065e086c1e481e90e6a133400b85370e5e1a8c34b828904f612ec23f8a2b837a06dc0d2472f868a12f415c82cd1d26388448b8e8e8a6f107c25e82b905ca0b8c169883f004212ec14486970da21b6c1f6853710163754515872e979717743dc4735883e12f415c84ed013212ec277883f130907a610985830212058c20f8d2b14ae0cb4197821b079207a426680171dea107c25d828b04fe0694336873483d3084c10d83c90212058c197832d083e34ac52b834b03d2168400282b909da004404c80bb097613bc5e586c904a52f2e16f81f9179507a620f82e503d200841ee83fd097602bc27642138212058c695821b097a084c7258e4f89a23b82695c333065e107c2ea8e5310260a2c25d80dd1a55392e10d8213097a3832707c93f0fa938365d98dd89af739742b38ed2907f0b9441f421382c60ccc19781090436084c68d8d750436084c25e810909a2383c1698daf1a4b2d6c2b58cc28427058c199832f0212086c10988391a4a35d60be85d49a4b04245268163065a0cbc0f48e4e842704240b1832f065a29340f4841f0572084c25d828b1056392a684cbb30fb51cd66ab81a51aea196410ec3ed0041084e0848163065e0cb452681e90666037439a8e531a4a204a0f4c2e505ce0084287863307d9058e084821b079212f415c81e9098e134468d8163042630b468485731102397c10e4d09843607a40b183c9042630b408484d1098e346c25e8ee11102154c15c8e5f13271fe44018993100930b62d085a506ad292e27a87ea843b1ffc40189151009084e10981e9043a292a52bc0dd1db5292e10985a8843b0d442d64213843607a40b18d1b02120ae410e858304260b3415081e3034a05f41298aaf13f721ec183c77d1b9a1e4a129c79903e63952109c21b03d213440848441043a160c1a88573098e058c68d84190e060c1c10982f50d46007404f80dd04a63b62109c80d05720b84763893702fa084a49bc80d1d890c1e00f8e6d1ae9087610d81e909a2058c68d81090572087416782d10542078c706817d149639aa10ec21b07920d5c1c2816303d2346c2688443098e110420c81090e0635d410e86a305ea036404f80dd1db60c0434b825303fe0482180c6930ac63bba129c17d0d2e174432c8252843b0ae41708e0d02fa008469483b30ba5084e4fd85d482c7086c0f484d10886134c263830702120f2425e82b905ca0b8c16982e701fa08742c1835114ae168420783691af6084c00681631baa020c6e7880b126d084e6ea8dcf101607cc10a82130086049c040826502ca072418087dd922a1f7252bc1e9043a0d442d6810905c6086c18381e908820b9c10e8351001e131c16984d301fa110c131808909a2346c20c810905c60b9409d85830ae60b4c10d84bd0572295c14b8c490d2e30b436e8e6d0cda0f6468481a49c4f07fc0034c2d85a61a5c36886db1b360454616421d843607a40848d1b09a20f2425e8b4f06ae0e1417182e705a60b9415c821d1dc235ee0108a3f8a1e18dc51f4c2d9ca20a4a10ec5a5043a05f431689fb0ba5219e31685d0843b2ac470a87911b9a1dea0f4c21b060e04241e488e911ea15fc2b98583071a168c2cf821d03d2133400b88671103394c0be85d10baa0ecc3204867897a0ae45d9886683d323a41e481e908221a5421084a7094a2204476cc4b000d220615c8df910720a9c671829283d307a472988ed110230b41d985d51a130a2c25d4c2d9ca619042e882870d4623aa440c2e1059a07b4684888083d330b40f48839054e2bdc382831104a637820f4c2b9155e12f427686ff1c62004405c80b5017635ec71382cf008607a404082670655389e3538ea910ce11e4212867f042a37de3c985dd0f2935ee35389171d1e3a92616c2b9059a1c146168ca190720a9c57b4c2d9bf238cc6fb8e20843b086c47488f50b3e168c1c28377071a160c2b9857f060e04241e482e505a607b410e8c2d099a005c0be82530ba2175436d84a511d530b617282d303da32846848c2d094a312c41e4d09907234240be81a4985b0b9c172888189da0264440421d85c60b9416981ed05ce0f2425e821d0a0e1334265801704a630b421084a500b2))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c7a98f5516f2289c3cb4f55944e1e425bcc5e116f13d4e51387949ea300ec7a7c0210c723d2679180069e8f1444474835b0566201c00980150972022c54389bd0042000431c8cfd0ba6154c34581711e6e1ccc62a8f3191521f6262acee51bbe159c66386a504ed261608987211e76169c0848cbf069a31547a386830d123cc425984b507663d347a48985002d3d1e089872118aa169c65f834d07123d1c25e8ee51e9720043f78a0d10093bb608b8114930b042479b89851dd9345e60f808504c203f24c2c0a30002042408987210042074c04586ff1e96345c0ac832313093d3600d86411e353d2e2d3802103a605dc0d2829711161aa27a4c08b0dfe024c0568097015200840038f2303720c9c4c2c88f0ff23b644c24f4789660ecc2268ead1e1e3d0600d864098ab315425e8f409e8b248c3d34f438c7205dc2e84f419bf6223c49187a298ab1c8479d81130b4e0ddc1c28a3f197e0d3408484b3096a315434286830d121ba4372860f0c72172c38380210126027400b800703be045c0d28115052e049c0988bff1e7f28a43c84c558e4212d42598f3b0226169c1c48cbf069a0e34084844d1d5a3c3c31d80250196034c2e585c7000e045c62a868f0d421b3408a8151029e021c1948a711e7b090c0224c5581a6032c3728b1918aa1c1a79dc1130b513ce625b85490196028a79bcf3300413cd653587a49e6704cc115823304be39ea798c44111d13cbe72e8f2d8d52370a795c6e91aba12ca794ce5d056612cc28388071c1a370c6ef8567150219ec3ea8df10fd53c9e7218a849e4b1c042a680cb01f13c8676c87bb16de1ee278fc4ef1e23391c721c1e90d8935761f289ce986b2a14545ca8b1ce91c862b781138212044c61a83111e22349c3908c2d0b4a00541de83591d8a39dc38f869b166a3204694852d1ab9380e15f82fe9a4f1a44343841919020acc53e4721986a0c4408987210d0a1a6c159871f1a4d1c8608985ab0712042461a83111e22320447786bf0caa1bdc721834d166a39dc78780b7055e0ecc57381951a1a154c34586930a2a006c06d81370466380c57487210f360afc3c24e4386220d6c159801509661c7c6aece431ab93c4631686eb129a39e634186e2986b30d420c83591ccf16947884d198a123bc261acf21022630d468c871e986b044c61a8d290d0a044c2e78d19875a3c7a61ace791a32044c61a8c2d0b4a07940098015077a0d6476284b91cee2a1c22680011a5239fc726c5d31c86061a61ac1131a52044c2d58385071239e468c8e4d069a3ab42268e770766145437e8c3516be399a791c56303021742726c35b0566005425985cf0ba6158c0c3801f03ba393428a4e799cf23c861e48f1f985a3c4278ec56302f6175273ccd1902263c4461685a5002600541de83591d8a12e473b871f150e00046948cfd0ba61a140c3844d003e076c73f8e789e37024c04e8f0d9e1a005a78cc0d3013a08cc08580069b2f08cc1158d97000d3c5e0eb81c69e2b13bc541ca830ea13c4e3de892d0f653c465748f109dd7372400b4e7789663bf425c4d19822618b468c83c911d2346c1ab83851dd6044c68c83c9169e0d5c1c28a3f021223a468d8c2d1cee2c541e48c2d1e2539de31686a117e214442508aad00413466089862d0212209473b83851a321bcc37386750a222d9a68ccd191cee169458a8f13955e21d4788c88f0f453c3e25a863b004a3c3657380069e13009c0034dc98076001a68cc109022639dc1c483851c96209431686a117c22fc43718511111237243428a7d0ba20acc2578447056234646d981770041346600880bd15de346407f4dc98212044c3508bf10a2218b43718be11cee0e242d288250d2e158c7848f0b069a113400b8dfd097217346e44f0b856600842e984b9037633141194f0980260d6c226803d007609a47424e778212044c3168b3f06ae173c2e984b900260054345869302e22bbc0458cc519f208cc3798e769e0f247c3e54e778e661cf413b8279053a1eec15d87968227044c343841911d20d6c1ac85a51cee23bc782c9df0d7d3c0e3f5873511793a161158007026a0082089c1130b4a2ba47424f019b3e2cd477ec0d71bf9044e089831106ae0d6441185fb13bd2a9e0fb8aa68d3f12cc159869b0d3d260637e8b671301380677e8e009da311d43ad41139da2044c77fc4ef1c122a1277ec6c51df7187c39a4e099b5e38243624ee3950a380477187a905861e5a771caa305863b8a77ac8270f953bc61c483850a8d3ba63d487fd0f2e187c4104ee39dc61e8a551caa30f213b8e4ae87a495471e4c5518a809db704e40c681c69db31e8c15e87b49da33ba4762cb3f06ae0f242594e8f917a21ec3f54e55998a31925adc7a9057a1eea4adc61f13591cd63d282bd0f6d044e08481130d0e1a3420c8bf111d2141c4a688410c6a1b8c3798daf12b62d6a089c10902260c444a6868317e23034420431189a223a2089c73507120e1472581130b4a042418886f31caa210431a8e8383ba19d2735c5110041395637985a5071a32fc5f886e70d0618d431986590d3e273c22184bb1b5a00840658329183e099a725c5070de2151c29bc4c711d10c4658a8daf12b6392c6cf808b062214da725c4bd04252c563d487810f2e1eec12282bb16291a7e2598ead003a273a089c1090d422fc4288850f0226) (ReplayFast.packedGroup 6 0x2c543a1842b0e8d263e41281091e8e1b9a4b3c98f0965233675b85359e960082110c5730b3e18b47918312822702242c18573021214d4089868f1e5613bc28789cf097239dc4de8031002602a41aa8389071a168c003810d022207ec6d68e31010208845358a5a822704240448535022615cc2bf86970d4223342d18e311d52286439989f3053a3892472c9cf003e004404b818b022a3922466ceb706aa16b425984b90a1e1b3c0108dab03b21736191832704c227fa089c5830ae61c1c44184b30972143c089868f137a00c437180130c7a18fc1aa8007037e168c0fd8e310442371a089c5730afe1a5c35085cd07120e342d18e3102262332441c9cf1aba143c3734113896612e473b84ef011636b413180850225173675b8355091a37542d684b3097239dc00988cd09de2e3c0458cc51dee044a29ac0890ae615fc2cf85a11d6e0d54246800f096612e473b8013078613bc287808b004226f466286350d2e1a84367867503ba03f40408b15119a044e3998a5b10fa239420983008113044c29a869108320acc2e6801d003602242e788830c810c463dc82bb0f290c0662a878a81130c0418885350842106452682b306b6004c1ac83890b9a264c1c6868d0226259c34386b70d7e10443828315063601040448e91185e36bc4c2c7330d01259e00d801d02121444474c63f0dd1173629a841906b6005400982b308421a4418083110b9a173c2ea853719f91736180853508320c441ad86870d6e1afc2e686fb13bd1736180853508320acc188842106b6004c05184b709de0d641c486870d6e1afc08988830e0a0c5418d8e91008228ec61785cc91070c0429a841906220d6c34386bf1106277a29ac3010622044c29a801d0e3e273c1d682b3167e36fc44a869b07120e1435b88e90e0a14245be84b491d30c0418885350e3e0acc59f8389166a1a6c35b801d139e0eb46df8297071a144425a8f0f0196034c58c85c70d9a021c6048235176114d61808311022604244748dd9130a14d434d88230d6e3ab45a582970a5a13bc2828b4d1cee02dc1d68b3f002e0e340cd819f032a16a47268f231a1a383c345869318ca001c691824312ce374c67b8a8f1d693936307863d02ca08d44b3c6c519ed14d64748dd9130a0c04188811302120d6c1ac82b3002600541c4838d096612e473b85a9137a028c66284ef0a0a000467e86850d161adc5a58f370a6a020452d89e90fb61e644b3876a94b7296c3c24dd991d20c0418881130212169c2d48389071a376434d8823069a2cd435b8ead052e38a46fe80b70e0a0abc5c986cf0da606547918d0d0d26383c6328733000e348c12182069c1f008c0034dd986220d6c1598013002a12cc25c8e77137a028c6628e4d0002143c0108cfd0c721a143458f0b110603f404088071e79315615d87ae91d30c04188811302121a7c4748505139e12e4707835b1bb2004c00a85a91b5e26f462a86831e6e1ccc4944e0f8d363c0429686b698ab1adc35f86fb055d23a618083110d3e13bc08981090b4e16a41c48f0106b60acc00984b91e22028c4de8f010a1e23a43418f370e66201c6d78a8b9c4624a4513ce0f0fa523a635b87218d9e260a2e6ca8b1c8d0c0608981090e420c043488419084223a41ad8359149a0acc00980150712173c2ea8f4b19fa14dc2e689938a123ce22e6c01d02e2106434a868d0822201c3208511096e022c78c87330b9a10a43ec45cd9dca31542aa8dde8a6f028c0c083eb096d0c0618085370b9a142476284b507120e145be45cd82261c8418089850a6e042451384ef0a0a169c2d480210712264c342868b0d26158c0038f21069a113473b803b0b8e173400b81d3038e04cc7ac4f2189de0acc25c8f331eb1264e01085371e960acc7ad86830d123d740dd8f59121a264c3648f2111e63d943d44f5b804211347ad8f639e960eb479185d102ee3baa7a5c5cf037e1752513c1130e420c044c2853702123b1477884b3096a0e241c2870107660eb415985491d5a02a418e86850d061a2400b8cc5004208b40bb85d10c1e289a79dc23d04a21d52513c993111e1e8c4108790930b14dc28388251d8a12cc25a8389070a0eb41598549019602a47568021002e1a147a143018e42044c0848f3b0b4e26142778a271c9a0d347b1801d0036036c06880d70c823da400383011e961a2c3498c651eb13d2e7a586ff09de17440ca8191064e3d9a7b5c44d0d1200d2180c01b002e061c01d83010ba13da6277856315ce174457781111ed21a0c1198f589ed33d2c34b86a3181e3d9e4c986c91e4223cc7b2ccc710393d8e08987210b4e0e244c28a271c9a29fc28a83b30b9e1a147b184431ced3d8e7a5844d1ec312f47724f599eb2264c7afc6150f2a26843d34f5d8ba23d6e3078f598d8a264e3fc855513253936474835b0566004c00a84b90e3e2a1c0008a7f1c99289e4c281130e423cec2d3838506ee0e340848a3f0a22289c34286830d123d6422380211e86144431c8f230b9e17443718007024612bc57781b30e0e00d40b2890d04c22a4a7acc2b30b9e3d1e31c8020944f044c3908f3b0b4e04244c28377070a28fc7a38511144e3d5e68d8f51894200845bcc6391559289e08987211e76169c1c48377070a28fc4c2851102123d1c1a6844d1ea2005c08480210c72074c0bb8f43038e052409981a50e66)) (q (ReplayFast.packedGroup 6 0x21435f82970d6e2a5c2b988250226144436786d30d2e3c8c0f8800703fa04b640582068227030c044857f010a1afc14b86b71822253454b8573096a12cc04580ad077a005c0ca8d0d0d9a1a5c444812d101a044c3d3831112ee1ee244dc00d04ca0592096c5a31cb1030e044857f010a304435f8a9702121a3420c8421025a030c60d899309de143c44d829707120e342d1880708222a9c02c873304c638dc5da887d0ec92a9e208896913e700844f9800693271ba46ae84b681871a3404485830ae6042406189930b9e12ac374499384420082096c0890afe021420c84210d1a1afc4a68a97021214442d980070dd204b444dc9df06a904b630786950b0615cc2d1834f19fe04540938ab1025a165a066c8a90fa1021604485830ae60424042801b0a2205842d9889b08221a3434a841908421b943748007154e264c1c483850b460d3c2a48cff019a03b408a813b045a08d4417804493270d5475b80130786264c23284290e852a9e00d80890b0615cc4038707154e168c1a78cff022a305409d4cff8b9605ec25b8093002d30564eb8f3116961e843e88761053a237a5a5c42b0e852a9e40380890ae6042475b85d5096e05c478c808b06ea201c3998cff11d1226e08480850a2202240b085b30036160c2b9857f177a12d41de80930196027478d8017000e172c553868f0d9a045450a8151029e0ca444d437590021fbc1ba87ca95d70d8c2cd4aa7810a144425a8093177a0ef400b8109011205842d98f1b0b96032c00e85830ae615fc34b86e503e2222455383510b5a102457586f50a92121c121820895d71c1c0ef81a5052e203471e81139452044a553ceb7151f168c52dcaaf041123a63d0842b0f3d16ce288801b003a273c259868d11d10586288801d02122fc43468bbd096a0ef44e7862d1e35021604485730212021420c835306a2058428388a10b6620947a78a378042025c38ccf43002d16ce28384b30b66022c79588830d421bd46ea871912eb0a7414f879a8e3319ec35487190bba1e940fb8aa88e331e9c0fb83111d3d19ee3c4879514ba1e4a2d9c5070de2220c28dc62d0dcd0586044808506a20d4c20c85830ae615fc084851b104a16cc33d868f12ce16b438c8161004218e47a18f6303b2174400b844d14e6025c4ba4161821202242bf85730b0602141a8851b0b6619ec34786a10832259c2d68719104a01640b088a10db23d220b0cdfd0146113405680a902c2124a38cc419104a1c1c7a780210c723d0c7b185d10dce2bbc2268719095e25d624989751c6a00d233dc5b3010a106428d882501120d442b9857f02121a5c52d867b0da620347918aeb1c7a2034485811293b71e741ba87a082271e243c783f1022519ee20c8825169516ce04284190a36209473680890b0615cc2bf862d1e4617442d9867b11421b3c33a8d9b03c607740c3467b8c5a3c8c5478b7d153d16ce28d80890ae618b42e88171010a10642d0857f02121a5c37181f10de63b5458a873b0e7a0a742d982708a3702240428351083215fc0848d9f1bfa113428d867b0d423754499c90b1b9d23960568a36910f053c190467b9bfa022c2b9857f0d2e26f401880ad0152124c33d88871b5a16b40b0c26100fe0584190467f8da60c9a33dc1f1110e38fc6ea8dcf0e8e19ec3d2879d13b61e9a33dc311053a285c554451b811202141a885a1001e15fc20c8d9f1bfa11342c185730212146c28784931cda19ec35086cf0db236b433a88e516ce19fa472ca9f03ae008233fc0a904c601fa33dc5a1001e37f434b89bd015a02a44448dad00fe098c37983270cb21b8a28dc3510b4215fc20c8d9f1bfa1134232808b0b0615cc2598f2b139e220c34786a1003e1bcc09d88e5153e028c000818f1aae0a5c28d87a90f762a9c3cb451b8d521aac28d867b0cfe1cec4c7879d12661dba4c7c2730b670aec39f451b931e305428d8dbf0b66247c3ce4dbf923e1e2260ac7a10b661e3a4c7c1130b662ce43ce45b383ee2aa42d9868082272ce43c440858112160c2b981090226141c042868d08421ba411082f7096e25b61f2802085ef028c00980a906aa0e241c28548810b044c28380890ae615fc25984b51d6e37f41c4838d070a168c77885490dea02a407c8cc5137a021434b86a104c5044e044810902261a3417b80c3004218e4791883c85ef201c210841105ee13bc287898f000e00844b685a3182a38c422f804313e53056208845f008627cc754842b19a527ce34a868d026a08ca4c7c59f09de25b640384290fa234043df42f788421a5434684110b0615cc3748bf10c1e357425b80a30022088431f818b1ce2045409382f7115a1ff217bc8071c46233450c8df105ed233641687ea84431a5454e883c822702242b98109022620944668389071a168c1a782210d1e1a844b3898f0d9e1b642578f230ba2001c0108f430366005c4f98733131a00d454980f118a608d4403896c931b02dc60a496d89de010c4b6878b131a1dd24c7c573104a23341a784b5131e1b3467bcf2318ab2a3c00b8b7d9e860082547c097000d0886044857302262094466834f0b460e341c482210afe1a5c547870711122df43698f230b9e001c2578027004200b47a18017100e2abc62a80bd01e2011262ac0b3185f02040224b7d904a04245a5cf470dd12a3e412810914b73d1c37149f3900e) (q (ReplayFast.packedGroup 6 0x27cc60342f7896e0bdc62ec42109652d4640e879a93e7168c1a88ebc8227200c3ff87831c5e1e62037c085021a018c04485830ae615fc084811318ba27cc20c835316a2096c6758e89089a35f437f849300d601340378da31ae6001a6bec4871cf6367a675c089021215fc2c1808500c604340898c5d13e60d4c5a884191d2607a45d28c0f1b3e049c0a78d43000e37f40c78097089a005c23281a5052e1b146758de9128e2ce44664ceb88ca121c6ea86a9008a09443b385dd0ec92d4674981e90832263c36284ef19d62d4425949f39d6e0d541e180131d2607a41b484e90d8a13bc25b83ed198a36dc21089f298bb044c2d6489b95d21e9a18fcae90f4907f601580068227021408680630112160c1c4838506a2168c1a784e902263afc7228bb3098a35f40f486c509de07f418ecae90f4107f61c28377071204240fe8ef1096e15241f682f701520c7418d831f004200ac00b8229037606920fec3850712273c00f83e31de2152407a80f7063a0c6c18f8017034a063c000810b00a608a2089c7010226151c2778e431135043603180850112160c2b9801d139e07f42cf85a118ba04324d0c7ff0ab238e2086c01d139e006c1aa80150786062c086813b1b4a001c04e84b709de14244068dcb189a2684362861f0f25369608a86950e3d04366d2810d1be137e6346871e9be320345748ecd1ba71ea43d084c50f3d372e59b8dca821b1bf40864da59112006c00a818b003a190c6ff8509096e022c04e8007022a3a640938e9b1a33251c39a41fd80c600744e78085011204240fe8c5d88321c7a603ce93176b07a433d882115072ed43d249eb81b6346244dc7ab100a1ef47528c7683fb00744e7801b0b0615cc6038c5d0b460d5400a83c303162a0c0fe871f1d8207a42088df90cf60b0c44d41fd8a1203bc0fe84b701160274003871f08ca104434a811502a2053c19082971d2619ec21489eb0f3d346606984b698bb301c52d4a838e0204347348a831bd23c0c309898e982b10444038dcb03d224b47544c07803a273c00d85830ae6301c2d18e1f000e108438f4c07980e16b41c4838503fa3afc7228ae90f4a1e8462e87a6980f00744e7801b0b0615cc6038e1f000e027425b84ef0a12201c73480c31e0623cc4b087a6980f1c0468c811280c702240318be38b422b2e574873c931f3c4c4d6889b925a1e82086c509096e032c2a64063810a018c4c780890b0615cc2bf810917c616b4189841906a62fdc44d8c15021a1bfc0dc86a30d2e2b2c28a88a0959702a44de41b9980e057c193410d88322fdc44d8c15021a228435186971ba61064351869709de2fdc1018f230042183c0dc8acb002e03d4190823503e21b141038da51009043620c8bf71bfa113435184870d2e00340188203021a3c8c01081b91b9e059260ac41917ee006c5f68f4d0c821bfc35188a10ba21a5c0688111030e077c1934aa7807a113244dcc15113637c4541489b88322a9c2048ceb0d461a5c44d8dd3804e0084226852f1ba5226e20c8203004204440868f230372069444d8017007a3592675c70119d6121c2a34c15803a3d3478a88a097ef0ecc5fb4acb82ee07560ea81a491cb07dc1228aca80c7263c04280890b0615cc0848be30b5a0c4c031825b08320d4c60a86ff180e0c8c0ec81df002e23940748b939726008260ac5ad154e2fb460a800703f6350c29bc1810229018e0318be3131e021404485830ae615fc08485ad062610641a98537087a38ac71a851517eb0ecc5fa4e35803a006c44480d101b6035c3208035017a3c32715c3130832228425983b31e9a124c12f80211beb04cc114802b000e07ec54e8f229be31d446f48e5f0c2a3c4c15e8dd989ea1e8229bc419089a39dc1d98dd9114213bc29b87a90f7623cc40245378a6e3784362824d1689378612687bc8a6f203429b8de11cbe2d1415e8eb49bc321d43d54dd99e9a37f2031c0850e022f8c4c780890b0615cc2bf81090b5a0c4c20c8353154e2fb42048063087a121c675852f0042374e7a584af017a005c0bb81d3034933ae38088a10a9a02a47924063889a154467580750072018c1148d43000d36360cd82b4931f263c04280890ae615fc6c6831306a6374c2778dd91ebe1d426eccb430d8a3a326e9c419096612d41d98f4d17b637826e7c23516871ccc10445378d8a2d0c3e643139d6e0d5418985cf0baa3d2c00980010a6e00743204d8d931e02242d18a5b8e66296a5edc0ad1379263e15880850112160c2b981091b1a2f6c2d6825b1b560d5420c8dcf1112263c1d985cf14fe12ca4c7cc15131d373e00e801b1e9a190445085d101b60654577822897b70a5c1a885a31d7e2ba47228bdb0f41363615880850112160c2b98be30b5a36ac1aa8419154e2fb460a8889131d305612d802102662e940ec804d1b192fb655385091e9a12d25f1c0890e3b0d442d1871d1d7d2a9e1d98505096525a62778968931f16cc0c080068b67174431e8e2a85f71a543468e8517da27ca0fec50917c5044e4038df51cbe030c15e87a90f420bec3cf40c38f5e1eec21587b2810b02242b9857f0212021454b86bf129a030c08985b303fa0c44399808b052e2a9c33d8aa9131e2ed63ce8a5d0f4d2ce63e38ad316712a9e2d18e5a862312d425c850f139d07f6350869703f607f47248c1b0971044e06180890afe) (ReplayFast.packedGroup 6 0xf0e210800700c6160c1e18389083236e475b848d08f20da471a8355002a004c34a86910212312c43085a11cd2124437e8a48892310642468e5b1cde38d424886950d1a1a4415b86191c22058c30786550a9a038403582330e4e2ac42ce87b7053e380a2cec8f10f5a16743c4486188323adc0318c4b06d20d5400a80130d2a1a3420881090b5a24dc28281631bce183c6be86e488f30da471a84210d0e137c6088968811302243eb43c38b06108443084791672001c03184191d6e38d41aa83c3002a004c1b486950d2204246e08e4d056e1bf452485051c89393671a86950d220a3c30c84ad1c22151c32a81629b83106475b8063189638d41aa83c3002a004c1b48695082204242d689370a0a058c2a38de70c1e35f637a82b7051a05c46ea8d7d0ab216546e085b6967310840038419100e11e44308eb70822018c625842b1672372c4c08df58c3e34ee49689ba96731064430835507863adc2c186950d1a1a44031810902c237d45f886f30a1e3912215c80713020dd475084250856022452e87c288f31064430835507860da475b858308421a1c031847909be304471a89698b5a23b42748163000e24de34a86911cb111e621080070832201c03186870d7e0a9435b842110c20d54009804107863adc2c186950d1a10440848c4b167225342d08655001e34ec27784ad171e0a54085847912d2020223cc2690456201c7638937019a11e415f8dbe9a770da434a8691096e0fb404f8e11024e10644038d2f9d8e30564a38ec29673106475b80631896201c34386bf0d2a1a3434881091bd638ac14a8115095a049c374860f019a22b459c486188321a1c031834f1a76160c2b9806302120ddc1c285a3069e167c4308421000e201c34a8d2f1b9639ec6258c151c9a12dc6f3809f1c7939ee4038dcb0d2a0e842588e89051e0a54555829702e207a441f8dbd8ab216f2697c6950d1a34bc25584ad18960a3c71582949a5f1a5434686e513961c1c74484b70132005c1508d2e90c31084003859f069e168c1c286950b0615cc03181091d1636f4282850910c136f61c2869500c604242a485471b7a0c6c07a8e7a9d171a5434685070a921b9437480e10dea183c7448c4b096e026400b8179051a045414b812718e32ac445687fb0f6e31c43be4e898d2a35742588e85830a0a526e2c7910f6a0afc6e24e7b9a5e005a737cec9100939a6282852d1c89398633e89429cb7141c5f8868d09653966010812f1c21395626287d49327027c28889929c9b13bc6754e458042384454e81b50ce938fe49687ea9c7b008409a8e109c7315ac71bc8070fee377c7694e35813e142425b4e2b850a05fc4c98e171cd5387e40288030f061ef43ff8ea517bd384673080209c071edc70187929beb05842cf83550786160c2b9857f00c620ec0848df50d2e12cc36c850f0d9e001c33a8d9b004206d408a4df58d1a20f45f8850f10c312b443080209bc318b46d94da58b9e3d2c3204d7d8faa11f42144c9193d6014a626ceaf0fb52fb620c8e771b3e273c5f1c01d1bf92d563db8793047e1df2474c4a10dd2357431c85cb03da0692086cacd11d21ea2044c801098a1fb2031c08900c6043426888f50b46132c2688ed6821b02245f1810c95ff20bc48d49e997661e7a4edcbb30f5d26ee3e188f10fd525d607582668b631bcc5af86e707ba39b2086c063011204342d88351097a20341ba895b9e8a1aac14e89da8e3b25d4355471385ee37522d8c807097a3b2c4918c58821b018c263810c85ef1aac35389d50bba1e9c45387b8821b12f45d98742810b2ba444d806f863e28f43d04063810a043404480630afe1adc35f871d021201bc17b8353112a1c142d0871286271e94708879c85ef1c742bf8eb706aa004c17b88ef05930c4c4068f03059238944ad84130f5d0b26164847912b61e7427a891e88f316c43d643138f9a1fc43ed8479166e32445d942f79d2607a42d68bb50d8a13bc25984b70d1a1a5472a406f810a043404480630afe1adc35f871d052e1bdc37d806f03d21b1c6be8734821b022404280630afe1c742c1857302122b2c2d0831306a61afc44a829700de1cf420c86b70d7e22543828bed021a0bda472c17113750bde351869717b612d427789e8821b106444a8bf7052e2d2427784b5004237d411a89aa80df1eac6f089aa80c70214044806300de167c2d0810d0e4e313417b894b10f60b0c1b187888e4f1ffc3c187cd1cde1e6217bc7a50efa23943c942c98f42256c3d9410d810a022403785a10b3e0434031810905ee0b24389c80d15d21e943ce87a10f560d8c27a861f08b916c627a8b548593167c2d08aff041e369437e82c908ca36dc12e80f70aa219b419442c985f21d2c2d8861f0ab2252c4a386c5035e0f5406487130e4e0b2441388930ee536962cf8da5083215fc2438e8a9be314142a34065845601941194aff8f56201457f87829b4b36946dbc4771da13696761894b10f60d8c6d1c79d057a1eb26bec94b06c61d0217bc085011201bc2cf810d00c63adc1aa801305ee20346e58d7309de317625b8c5d014535ce4068ceb8d8a187c4c0c7fd0fd610ac3ea483f907e1ff217bc08900de167c1aa83c3010a043403182f70dfa2924277850513023a6217bce991d6e0bdc27789f38d8a3bec364406f80c60214044806f13e5301e50b879493e7)))) (q (q (ReplayFast.packedGroup 6 0x14d420f871f097214cc04c810906b20a0c14280411dfd089e09981c6808319ac32a84ef083e00140018345069616840f58d73004201040e381270272087c1138d61105e3b1c4a3847c86b3313449b83589a5f254c23ec7c70faa11f44b84a8d82ea344c0d24359989a36bc27780050b56048454683410686005c6ab8175004214141ac4c4d8b060d141a583491ae6005c01081751aad30561ee83eb0ce914ce087832f083e12e438f83330a6a14cc5fbc4ef17710516362861f0f6e05143c945338132107c0848583068a0d2c2d08349002e35cc010817503ae069414181eb0a2a1a8c3a8800f09de1b143078675038e39fc2998127043e089c043882f182914d620f871f17ee14d22d9ceb1189907ae2bf85730d2d043e08781eb00c604242d98dc11b7236ec6974dc1989612bc42d4dbb9cc626fe34984af137d36e60878063021236e4502c1ff140936e62d98063021236e241fcd27095e216c623829502fa060c00b80b7000e20fc7394d7d9afa36926dcce631afb12bc623828e9a5f349c1de84af10b6349c2578c47052a34bc0be80db000e005c05b80349a5f349c2578295030639f2693c4b9050a175242dc1ff1d0920fe06d80349053144410080a117a239ca2d9c10f03d6018c084884f096612d45e783b302fa20fc0be809f109e216c0cf88290b6520fe713828c82c304bc0e3410f821e13bc0b0883f177338246dd49378b4a165e5428daf0ad6384a1acc80719d5043e1ac816100c624dc0ff883f1b5e07ac0848ec5096612d468e8389070a0acc6ae809f013205e41468297054e067c0cd82a1151a19d4381854901f22ee47048597024e08c4342868b021d165e6d78a8d1c161b0c2cb410f8d2e11340878064977337146fd895d09590d6641f816100c624dc0f581091e3e0d62239c1310456056408a4161926e20fc0f5806302120c4404f847302c2169459f8e07004218d40bf812f03b6071a0b0c47300c607ac188809f126e20fc08485ab07120e341c281610a1e2ee4010894d19071a0c6064bb99c960c4404c809f03fe210431a817f051a0a5c4c980fd056e00540eb835b038e19d4093810f026a1b3c34b8dad1bf612b4223808112ba2ac4513c791127a1d8a4c9c6350de63a0a0b0c06303fe07ac0848f2b1a3a1a2c341817919ae0582239c06303d60c4404c809f126e07fc000883f021216a42d38389071a0d642878507004205fc146829713260a9c5dc801701fa0d34020880708e6237e3508f3688e736b40408e23144e237c239499383fe0c4404f83590a1e00840bf828d052e3cba1acc1ff06b2347241fc1eb00c615fc2b98583126e07fc41f85a10b3e05844c984df0d7e0a9c1548a9f1d6e12e41428115024e203469749938afe15cc2c18937107e16840b0859f00c607ac0ff86970212264c56f84b90e3e349c0bc828d03360a843518e3d07ba0fac2828c829a4f026454f81ff1ae6384469386189ae713bc282880d1ae6372a693c4ef03fe0a1408a81270d4638f44d085051ae5264e0ff8d1d0462049c4d089470e95058603181eb03fe1a5c0b089930a1e141c3678e6d1c89264e0ff84b31a3a273c0bc801f142920fe031857f03d615cc49b81ff0d2e160c0848993107e37ac35f82a71a3a14142848e3d0d4520fe2bf857303fe1a5c2c1883f0b4630bc68e84ef15be12e438f8099002e0d4c6938e110a0a35cc7494d279a861a8a68ec4b3096a0ef468e4c2f83fe05e4118828d024e350c1508ba38ea207a436388ad17131e4c15f87b6907f15cc0ff85830b5a0d441a7883f09de2b7c25c8099002e05e414682a11c86387a41fc5ad03fe12d404c801702f208c41468127052e0a843808e1f1de207a4456883e9327018c2bf81eb0ae624dc0ff86970b06042418886a1013e264c259850f0a0e1b3c708802116c6186409782970b5a0d444038e31143203324c9c311013215fc2b981ff0d2e1a842c183bd139e005c00f8179142a0a342d18297145219ea49bc06303d63acc56f8e62895b28a43c943c38d362e221acc179051a0a5c1538f2e846305e408a41eb88421064343806302120f0c1ad8359149a0acc1188013002a0e241c6804103d61adc35f8297054a24dc69385a509be19540928807000e2ac4256809f13d612dc5c78c2e895b10644038daf0d2a1a34208899307da12b414a810b1746010c1198b38932736bc34a86911c7a2ce249bc06308320f0c159842111da0f0c2d480630d0e07ac20c8231056629342108109000e264c6f584e91c6a058c49b802111ee055c689c149038d264e346869508420f0c031868703d6001c6d785a90d7e0a5c20c82b30d2204247158295095a1ba43078993022a056464d8b398ad63cfa4c9c12710c336bc2cb41eb88320f0c159842100c623b40848063078607ac20c835b002a0d642d281250712004c11882b3149a395c4b48e3510c125a66d78e3890c31a543488e4d056e1bf46f88e4483d710641e18359071a0e2411882b3149a108403181090b5207ac00388ed09d2374471a8163004224dc0bf812f02ae071a0f5c41905661084476868d08320d6c00a80131326395c6d784190d1a10444308937003e143c3728e5d03d6159c71b41eb8a921bd407c82b703d618640b2825f1b861a040f98aa290c3106434a88f71c720a3428382b70dea151a248c7f715021ff223ccd130f29) (ReplayFast.packedGroup 6 0x18c406867f06ea2604050800703fe05e44ca4969898e134468d817d1aea12a462289391add19fe02084d106960d4426381090666203403185830ae6346c08683c9097a2fc43478c45014212a46ba800702f204541468127052e3b0c35587cb06c615642cc43338082134425e8109066619fc2d3834300c625a47704887910e35d22cbc17504390cce02084d10cfe131c68d84bd0b2e2a2c1a18333150a39bc3538e130bbe2ce648b87b686670ccc19788131aea183c38e898f10092a2e02084d10cfe131c084806312d236bc5428e090ad637924c0c4bb0e3e2dfc1008e4892d3346c0be89810b9b1a4c2b18e5116fd165e02084d10cfe131c68d8419021a04244b4832f06660d0c25d85ab0b2e078c4158a7d032a17324b4c0411a360f2408480631a7e3124147828d0142338a33fc04109a2106425e81090ae60d441a5806312d22604737867f0d1e2656492828c9303346c2ea88878952221a4b4c34b1a3610641e481790cfe394462249399a7e0a4249bc79d0ee61e2411f87ac8dff1e8445387b2821b01044b4810d0dfe12f4706810d008225a437f8939097a0d142d94859837624da2d9cbb31d45149e1538858821b16cc020810d099625a437f8527127116ce020810d099620e428785110dd639b4010863519bd149e2778bb9100e13bc1a28ec712a63b0a086c9690dfe010425e810d0a4e0d664038c5906b224544c04527808225a408686ff09de12f4293850f0a2239b401089930b5f316448b89da8a4f201c6758dca821b25a437f8041097a0434706810d0dfe25a449c83450a0e13bc72185b2821b01041e484cd002e149c29485af0dfe075c33a860f021a26524dbc6a3136d265628384ef0d8a2a12086c9390dfe141c4b48345021a01041e484cd002e24e42d781d70a52149c33a85a1068a183c37f8507094613bc0848b7f03f21b1439349698dfe24e402084bd0696134477086ff008213444b48939098e12f44ca850f108239b44c98a8a8907084c3f787bb09061da2545c71d0e9d26561a58efe92d30104268893906961bfc25e8ee1021201042518d1b09a224e41a58343097a25a4420863503ae05d40e382910e5f049c14b86ab0e5d25a649c804109a20d0c1a585970dff24e419980410942204c5fa8f4b0c1e008428886ff09de12f43628d088dff24e402084a106663d2c5fa80210a2203442d788130c1e20ac27784bd0212346c268817d032a06444ca86ff12d1265649c804109420ccc7a58bf500421444268882b1a3606440ca817d01a2204c30784ef097a042453e8969864e1c7436288049273010408480630792128c622849f127219fc1ad49398946346c443c71f188e2dfa38fc1ff02f20a5233fcc4903d516be282850900410d263c784c50f150d1e72a87ea85070a340d9832284f7160c1a481d59a7e075400b410f83ba0c9a020c10f065e107c02084b28373096c443890c82871df40a18764818735042a44041821e0ccc197841f0006042402080c309721c7c29a8c1b0d7a1afc41186890afe06e413d850f0a0e201c6d785a911be1ccc545427b9e3e06e627786eb177104362778d2f1d31033630f847c818701040878333065e107c08485350372141c066827b132a0d141a5880d06b2030c4c0810d1a920dd213dc41f065e1c7c2878021000a000c25c8a87002206340548c1b04f60a0c79483430b5d0a0e1a285ac84f7087c0ec867e84371e2c49c875c819b06e4283850f1cda043c20f832f0e3e008400283330a6a010400184b9150e00440c681091326033410d834312d1086e31a808b0b56076c6d781c7024e04cc13d421984361e8a066c345069620340668b4b1e6106e6087832f083e12e402083330a6a1c7c277810904320a0c0dc8dc31cba2a1435486c913aa2a0476c41b980062a1c0548c1b09de06e41a38e4683732ce437f81b8967313bc282802103b20c8412d8c34850704240878041083e0cbc38f83330a6a12e40018c1b150e02a410c828309de3804542428389de399c2d581e50642096c7714219800a000c197841f09722a1c008818d01521c7c60d83450696086414143479136258418f428389d216b46b98021043e13bc4f98e92843f07641908151038d08661a58345000a000c197841f09722a1c008818d01521c7c60d8d730042086427789f31d3108662d081dd064e0c8432a81c70272087c10c81ea8083043c197841f0972026402082830e3e04241a3850f00422ce42d385a90682005c15381d30d7a1b4c5464b39990631021a3c10f065e107c25c809900820a0c199853517ed0a0e2bf83491a6e1afa020c10f065e0ccc29a841f0972026438f80410a1e141c0108e6d05060d1c4cac9951e510d1e087841f065e12e404c83330a6a0104283871f0a1e00847368109068d289e6ed8a26868f0a0c6d783471c7110ae3ec84131e0d0d1e1418daf0c6a0d0c1a385ab002e074c0ba8a8d038e0a5c0998b388507160c1a2834b0692005c0ba8283085524de0da81a4885720344c0842b0b5a0dd471981d3142e0a5c0d2428382ea160c31a81d70cea0694367828303d514ce37f85cc86b31f5c0448bb283ab05d40ea40418082043c19783330a6a13bc793810f065e0ccc29a804109d2107c25c80990e3e04241a2834b069216b46b980170042074c5468175038e0a0c09986a303d50106087832f0666)) (q (ReplayFast.packedGroup 6 0xebc010435d81420a3a196c0151991033673780cd0fb60d743f840cd865a34ec36180cc86bb2f543de435b96be005a0a1c77d0f2604ac0a1430990f61f1c3be87930f6e0d8c12a8e611095030e19682b9018607e41ad872681870c2439389a1024e030a184c30906b6030c093894708fa1b0c1ba40c3845608cc134807100d2030a1adc309028a1b0c1ba859d0f8e1e4c3db8591104d0cce15c832d8ea20c2643d874a8593067c15b42b38d161a0c34786a30b1a0b3464f427b833e0a42086c41f00c7008404f84ba80830ccc0318041021a132c25e8807111e3b4a10ec6e50d061ae2086c33300c601041e4835b083e000c1ae8389149a0acc08684bd197e12ec26682c9043a028c065854f0dea09ea164c04107920ccc031835b083e043465f84cd056612ec001835d071a0e245268c5b097a087466280a3003a032c2a782c914fa3692164cdaf059216a46bd870108b620ba164c6fd04f5087602083c90666018c1ad841f021a32fc26680170566316c25e8d751b5e1cdc02083c90666018c62d82b306b6107c0868cbf099a005c6ba835d0712293425e821d1b5220bc62c8ed312ba16c210ec333008212f42d7410990b204da031c21d00c60cbc20f80030afe0ccc0868041097a042418484d70976022c051801d00360b2454b832d06ee1ba40f5863f03e220ac0b889e913b60a6413b4377859201041848839043a018c20f85730afe1a3c1bb88131056065442343778592087403183450212010425e810d06660c242d9832d868a1cbc37585cd0dcd0b2610e80630006010418484d7065e107c08684bb0146006c00e84cb10720d1400285830ae615fc19983c9065a0ddc6d282c886ef0ccc0208309099608742d08ed6865b23bc44a85ad1b4a077c60c4309843a018c197841f00060ccc0868041079212f408484bb015e028c00b84ed003a006c0658309065a0ddc4158195032209ec37a832686ef18fc37386f505ee3162196c21d00c60cbc0868309083e12ec0018041015e028c0658333079213b41a284bd02121cbc37886e70c1e195c2a7846512361f5447887be86130874031832f083e043425d8003008202bc051801b003a0f2400b8333068a00142c18573097a0c242d68da5031e31644f488a713b6077c3174309843a018c197841f021a12ec0018041015e028c06583330792005c00285830ae615fc25e810906122884409882b0cb20654193827a861312ec05780a30196006c1e484ed002e12f40c7827b0dfa078c19481a5136e097441789251e6109ee2358c58843b09ec10e85830ae615fc0208109061220e454b82a7065a168c1bb82571aea1a3c47443778212010418488390b2e04344c084a906ed165e34a84a716fd0dde13d832d068a0c2408684bb0142389c1c283770afe010441c82a70ae604341e48109108e0a341f6817513290cb6184857f008220e413d8a97099608742b98333021a0f240848eb706aa103c20f832d0976027c2cb81f103f22a122cbc2a7108e165c1464a859016082229ec7d107e21efa184c27b043a15cc199810d00820f240848a8507120e141a285a3061214f42768099017630ac622828f0dd21a5466d453d899a221c00b4309897a14f41ac8d3f099a005c5d386f510220c24146826703220c8a542c27b043a0ccc0868041079212f40848eb706aa16b420f84bb015e005c27685af0dea34fc3a181df064e03dc57f427b843a160c2b9857f0666043402083c9021209ec41c84d709960a9c57b870503aa2a2c1bb8385068a221c2748a85132b0d144cd899495173adc1aa840f1aea107c19684e909760fb4513c09f004109ee08680410792042413d8017013202ec147869503fe080472484ba84f708742b9810d0082042413d8377070a0d1444384e9144e2a161f684a509522602513c109008215cc10e827b068a221c00883330b0604341e484bd1336316433f81d5132b008404f871f000d09ee199804107920044276821d0ae6043425e81091d6e0d542d68d75083e13a44c0809f04f614f633f8c5884f70cb400883c91a7e09ec0ef802107da14ec29e832692d3201440087bb17921e5a33fc6ab0d4e2ce414f8bca843b160c2bf8333021a01041e4859f1d6e0d5420f832d097602bc04f8017043a0a9c57b86690caa165c6ab466d8eea04ac3c5421d866615cc2cf8eb700820f240868355083e12ec05780171aea160c25e8c59043a173630785b111e22ecc3df45b197661f521bac8ad1bb9087619980410792043420f84bb015e13b400b809f065a12f410e8375004205d4317437587fa058a10ec66d03ae08721abc4e906d20872199c04109a204341e484bd02120ccc1ba83570b4e0d0c0318ee11a3617344b44357866601041ba84d1098e346c2698419021a12f4084835700060cbc1a184bb0cfe028c065872f1b5e34942d581e10de616c4193860f052e36bc3558ef48e5f18b4409467f82120434199804107920dd45a78357065e19fc68d83430b56078420c84bb09a212f404f80210c6a05d4546872f038d19fe31986e70cd20fb21abc333021204345f886a10d1e1a2c020843507920dd42638d1b0886134c0318357185a31141c68385014212a404f8dad1aea19fc07e80811562001c0bc828d052e067c2568115024e289a33fc9931dbe00821bac041098e134468d8419021a12f408483510696) (q (ReplayFast.packedGroup 6 0x26e424f43098d32163439884e9023e067c35f8af707da132c38280070e62047c0cf83ed083e0c6c18485b185a212ae1678020849f1d4412785750abe1574349868b03aa1a6426f88ef0b4201042d884ef09561e0c5b186bf0cd20aa41538017079e12bc41f8885052a2f0c6cb483f9562254c5c483068f0720e425182a716fe28c451580208957007400f80071ce6028425545b18abe157434980070142213c255c83909562dfa127c7510b4201040ea86990b1a1cc426f824f0236040c41c8b630d7e19a432a866b0552005c1e783a5093e12ae15c8e8e893f07fc14a81c7144d093e2d081d500821a642c688ef15621cc408f819f0d7e0fb4127800709de2e7424f84a3152a008413d82df0572254c18343ed8402318a127c04103aa1a642c684df11de167c2d0811f033e1afc57b86690caa001c20f811f033e1cc4127830905720fb4254829303f22ac44fd43ed86d60cfa184c11f033e0664398828d04f607e404f8782849f0ebc1f6835f049e07e414682b90d92252c525424f92962e2418441d58082093c0ea855b107e23c40038421095616c2478c41f121920fe2ad81ff1896061447883ad0766174408d80170c820264729885a89572fd42558e531d9d12ae5fa8da5076a12bc25584a1075a216c41f8d7c8b6308040508819109e12ec4408e53075a0ecc00b85b1004124361da833f0b9e0fa46d248f19896061408a83b30ba2070c32041d58ea2093c0ea858f0d261a440f48c39137220620eac24f03d2163c4dc81d487eb23a42da41d583aa168c12783f503f219fe485867a8a6712d425980990752005a1fac1d50b46093c02088f107ea04642c08533052a0a340508099052e005c003841f12363752299c83d0d2e206429984b509760efc6224533907a14ca1fac8f103aa168c12781e909d201042c686830d0e0fd404c809f002e25e433f8115024e04bc01083a509660f141f6835f0b3519fe04c8017013e13a40bf810b00420e9425984bd0c5e0f141f6835f0cfe252c3fe467f8cfe243449949798132005c40c8533051a0a5c4bc87fd1002001c1d4833f06be261a4bcc00712370ea44c045338132005c0c48285000e06cc1d484b3067e12f4317835f0a6619fc3fe8987100123c60ea85a3049e010408e8c2f16fe1634050809f0d061a1c4788297054225e40038dd503d2246c0998021075e26064c884b292f307a46ea891b18ca08ac12f805292371b1c23c8a17171123c614681711baa1a1c0f4874d0e96177448a85b911d312f442cc3a109650756127831703aa1a443498c390b1e2066050884f16fe0a3c25d8d1b0c5e02ec1df84ec83ab093c0ea858f89de390a0eac24f062e01040ea809f07ea1634398827b03fe0a521fac68916fe163a18bc1e9137107560ea8041049e16b440c811f03fe00043988581051a0a5405682c9002e233414b811f02061cc42d684e907ea00840e38319062e206c42c48cd8832346c611485983d221646f786c490b31aac50c8089142e1faa40dc62f0b210fd602083f490331cc40f484e90332067c08d842a8f0704e439bc1c7004110ae4dc828d0d2a08040fc8139038e008418dc819000d075612780410b1a1a7434485ad03d201044dc81d50b1e026400b842b07ea384471e81270c3238c45578ba3052e1aac50c84bd1d520ffc18d84650916011218dc547063615221fac1e907ea0e941e78de70c5e0d7c4a58e3e885707a44dc858f0d0e10aa2c7c68916e20a3a215c0a10132001c00b83a9096612f4317835883ab07a44dc86890b5a13a40208015002210ac0ba81d5051a1c0436282970336071c0938e1b0b5a31c433f8a1901c212f42c785918a9a0e3c2a5442b8d1207a44dc8b7f01421a1c2158179022a00841468127052e0a8438086c51c3631c433f8a1901c212f425983d90a9a163e4668de888570084129c81b000d093e02085a10b3e093c2ad85b30cb210ac01087cd013e094c27780dd0a12216c40687f106c61174680860f166e174434e817d1955094e2ad85b30cb2008404f825310b609ec2c686870d122eec25a828f16fe02ec6d9425385720b84129427b8e6209ec08f442b8b22093c2cf85a1008213bc2ad858f02fa1cc42c686870d121a7439b85091462203421582970cb216cc35586c5097a183c6938db3075a0a8c2038dfe8e6f16cc32c80208b1f163c2e845b181b202e401a4591849e156c32c85b30b4201042ad85910b1a1a1c010809f096a12ec1d6874f097a027c34486ab052e348414982b905a205f436489170c5e13d43d945918e6217442ea860f0d8e0ae40108591013e1a5414a4591875a1cc4010809f0b6212d42c88c2b09d919663188ba08c5f132475545cd99ae047a2d9c3b317f116c604f827b19e10ace58c8294849f093c3a8410f859e043a127c24f09de0aca2cec41908ca20342bfc4c708910ace362861f0e95093e2cf85a100821c942bf859d100a1c9c4d081270f061a7420c824f05661124228849300f6019c11482cd11621ef2159c1f90d3a106425e89170d561ef414b82cd05660a3c34b80a1187116762bf859f1bea1d2a2cbcb7f1a3516464508291033e346a2bfc7250d3a106402084c71132112422884871631153e4038e6f08d61f6c39387f113421f3459b84c5059a049c1b1846112f2010c6c7876a88d737d43f584f508f9116e1d7800686ef) (ReplayFast.packedGroup 6 0x10ac35388011bde1854365424b813211ac0fc85d9095617642a7824a88d734fc235454f8e0216043e588010c2a11d41b1845d09de153a2c0c0990bb227e423c454f813212dc33f85bf0b8a0ecc0598835081215342c044ab813202ec235854e88f30a4c2e2872687ef07540898b8d0bde17b4061857107ee02642ec84ab0eaa11e43a847559a7e1c9c2e283b505260fb4713447981321c0423c84ef179e12dc33f86950b7e171405988351036160615c8e5e895712f4353874e87ef02642ec85811a7e0fdc33f87270b8a0ecc49c8b9d09551c9e41d84b90d2a107c43282928cff2f3c25b86950b1f171414943f7897a18bc1fb87508b03176412585d90a9e1c0404c85810b7e17141d9840908f213bc6338099179e1a5441a8293057202cc363854d07ee18540444581896e13bc23cc6c90d8a185423c454f897a18bc1fb842b900a1ab43de43f78d4e1f2c40087ef0c2a25221abcdef1c85044e0ea857b06ae15e41fb85710186168c08981f9059a0c5c30483cd078217642a7883b059a07e4259868d107a0ccc0938619052e1aa470e4333846608ac12e8c90862f0a840cb828c822713a4089831703d20ccc304801307820f3441d88cd0e490cce00a82a1033a065c146833312710d5e1fb80c303aa15c42d6842b059a1604749860907820f341e3858f03f20d5c259868d083e11cc72b454f8b1e1d42215c0c30cfd0fde06181d50af215ec2b883f70b4610ac74985810c12004c1e083cd078e0adc2a7858f06af07e425b84b3013e1a3420f828b1e660d5a2c0c1970346153a215c1d50ae215ec2bc80c307ee168c2ec842a8a9f07e414683171d2514ce0f486c6885725a440e8c7287ef17642d6875103d20fdc304801307820f341e3883b119a1b1427784b708561b146e38dee88571c042a3848b1e490fde3a88317033a065c0d1828d03f213a4089831703d20a441468333813e07fc21540c383aa15e42bd85e30b42167c2fc85f70c0a197c33186610132030c69f833307ee11ae0fc8d7887ef34fc04c824f01ba0b3c1fb8d1b17250fde2778d2f0e4d0cce04c80cd066618bc2a743339492153a127c323064e03c413340c3818613bc04c85d9049e07e41fb8333051d0fde2ec829709c202dc5e08d2f04ff1aa4402424f907e092a061c3330185033668d88a081870264330865f018607e414784e1016622842a680cc8187026412784b511421a34061846b0e4d093e269862f0199092e402881d0f79089613f87ca8287157c2ae85a102860ae417182d31be6143c003884f097a23ba0a1c68b17e2143c28887550aba1a4c61c80a116fe0a3c15b801301760ee441d413b8b3e16840ea822502861a0c34386890d3a16041fb82e505c60b9c09d824f0042092c287881702290fde0208bf10a1e144429983f7004238444e8817f0c321bcc14a873781320ada1fbc50f06d6144439b83f70eab1bcc29843f7852e141c27782b701320a540c481bb0eaa08cc021880d07ee118a3aac4ef08fb11f4406866d07ee2cb239bc28f01421666257833f000d14ce283850f06d613bc5bf80a1095e0cfc0038179022a0a34093829708fb11f42ac859907ef0a24355836304ff1efc26287c2849f39cc427424b915e00820a1c0410b1a08942cf85a103aa1cc4127811f000207fc1fb827f0de21bcc16480991b6a0a5415c86d10dae0b8c1738c310d2e2284131841100b235840a1887d03e61e1c3c5878f04961d5213fc11f0e6214cc17282d304fe37cc0f38e170c660f6433a4533820607fc14a8099013e0b2429980210a1e1e0a299c63503ba071a1fbc1ff00820fdc14682930cd21b4404c8697002e12c41e7424f8b421cc40ea8199033e046c1f68b73027222bc6f9827b049e14cc06b86d30e6d22be22d8e708a671cc413d828d049e035c3478c150a63274401042258b42075425e82250d061a2434e85310c5e22bc3798a550a660ae417188ef9862202c476c9170ee237343c348af8c5e274444388af14aa0b4c7358bf0915f221c6f98532910f143c6704533851e128c5f84531865a141c3788bf10dc227441738d4c844b0754020858d044a14c2144c3630f95089637986f10b421cc4144811f1a3607fc52a8293051a129c11242898b421cc4378819f02360cb429983ed08321b4436b82e505ce001c34b802105120ebc25d48818c6619d23c1c6330dcd14c6020858d0b42075439885310f06047c68d81ff07ee02ec52a801705a60f1414a89930946027c6a686e687ef07fc149828d01320b941698df3002e079c31983f70ce91e0e2d0873103aa06640cf811b065a0fb429982e505ce001c0108633075e19d41ed8ac88a671cc413d84a3049d14c62d087310a0e18bc0cc819f049e0b9417388af0041093e146868f17e1075602081d50d32093c2ad858d06360d74478853110722c441548017075a20ec47645318ab6067c440888716210d762ad85a10caa327218dc69919422d8a184c2a71071093e3a88309049e07a40ea869906ba37ac41c82a706350d76184824f03aa132c0f4853118710c6e4dc869306ba30e2184c1d500821a642c6824f03d20c2408c811d10722d8c6f586bf0552005c18d80070a63228c427431b883e14cc1d4853116d50c260ea80410d32163412781e909d216b439883090236040c41c8b631bd61afc37d82a903de005c1ff83cf074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c43d44aad8e362aae25e871c88d30214375871b05621bc439280410b4a11a428785110eaa048450d8535004211d420c80071516005c546c0970076112c05e848901fd2a2e0bb8d56943714442878f5688d31c9423a871b08320104042862d08d231d441284b5141f3c6c6fe875517821a1462a44698b4a1c6c04286eb097a11a450d8bf088d31c9468d80850dd61c6c15885a50c5a2b9c0908d5702ee12f43348469000e283c01082eb1431283e20c8041147e0ecc2d9837d09761a14012844e8e371c9420c8085141e346c5e788290a6a2094288871a949b2934287840694fb004c00a89da949b18b437086e70d1633ec2d98b069497351437349e98d0627a441c894c93cb11544f245358ac20ed429a4a498a3e1b2a510c0850c5a0b4c6428a0f0d161a3c2e78de1075a0a8c68f4a1b8d42286638e8b1493d30044316868b0d0634340ca894e92cf18b400a868b0d1a259c2d985d11e860ed414589e90041283e042862d02fa17442e983b31be626fe34589bf17e119263e582250c9127ee443802093b737844ed801693df0b744f4c5110dcd0fde20f83f685171a3436e86a1051612d24edc68b075a33e2145cf1b05160bb24dcc03d130126de73b8bc093431d9476e87a488af115c55d499584a21d5a4c8cabb0f41261e098816493031064645497f833e066c0b2497990162d0a42cc859189d25a61d283a906d9252e45c8478929318546f286c492671d5c3ac88a70ed1246e4e686b6846307fc118490d9e3a001a482ca2d0ea923c60ff829291df1a24673809911d306f414748e582ea0a32449c4d10d36244c64086b7118627340568d9f178121965168631155920fe4b982010d2d1dce20c8772904313a4003424d8532093417e48198bca010420c84d10d362284259882318ea1adc5e083ad0caa18ec78d82a71bf9205e0fa87a08f5b13d43e14789819600823c1c3ed000d1dce34d84488edb07ec64340c7818e27923aac5630b661c3a393c0050ac235c238dc0070e1f00843188f228e03248c39e46cb92461e8235ec11702f60692359c26101ee0caa33fc561076a22e2324c79d114e1eb22c0c8710fed15fe04c862f0cfe02cc2a6454f8ac20ed42d986590219147648b87ae89d3158c0ff8aaa8957080440c43658c520d942ca44799a36319a104c1f1041111d62f383ad08020d3426783ce88b700e4003442b945a0d6a1fbc56112090fce06a802087ab0eb41e7435d883212142bf431f92fe0102181c2a50d79075637b86bc810b021438b41cb889206e65e08489163105262638c3e822724744748868811b187c3d240858ea209fc04680850bd61a642ad858d06ba23c40ea81130232047467e8839075a2c447148017015a05245a289310e79052636284ef1d39044e0ea8aca810b044c1ae81d5011a02140e58a0f0df6168c0f485331c860ae427781490bb2229435886b303720e84163c2c70ab216d20dcc4b3096e1a3434a81b8858f1fec3f58ad30c91052650785a30d3209fc18186bf055a0aac685831f0292350c2c680070d220b1a18fcc0f198a12d4346869513c10c0e507869909aa20e435a811d03be16340d2855f18c230e40c7801f12a1072e04281d506ba14cc39a85590b46368c0f48826810b0d740ea808d0b5a0c0c2ec808503d2226c3258ae90ede072c3cd430386de0c0c042ca0f0df60212181c1e915620fdc18f889b0d8a0a5c2998ae9019234640d7876f0f3615642ca81cb16f60f54181870d0a3a0fca1fbc6990d7e2bdc265870482270d740ea81130b462ed2089c1e90226030a0eac08d03aa229415484d701320d742f581e90d8a14cc27782b9143612d21aec08d058617d40ea85a104fe0d7457487a512be1e821aec5f50d32156c2c6835d16c62bdc0cf8838858717d426586f716c50236046875084ef12ec0578b8c84e30134003424b9bee09143bf85dd0ef9030e3b787a51c5a1e12046c0c3011a168c565408d818602342d6824b04e2083c09f827705850b162ec8a6a85871f2c162880084ef030c04685ad0496082c138c13f0f3a1e9c30a820f0d8e1b1406483630a02166c0d78018849702342d6813f04e2156c061873304ee092c16187950f120b164be86150a020b12125c6c715c60a7453585d9049509de061808d0f3a1e9c3c286150d8e084623a8363042227ba138c0c3011a2b2c2d1827115060fdc13b86830d0e1a2411a81e90d8e0ae46ea8e4318ca08ac49184ef0266350c25e84b3085612d213bc0c3011a13a456585a304e22a0c2d181e904fe1b1c15c82bd1baa390c63981f5053a248c53584ef097a176413b8691083e163408c8e5684ef09fc25984b5011609dc0b8845b0b1a30e40158c6088b704640a48157181e071c215c0d30056116c01041b9815206e21fbc5a310ea3752163cc6918c109c654181e91dd20a744108c070f250236046875084972394138408d8186092c2f1859f0b421cf41fb820f0ab6125444987810ee60a740fa8afb058a183c2e88171085609dc361870f13ca1c6c04642c586c61b1c2cd82c5058e0062215c29d03ea09c21fbcaaf112621d43c0427f8af60102125c0c30b42167c3a88ae90625044e41088930ed9030e0ea85d90ae2030c08985ed171a17bc04c83f703f211ac12585a3085611e414b827f0d521e043dd880103962e62215c099097a02ec317828f0572) (ReplayFast.packedGroup 6 0x144428382c30b3a050c298813b0c0a193c04c896700420b94421829708f9167632c80208587021428385110a1e0c6c2cf85a104fe106434e82c3028614c409d85f90c0a346c5368bc10a9f00f42494531810a1a2c2984143810a050c18dc5f5063501de0358067010a01dc2d9854f0b3a04ec3278df30dcd16762a780850d1615742af89d10b3916ce042806b0b42019c33180770c66153c44386e7177e1a2c15c82d3027617643028099096a12f43538c308a9f02140a1c65f028501de2ad862d0bc618742a785d100ee06142cec02109570b9c0038459884212aa18dc6eb0635050e0a1813a843717e43028099019901de2ad85b280cf01ac2cf80850436143c288850700ce1a642fa86eb129a253c41c84d50336101c467867480cf021410d806b0b3e168413f84590e4a1d3c34e8507101a144428784ef00ce10646a2859d097a2f04224849300f601dc01e8329064a078c15a459d8d4e292401085d907de264a033c5070d3a143c288859d0d4208dc03342c38ab618b42f182c30ba11166042821b0a0e01ac2cf84ef0de61b3c3a7845913ca192222cc06b010a168437984590b3b2ac438e828b0e661236352820688b3021410d850700d6167c34e827f0b421bcc36b86cf00cf1064558871d051612f43528bc10892124c033807b176208b2161c69d14c5086e035859f04fe021410d86990bea0b0c3758459152e25344a78829107213540cd819f080e163433a868b0d22157431a8bf100420ee45ca412b8f521ff40958780860b2494010832712ea0c8a10dc08504362fc404286a100d6168452d421b80d6168413f8085149a123410d87a90ffa1e0440c812b8ab204ac3cb421b810a01ac526859d060a086a1f9c55902550c1613f848d057216841f988110e662abc182448d8c5a211448843f38b420ae455883f30d061b8424688ed097a195a1f9c5a1156209fc15c8911091a1ccc182c30515a20fca32bc6570c6a153406782ec891b1a8417582e913f5086e2ce8085149a01ac2cf848d043519b61df84ba87e71e7c33688bf0f150c16122877d0f2619f4425421b8b3e168413f821b0d061a1c44386e10c6a18b41f984b5097612f41df83b90e3a0b741bb421b860a250c4088aaf14fa2044557873305b60b7400786a70bb200843198bbf043612ca4a1cab114fa1c72182c00f097a0cb4353871d0bb2204416e82db0e662abc0108633110e2efc345858d023e000418284bb04370f6433a830b061e314c5d9866d0435244631685e3137d16760428a4d00d6167c2d0827f0d3a292c2ce84c709a6346c3028a5512221ff43c087cb06c6156440c89430f2d2446042806b097a1814365871d1022078c16e82db0e66008476f83ef0a4a03844884a558c5a26fa526c74f149a01ac04286f10de616845588a5514fb21d46e94a4d949a1d3a52ac0850de61c72526c08500d609fc34e8a4b0de62aaa525c8a1178203546fe49e9914237f45e0418f8abe063a4dfc55b1ca61c6e2e88c170b19196632c865f145a026438d4659830618d41728659137e174a4a5c3b312951166375862d0bca27a437042458faa1e944ac87928257091409581f708b1286e3508be092cf0b8c3508d5880d701ac392466385c6198a035ca1b112601aa3e2c9670f89165e251859694431edc14f84ac868f0d1c3fe4a1b810a1bac035c06b0e961d244ae874e941f1a845f749db8f761fbc3cb8c8f0ed125c666187f690532154350882892cf25c43e948cf8c6a00823dfc8cf0f7d20a600e801f0c660bb437348198d42221c40c43f3910e1b845f8863507e5208617486e290331a843708bf10c6a361a335c7b518ee1e8a331c6a117e1163e3db87eb0eca323c3c944698426374c6ef8a6b0bbe1fac57c87d4849f084c3a7406b810a18b4035865f0cc61794516824f08d115fe07a854c849f02144f785d90afe143c2c7802105b61b8c34686a1049e0a5c3548580849f0c8c193824f0152054425c85c5038d198613083288b1f02d405d8d45064d15fe4f78bbf0dce0b6c5958b3c88d301ac2f48a2d0cc2197c04284690b1e141c2bf458f810a01ac32f8469145a026438d862d0bd2179433588410b1d1c6e5e8868f13a1163e5df86e1179e12ec3478a550b1d19ae0358a2d08d20264042862d0bd210642698479104a12e42888829076a0084334c2e5104111a603585e50bb211a22d5c6a1196d11a63a7828b94d62d42035c06b14420214316806b0de627bc3928419008229f414588250856141c23480210de6264c16d838f0dc61a0c2244469810a1bcc31685ab149a079433a442b88321b8425a86831bfa1142145c0850de629f431689ef098e134c68d842b149a0fec7a889ef149501ae392806b11261c6c042872500d60a2c50d85110a0e143c53e862d008211a42d280210eaa048415885350832001c3348a8d13b519a6158862d12ce28ac37144698b56101c33a81db00410a2e042806b14fa18b439288190dc21b9c34586a11ca633ec2e883b5051612f42638d1b032219d452685a5143101ae3928041010a18b437586f10cd21c6c15884690b56283c28785110dae1d5450d853507aa008420c80070cd6005c04b803b1782112c05e8689092601ac01a466b8cd62a2c0bb8d12941f1c6c334872508320104042862d155a31d441284b507aa283a556c71b010a1bac5568ae38f76)) (q (ReplayFast.packedGroup 6 0x7c1d9818f0bae173c0c385ed000a103c1b48a3e817f0214033807704fe1a7405f87070dce1b84525868b097a054417b40bf829e01dc34e808500ce09fc05f82c30dd21a2c0ac89e902a208420acc69d083209fc0ac821105372c0c0dc88a08497156454442378ff61e541f9877e842312f475341598832054458188a1071e0df40ac41518d3a134c68d8b8d15ca064c2e840bf810a053c17c80770d3a019c0a1827f0b5a10341b581510dd21a2c05f84bd1a36047448c858c817f1a7445089e90e66022c05f81590cf6381411e88750f4e1e74165821082b3024c5c68a5907aa3c6a09dc69d04fe019c09d415180ee1a7413f8067010a292c16d813b897a04ec68d414f80ee1a740428067028609fc00e801f13d212f42698d1b02b21b9c15c82ed029e04ec2d1815082b3021403b827f0d3a00744f48d1b09a612f400f806702861c1c09d85a302b21ba43458ea7031f0ecc45c41598572053c0a8c6a7049637dc49187331c81053e5c689be82871a8470c86e8827716b408e81df0d561a9c14b85d901032b942c6818f034901de03380850b4e01dc09d808102b21fdc2aa823702a2053c0a142378fee155429f86e082b3021403385a700ee04ec2d48159046e183c040814f0c920a6c372868d063e18e401080ef103616440ef84bd13150c7e6d78e5d048a0fd4353429b838a362211bc01d0c6e0f9472e86a7097a164470b80a918b9056604280670b4e01dc09d80810dce1b8435081590c9227bc6a24159810a01dc37086a10d162efc03385a70276056472e8daf01021ccc3408a6b1c49056641284c902b1020626388991de216440658080827704ec3a741518c6e370a0a7c6a10dca07146c3413b80ce04ec0428393029d04ee042814f0d061a2c0338237053604ec31f888d003612f4298413b810a019c0a7868b0d0608dc14d863900421b6c347868d00ee16a409d8ee5097a31d445084b3013a024c06583ad0b96001c00b81df1dda0544194413b8c1e019c2d48749027612f463a88a10966027404983ad0b96001c00b8cdd1dd90a6e0428067029e1a2c341823700ee1b9c1618749053636bc446831f097a292a14dc74908d2035445084bd053511a601085311332394a11bc01d0a6212f4267888d0c6e05661d98a66829f01dc03380850dca1b8430781c5029e056431b8d871b1219220acce5d08d21a9c40885b31ba60d1c1a48411194d053e042806700ee1b9437081c5029e008416e80d50bc222820a7c4190c6e0f9472e8997096501de03b87f7029e1f64209855515761ea203bc0850b3a1bd40a7807700ce16a40ac8e5d1b5e058c17b83a1097a12cc25b86490d1a1a5411b89c70c7e006c46f42379b2a08dc3744159810a167437a814f00ee019c2d4861d0daa1b3432487490c72183c2aa8bff063e1654093835f07ee0084444822b18ca35fc0ac80070ac604542e5817b0c5e27aa30ec0850b3a1bd40a780670c3a1a84324c7490aaa192230ec0850b3a1bd40a7807700ce1ba43a485550c3a008417486498c9227dc29d46498f4e207c3cd461d853612f42aa80d505d612d420889848bc312f409d429b8d4e1aac66385e105361ee22d9ce5d0d4e12f40448ddf10b20d1a2cec74f00ce169c0a785a90b66167404489f71bbd16ce6e98eb88b3b222c353453f8d42050a1c9c6a1072614fc2aa8ddf124514fe1c9853b13ee1e444ac87d28a7738cc40a879487271e8c3d387a113121e7a1c2c3ad1091053e033814f0add072e0e588a086370c6c374414f883201dc03385a70b5202141c986f5098e226424284b3075a053c29d87f7070a155418f8080829f106426384b318ea22642df85cb0b8e0104040835d19e2027434480070562045c08a814f0d7914ee2428899098e14ec1c2c0d501961ba42a48683070a0d7229dc485098e14c4040868300820e141c686e90bb218342a482b9118e06740d080e102ca08d45358e3a87271d3c04280670b52169c03b870706360e4a23ec1df06410e4e20c847d0c1e18e40108f6118ea22845de809d01260eb42df85cb0b8e001c00b8041022e077c0d283150726049c29ccbff0e910e4e4bf8eed07261a24224447d8dd21a2c347847d1ec231d44508df90196027404983ad000e005c78d817b1dda077c0d18151064111f637486830d1611f4298cead13d111f625e8d1b11720ed41b6847d1232010223ec4cf0816346c0ef84bd0d560a5c5be81970042087c0e38c1302a6323218dc70705870b6c6c441638d5227542da86110f4e31dc3dc41438f521f644ac879680ef019c03b856e810310642638899090a37f42254077803a019c0428637076601dc0a1816314ce1834348882501021bd41964081810a0ecc31b8067003a050c0b18a6700ee169c38383f9147e0df41c0808082c7004c1e68c5c8103007438383b30d22209425d84bd099a14fc6628dfd0101050e03380770766021431b801f003a169c2e785d30d22158c0c388250976004425e832d0a7633146fe86f502c614e429f838101030204499813b12d61f6209dc923198e21c44e440778766021431b801f003a169c2d48419104a12ec26384d31a3637f40518707117200040ef86850d161ba470c830d027a01dc0d0816507260e342274077883201042e9844f11ee0e4c0b2406b8c6a0b6c373406780d616842cf808500ce0c6c03b84ef0a1e) (ReplayFast.packedGroup 6 0x1e843cd8785191e1d5a1acc413069305043e9429b80ce02fc6d785a700ee0214182869f05e212d4377808b03720d24399829b1cea0a6449487ae853739d4399829a86931a8418d89831836028c1a3c9e70d7d0cb600e8e86863f1a8417486e8848b36bc122431b8d420bac374430580ee134425e8067017e3832162c01d00060ebc05184ba8283184462740bf80ee019c04280bf0b521a642f58141099630420a0c07700ce02fc2d485eb0ab6021413f86990b1a1cc42ea83ad0ba218e44158a971562053c2d68cc1058a106425884a506da2c4435b8141052e067c36a8017004202cc06f804f06031ccc10242c580ee019c05f85a90bd6156c13f86990b1a1cc42ea83ad058a2c4425a819f015a005a162c07700ce02fc2d480850d322a5c2ad85eb04fe163439885d1156220e40cf8209108d02fe03b8085017e09fc34c85eb0ab6056454b858d10721c9c08c8b11055e02b474e40e989961bb45d78bbf0d060bc205fc077010a02fc31b863901d21bbc56186831b121b92074c08500ee02fc07482370842107c34a868d0d0e1a444bc8637058a17c42df84b7012602b479b86d50d750b1631c86370d6e1afc36a89df0042001c67f8472846f108420f8839094a17cc48640e9846e01dc34d80e8846f021405f80670b4e01dc16282f1096a31d425986cd0116171c2df869700821afc0f88297111206e411b829b853609ca0dcc1b90ee50b1603b84d7010a02fc31c8637058a2b8414b83010e6604b2180c6a11b0e1b92162c0bf12f201dc35a80850d9a1b5441c85f309ae1344162884703e208dc18089310aaa1ed2180c0770d6a021436686d5107217cc02084d70c1e0b1442388890b2a0d7c1fb42c58d26171c4298c64817f01dc04280bf0dde2114561429b846e0c0414d8ab304310a6e5598790846f1e8c559879e817f01dc05f80e98e7a24c43da8abd0f5d02fe20c869b09a212d42988c750966024c1d685f11e3501de3a780bf00ce01dc2d680e9010a0a6c162829b0dea084411b8ea7097a164414e80f7142e268217dc2f70d2e16340fd89bd0022047a17bc6930aba157c6cb42cb8ab217740b142c5956221d214dc0c30f4e1dbc3d282110c2217740c7c9650f3501de03b806701d2168c6ea807700ce03a42d18a83031e019c07480770b46021405f8a83042209e64988c7284ef007400d863e84231bd4408418f8cf608f443a41578dea30f2074c0bf00ee019c0748724829f18dc522413b8c5e33c425940e984fe2d1c16285ac817f01dc03380e9017e1a1c34e814f042102fe07480bf00ce021409d818f138e18fc0ab82110036053c346841f08421b94753870705f609e20a7cea7097a02241a384b30bba053a112c02b12a212ec1df84b482af02fc03380e9031e18fc00d815700ed063e033813b01d202fc03b801d02ae063c108c7a90fb23a5c3fe418f87ca0074307827f031e08442088ea70112374c1a38a170ab221f42ee8d4e842312ec25980af065a005c05183cd000232aa0c7c691042212ca0abc27f13d208443a7413b81d201dc03385a302ae02fc03380e9027618fc00d80770b4609fc4f484bd1df104ee03b85a301d2019c09d8157831e375209dc01f003a01dc2d180e904fe019c4f484bd0e2604ec6ea40e981d21c920a0c48f1a9503a63a7808500ee09fc2ad80bf0c6e18e4074869d0b46019c01081410d421b3436d81570b1a359c34e8419044a12f414d4225860a1c720a0c6370c720084112869d0832156c34b8889155e055c165858d05ba041c003809d005a009c45080df089e12f407084651e8a1b2c35385250c8e21d43b781410f09089634e841904ee17bc5728193105503a63a7807704fe02fc04286370c72019c2d682c501d21a1c1b583f70af21a24206855b0c1e008417b84bd044a12cc25a83d506c6172c049809d0b36005c00381271dd90bde566895a81d301dc05f874f04fe021431b863900ce16b41b583f70ab600840ab858d0232001c210809d096a12f4074871c82af17645c685bf0d4e024c25e84b681d3021416e827f00ce16b40ac855b0d561a9c14b85d918f6163408c815719fa0c841d680e9002d0b2e383871d0dca12f46724277876a31d413b8726858b106434e81591a3603345e084b3075a18ea0acc11d15c9053e1d0824a817f1d3c0428067028601dc05f814f0b4605641ac82799d5202241a384c51665030e06187a70c221e920acc077017e0214033814304f20564341831b0dc10566042807700ce050c05f814f0b4609e42ad827f02b20b0c374868d059612f46e984b3096a31d41d682f700360b1467b42f7858a0bda165c55b0d4e17645324159817e019c03b808504fe056213cc55b003a007c1d985d70b9e05c42ec8b8d04f20ae4374868d1656209213cc6a7097a374c1a484b703ee022c13c414f817e019c0a7818f9d4e02241128a5d068d053e03b8067010a156c0a7818f0d0615e437086e91ca63624383418f80ee09fc0428067029e02fc0ac82c3010a01dc13f8067029e02fc0ac818f0d1a0b2c00d82f70bb2265c6778b8c85ef156c38d42cb84fe019c2d68085029e0dac1fb818f0d1a156c01082cb096612d41d68cf7171a171405480ad043d0b2e2d681d90ab609fc1c284ed016a02bc05d821f064212ec2e28c7a831f0b0c37441598e0e1b9c4df85d90e8624843a3414f8ab6))) (q (q (ReplayFast.packedGroup 6 0x1dc657987f08e6f0f841ca449f83fe127c146829503361cda3b7c61d05191cae2f0861c8e4f080446e471b8d1e1a2c65d471397ce0a52384c8e5002d1b6e3d187a716de1ea234fc55b02fa2e342ea467d8cf620cc2c242ff81820bfa33dc58b03421612304ce5d0c121fd2334c2d30dc9198e0ed813302d908fe3d087b30f1e08fc3bc465f8f6e24743da46598abe328a32bc8e90525193e0ff8b1c82d7048c0b546498976335425a464783f20b7c65e462f8d7e0f3c69c45db8f221e4c2ed87948c3f067c092461d83460ada304c7b50ef62f7c3f9418f8c1a063c42f45f78bee23622f0c013002218222e5cb7f031116ce17386e48b4f25cc59043098d6e0c2435c459d80420436173810c8b2737cc086859180420fde1fb820101422f42086c09f10b6006c28884ab076a04321fbc63903060fdc2b083b50bad06d636486c50572183c274416b82de05ac0da813c8afb156c592457985b632ca2bac55b0bc6394a2b8c3c70815118649d859308c10bde0ef811d05ed14fe20088d48a4b0024292453b8d82397a0a7c09d029d1386270812283731a6c0dc44b781ba12da298cd9d12010fa634c86fb07d2241c44a42798aba09e2292c4891a2d13b6360898e829f053c51b44e191ee2ea2167c6a11a2906e626881b885070b3c14144cb80363cca25bc01b1b2512c634c870882a3156c0a844a58dd620a2247c44317d911ce20e8f6a88df07ec71e41298ab204a2234c69d1155108634e8a9e881f134c4dc440d802221921fbc6390cd1055e286815687eb107469143e98d321caa1eac6a118050ebe23789a687271074656438f8ac62a6a035c6f300d503a62af80e8869313443b9432f8d322a5a18dc01f19e50c161978c1c85f7068c27042f784c232ba178c5eb0d322bc2163c2c70d7e02b415742c78782181a13fc6791482101a13cc585140e0cfa139cf4b0493305c2ea4245812e00d2120c39d073e2e1c1f4832d0dd107de0fb8241128108861a487a6840b000c210829b097507be4008615100907b600e8f40831f0f34306418b80ae00d20a0c3e10101030e3e3861f0f9902fe20c84d10d360bc2040c4b31a0e12ea03bc077010a019c05f814104fe020434880c3107a03a441c860f0832107c34a868d0d322a5c1c28013053612dc04580ad15ee1afc36a85d90afa08840c58115024e07bc0c7827303da259441687b683df019c2d18473060903a634c860102361632061c08501021a3437482b9177e10640338077017e10440a08699152e09fc0618ab101d208142ec824503da32540f742458f4e1e94308818e840b2ac434c86bf052e26ac12440e98842107c348869910721ac42c6811b000d030e042806700ee02fc0a08699152e168c13c8a828103019c05f80c304ee021404084b307ca18f41d0807702821a6417886cd0daa12d4074827f048a183c54b820505f617640c781ed04e6259412587b684e738cc64a87fa831f1e9c0c7876e810303a4042807702821a6454b8081040b2ac45a14081810a1a8403b8067017e050413f8699018609dc1228a9701d2135c3078ab101021a5c0f889bd09760e8439e81ed04e60b14102826d1b790b1649887b684e707bc4988ad10f5d07be3fd8ad50f6d07b63be855903dd0206074808500ee019c05f814104fe1a640618a9709aa20e430086a10aba15d414d84bb01161cf404081c503860bda040c55f03da04dc04082f7052e0ae413941ef92561dd2074c08500ee019c05f80e902821a6406182770c1e2a5c2d181ef05e212d425986d50d9a022c1d083e5060a3cdc5ed86bf0bb20b1a0f7c08500ce01dc05f81410b4609fc34c80c3152e20e426a84d70c0204742c6868b0d26157414d84bb011607bc182429b87ca0ee20f7c08b198a0a6c15c8c64818701dc0428067017e050406182c5063607ba1a4c7b90f2a08fc3bf41ef8d3212cc25a82f1152e09fc1a4868b0d1e1b441c28013002202b4049809703de1afc2be838f0772007c457818b14290e3e0028edb06ed0e1634c88a50d7e16341b5c19f055d0d2625a808b09661a6454b86e9057233a419683490d2e00c44de82030026249a18dc2c500ee030c25a808b010a019c0a0869909662a5c350831b063e1ba41bb82b911120d2434b435980260ee21a4c6990ae21afc14b824904e707d413942498f4e1dbc124879a858b02140618077096a022c03380bf02821a6454b85a3058a0c121a3c7eb01c61d92182cc73150619ec15d829a858b022c34c8a970d421ba415c829b950625dc63940c3810a019c03b80bf028209fc14d82c50d322a5c06189310f721dc43c38e2f0f6d0b1641c860109ae1a6454b86a106360c7c370802103da1ad41628081111226d214dc8390c021a6454b827f0b4604742c6868b0dc21ba435a82b9145602040e48a83049a31ca122c4d113d103a637684cb01d209dc12286870d1a10844ab86e518360c144e3424581d2132c3768244828302fc0a0841105350c161f284b685371cf46d78aba848b12cc17883e50d06271c372414180ce02fc122827700ee0a6c18284b30742050434d85308537019c05f824504ee16a403b80850d420c1425a84b307ca271c31f8f330d122f6c1a389bc848b021403b829b0d061b8435784b307421a6c03380bf1b5e1cf43a58abb06b238ca0a0ce751b5e091429d8349125207dc0a0879086d3) (ReplayFast.packedGroup 6 0x840b181bf10c61b4c3a986df0c1e0ccc36c83430ade1fd62518d1b0e3e216236ccdaf0ea615bc25084a31a36106439385970e3e1a4c36c433382c606fc43186d30ea61b7c19987270add0cce0b18daf10c61b4c3a985110a1e0ccc1a1834d000e15bc4a68d3f1cba159c6e187f30fea31fc3da433382c6218c3698753066615ba2dace5d0b6a3cd4483433382c606fc43186d30ea61b7c20c83330f151b6600388c5067d0cce0df86df0d120a3414b8295013212bc3428daf1cba1444287863d0db2183c2ca835f067e001c54e82c9145215a419987908f1710642248bc109122c6440d475389a21a6c35b86bb131e068c30341638a22143c010816309a215bc25184cf05ca228462286e282c71444287816300411c2619a8a908bb708d45588aaf05b608b2293c6890d06218c20c823307aa2f9c22a8cc109710c2628f87ee82c70c240b1869b0add05be5488395072e00242d441638612218c20c816307ea149c1a6848f1b3e1134018809707120e2c00b856f17ce25040b786a105d208b4265826882df090c1328e75043221c42ec85db0d7e1adc14b819b033e065436b8afd038e05bc093893d0ea508663c882190f15149e001850f08322f0473b83b9078215bc231c9411e09058e184851102c6367c5438c1b13ce1afc2b741638a1e218c188840b061210642248bc11332122473b80b713ce00fc53d83a107720cd435f80051cba36bc22a84630d2e1b3c36e816303b220620b1c16315c5118e347820305d22e9438386e288ab16a400583988623004c1a6899886131444287802106120b9418884550d061b3c35085271a7e118c05088428a4f218c0098015069a233405083f510860a5c293445586220b9420c84551a7e166441f84628b331a24477870888c7218c28785111a7e253400383431b5e0c2472e82e50832266404c84b912720e840b885bb10e21fca22ac2e50dc60c44184886308320d3422a84b9075225a423186890b320a5414b831502fe06ec00384e10456149e79d820703e629d43cb44e1807212242254463869a0054009841912c911561728311002a1384431834d002636bc1848e5d0a22143c2778419095e0284466868508aa0cfc2cc8007052e11bc6f68925142e12b222acdaf1cba0d7c22a85691011115622a846286230c2472e82e510c61c1c37186830d1e149c49d8311170524ee04c801702ea0a340cd893a933310642248c211781149e3418013002a0d345c180a111990c26293886308321a6c18486bf0d9e34e415382a9069a259641f88cc8a4f180c4f382e50a22143c4318527131e0ee469c883b12c9263e20c834d078206e425c45278d36000c1a188cd0372149a4c4cb8d1e852616341898505b61ba243ac25110e921ae1458924908f31d425984b5075a024c5168f1a88f311e41fb86371312167231bc637076621ac423498b94d6248c2ec84bd0b9e31d425a83ad1e352626268869b0be60a9c35f49858d061a6c6b1497f8dde2b124bbc5d3032219ca4bac3f7108101ee01082dd00f5258e2438b5291bb0b8c46e494b87de258a1f6c0070142040410284bb07b219cc0c8819b07d923760fc8a0f16fe18d43198a2680f71bcc4498419096a1b9c37286330d061e240108bc10892024c58c807b12950bf646e8de30d4a0bf43cd42bb8f761e5c3d482bb11a9243615c88d511ba2434109412d8e662c54476828b0d4a04b24b9c55f0236161a4b5c8a5002e1afc0cf8586817f1bbc05f49678ce6176446e48498d422122188c959062125964a6800692b7005c30580990ce619bc36b8295036621022ccc50f0a22253434482e50cae02842cc4959813202dc32b88408b331a243428599051d255e0f0816f034219ca4a8c1f1150925360ff802102fe37cc146494b864a36341944943824e20b24a0c6ef15b924ee0e3892b824e36bc2b387f5105a1fca494c6a91249249e3f787a915da1eea492c5690fed248604e864883bf077c1908147034907de3dd81f70f2d247620c84b3003e006c4e789e8921b1a946f187a3128a1e92434c6e105b61c1a335c60f1cba241c53a89d510d219aa483c8010ffa313c3fb49018dda02fa476c21314bd23a60208d9f1716028a449c6eb1125237e53587a091bb0a2c46ac7a912ee1eea10fc6e3043e1c1a467c88d1cc922fe35588af94521e5a42cc2e510b2001a455c69b1881228668d84cf09a2128c0ba89390e0d223648e8a2091171fdc7328f54910f34fc14648658832134434d845090bf21d43c2485b81020ee43248013198921661008596895710640018201014212ac02b884f10af10e401a405585ce027c02a4845908a314a429c4190892113c53080390ac2001a425c1f90b2d21260fd8856908f106428786370766252c25d85611ca1211607e80b1016a113241cc73314061e12176c32d05da231c6584829883220a2419c17703a6071a415c039089d20a673b844c903f10642518a6108721a4c2b08eee86b31ab4535879a807f10642288e77007e0cf41ac481b98520a42188c41906222f0240cc98d007d107e20f83b51999205600d80070402172a3e4c19103110afe3dd82bf0f2d172e2e582948f171e4411d87628eff1e6411d876a8bd305f42f485d082030284080884e8ef7004c529466d82f20a4a080c66d1335015602a810101bd1de63e187c9147a1f1a3b9c1f30f21)) (q (ReplayFast.packedGroup 6 0x1444287802101c610645e08e77007e0eb41da80610a22143c4318639004e1a2c36786a10dba03e4058803b1312005a058cbc10832112424489991852001c0588f230bb2041c133832503171ccc5578ae314d62f143cd41078b46354207cc0270dba1a84367868b007e18e40718419178239dc3848cc1075a0ed4431844909120184288850f08aa03e44bc803b03b22a8400b832703463d0a013c03f01c610645e08e77076a218c0c5855b0d2e07c401380071092041c547858a831700fc31c80e308322f0473b870919820eb41da88630892122403085110a1e115407c803b004e008c55080170d2e05dc2e1818b031f0ba46c5418b83a61ccc4bc82db038e077c14b8f3b040d03e620c844909122f0458c899901f2001a095c73310160da443989da81f300440c78f2281c714442878591007d0186288850f007e218c20c84d10692219424489751cee0ed44bf80610ab60e1405b8b1080c31c24660897f08aa25e4350897f0d362c7c78486970b8e170c35f86b7016e0abc36b8021026620ca01fc863083200fc2638507090a22645a389010966180c03089cf008200741fc83e10a8e15241ce86f5015203e40048daf017f39742b4860880c3106401f8507098e12cc1d08863168e240444c848506ba112c34180611bfa055c06a866b0dd10186431803f098e141c24284190966112c44c835d163201843448683168e240404f8e5d1b8600844fc8d0480c30fe41f0854900e60e5a01fc061007e218c07183510add00fe43180e306a20184247803f0832134434d84b5017e2cd4259891d13020e2c1c489cf058e007400880a30002260c3508265027a39d410c8d6d044224fc5aa40e3807e218c071869d0396133c68d806100ee19ec2af84190aba001c349868b09a212f4095814305360814040808b061a08cc0c58be8861b0ae416c8ea711a9062e34586e518c21c1a095c03f10c6038c34e81cb1a36018403b867b0abe10642ae80070d26134409584bb045219246608395003a122421c818a82571a7433d855f0d1612f4012844f091227fc095811d0b120bec0ce830d168608d4405832b0daa0c82186c6e10dd21c1c18682db027a059a095cea7025508a61f083350c91038e0718863007e072c3418419096a06e425983a100c236bc1978dfd089612242da860f1b5e39740a1874f14d629d43d282290f4d0cbe13b80d50dd10b2e1308a5084a7094c165801701260082165c3a9000d072e20c81ca84f30b9447241638d161b92030c03f10c6018434e835102c6134413c869d08320b2a13cc86300c20d4434e803f02c609e4197890b1bed0d1e4318489000212aa197c863007e018434e835102c6265c13cc4d11a36218c1a8869d08321ff440085590c2209e43c0897b0f2e0b2e35081f905c6212434b84591a1d09e608e85a30cf616242af855d05f6065c3c14163883212d4427809913310556173809f16fd018603080e3897a393a030c03f083212cc03086830d121a6c4e58e5d07ca18fc68282971e59018620c803f096a0264259884f10c626647598d1d139e35740bc81ff003e01844e58e5d0d16038c4958eec81c739740ff8daf142a187c2b6828d05a61822030c863109e36bc1888d390d7e1764030403f807e134425e80e31d4e1d3a071c03f0946133c68d886302c60d4434e80e305a624e42cb8193032e1a4c2c640e3807e346c431816306a21a74288850f0832038c01082e502ea1c9c6c284a11a36218c1a8869d05ca30e43fa867b06fa2b22071c03f01c60b8c42540e3807e058c288850f0042218c1a8869d083212242278039094214441728c390fea33d456485a30702098c422405d8f2e1e041f987a8807f058c34e886306a22f0420c8b030912143c58c84b90742017442080e302aa00fc013802304f21ff43d288750ec909e616d82790d422e9411985db024e20b43d3826d135509e613c826d0ab208a2136c801053a1e9a114c7330c22092c2de85dd0ed21e5c3d48f3b02bf09b4426403f88321a741a88bc11606122458c84b913320c4401f80110bc20ee45a0858d000a168c08f415595c6057c165822881c7058c34e841910c60d445e08b0309122c6425c884100ba1c24288850f05ca038c0aa82010046195c14b832f04f309e41628792865f22ec167427984f21e54162cf3b12dd09e650b8f3b12de1e5a0aac69d06a20ccc0d9817f02ea2f0420c8b0309122c644cc83111852001c058846b064209e42d1826681c71c1c34e886306a22f0420c8b0309122c641728333037e1b8c42180b71705017620c81630d3a218c1a88bc11606122458c84b90a1e0cbc6ce86d70da61b3c02e81550772157434b815f045221044a180e284530b143d2415f8f7224c43d341558d3a17fc23140e388321a741a88bc11606122458c84b90d26009c1c2831114f600441dc80050406063411481c704d2057c0aa858a80bb1444287802110c6058c6ce86d70d3a0d4419986cf065e10645818489101e06ec07185b90f6e35543b2834700ba1b642c740e38fda1d9c3dc825101c62eac02e87950db3010c4e145b990c6058c6ce86d70d3a0d44199817108322f045818489163212e436783a10b72080434b85530c2216f22dcc41902c61a744318b0309120d445e08b1909720e846ce86d7066605c461486bf0bb218442dc43338e4e1e2a0b1c5110a1e) (q (ReplayFast.packedGroup 6 0xee4002811f03b601f437982db103101f62878d1b08321a745e08b1909720ee40028027112601f40c68133025a2b8a099c63505d201da096c80b0d520a741b4407d963223244a88958807f009c31a8419007e134c68d81d700ce04b437982db0ce21b8c17d868306460c9c550807d00ea113a096c41910c6009c01f84a100ce346c26988930a22143c09d81d7097a18d4476812d0d420ba40dc813300ee29ec47b8173032e063c0b480070ce61a4c1bd833e825b04b409541d384260ae477941b984be0024331412d89122e3c25e8a79025a11140b5c52504c6020a096c48912e204b4004839b06be2a4419c88cb000a049c10181690d2e23dc36e81c68277009c01f8d1b03ae128425184bd0c6a224c20c82e502ea165c3fa8291038e1a4c19f8297024e0d7c46580cd8d561fda01fc0270c6a00fc34180cd0de630ea066c027007e019c3448683019a038c0138893056218d443182e90dc604ec53d814f831e31aa09dc4190912112c73b803d00ca1c2409a800702660e5409083a90cca042400b40e3804e019c449886301c604ae538812a8273076c0088b8b0ce60e440b5812f02d9038e20c8489089639dc384839b001204b2066c0270832218c01f80cd0896019c2448a7b08ca0b9434486830c6a224c27781390cae2dfc14a82970ef606ec4ad823307de12b407187e90ec624d43da413990c61064066844b091229ec172803f0d121a0c288850f02723cdc63541398832009c2878511007e033422588930272001c4a68297021904e6431848904ca12bc6d7802700ce0b94342863511261064002833f06f20dfc09d8139029e0f3c70a85d9162e3994494414f8132166400b82851e2d04ee4ab816a819b00fc34480cd163230a432b40cd85ca00fc3448027112600f40668b810cad033601e803f0d0a1444287802711260334003894d052e0b24237810d895a01e4071c95d115d0336257868508320cfc1af8daf05ca1a2434180ab138a0192055c0271126385403cc773111500fe013850f1126218c20c844913320c445e08489002230a405584b90772001419e8123007e063403c86f303ba0b6c4c640798c6a2b8c4bc86a105d21a5c0f88077156223b4246828a80ef076c113403f883212e41d088630892122423280270c6a224c17286570666232442181f102e206cc0dd86f31b5e099403381671562222c4ed858f0bbe16ea013c03f0832009c28384c709660eb44318b47113220942428077004a02745a680210d0a033203bc03f004e141c44c8863168e240420c84c7104a31d4071848500ee0084086813b000e333c06580d30ac605ec2a4854b07de0e1c37a80790d061a2422386e9183e183c0dc8269029d06e6776812702622ffc10c4079804e141c4808419007e131c412810d10c6121444c80cb0a961bd4158854907de2d1c069813b09660eb463a8d0302862c64399808704c606e430785bf0d7a0724326826d1ea501de01f80270a0e22644318b4712021064263882518ea038c242835d08961a0c58c8021021a03b40ab80d501a6152437483ef00ee183c1b6839b001201e40a7cab7162a08845ac874881c7006c31c80e3000e158c0e940cd819a17644388748819b053c7a180cc83ef1ccc10b885f0f2d009e013886306a21c5a0efc567042e1e420dcc56315ce176443887a313161fda0adc8711011054e438821882a307dc3d440b18d422c82030c4891055009e058802709a212f403041438d422c7a030c7010e9d015e3b48a110f2d009e01f80270162015c26886370b39015e01f84d1099e346c4318419003e006c1fb863900c2102c03b814302a2054c0ad800303721a2c34788b900ae0db42548857072906e643486e882b700fc00f801b07ee054c03b81770c72218c20f80071e460db40d0819d08aa058409782db04ca059a0a9c07710c61064244844f072a00e420f836c81c7006c1fb80a28163106401384b5007e218c0e580610162027462b40b190c6106401384b5016200fc0e580610d3a1a243418685096633041d68c75104a0db422a80070042024c06a80170dd2045c0bd860f022a049c34e85388163218c20c84b5037212cc660803f18ea2094244859300ee0db41ca40618c722612013c03f01c6009c25080611a36134c34e855b02a22e34572863904910186013803f00c202c43428a610c722102030c0610a1e009c267840b0942346c25e80e30a2200fc4318c13108218e40bb8b7914c2176417d868b0d260ce422a82051526054c1ca821f05720b6c1ac8ef282a718e440f856314c102c601f88630912210431c8a610ac6214a013c5110a1e0084431803f01c6009c34e80b10d121a0c34280610a22143c20c863902a6056c00080031522077c17485ab040a1c1c22a85270ae22f4a0efc419152609140ef4205826616ac1ea870683bf2a8401f86390a2210645498035095e22e42eb82b5037a06cc69687071b9e0c820adc68503a62a1c0ad84b90b52002c66087090731074e009801114ce18341da8f4882b72a1c25c83b5075a001c00b8117025e03e20a9c03f0c72218c07180270d3a02c434486830d0a0184288850f083210fc73b83b5075a33043848397072a11540ad815301f2383c003818f0076005c7a188330bb20ae416d816f9de6202c535883881f31a24342853681631064244844b1cee0ed4660816e804f) (ReplayFast.packedGroup 6 0x19741348131028e3064129401380aa106401684b510c6009c033803f0966072c341803517ce1a74344808b112600c437482b905d60ddc009802107f60e941f080170732015e00581e112cd004e009801117160ee41fd83e10ce60e640ae81e7029a08ba02ac863083200b425a802700ce00fc25981cb0d0600d434e808b0062224c5c886e90c1e1ccc15d8219022611fa01ac489089600d46fe80d50dca1ba432d8cca807f00c40168863004e015401f86f305a61b9c37286330d061a3c0e58d1b02aa008202ac02710c6019c20c869d0436072c2c48b411a36133c08d855d07d900fe018802d004e019c03c803f09a6346c46e80a100ae18cc02a802080af218c0138067005a00fc68d88dd014201e426780311126020c02b40a1804e224c4318419068e028202bc2651a3612f4033802107f602c40f086730bb206840b3812700ad02c6005839906ce001c0ff8179117e0a5c467828d057230c201fc031005a106425984b5013e25b4431802700ce00b4018803f08ca01e45078f3c80af015c356865e80f300c40168863004e019c20c8489007e133c03c809f05ce020c25d8c450dca08a432d8394814304040508035097501e6016802710c6019c0188489007e346c46e84bd112601e2041c09f05ce31143744079891200841fd839f001201e4446878104721e5a01fc419096612d404f8021006b0fec39b4031804e224c016886300ce106400f801b0c6a01ac01884bd09a6346c01a831f007e000c11286491bfa018402086050b12047450c406181fa12240b5403f806a00c426784d30036007c016802700ce106466683b9067a00fc34e867c807f218c01380670c6a00c400d802d083200d466684d3014608a418f84bd00d6224c476803f008324cc1098150807f12245b64035804e00c468d84bd005a18d444982e5141e1ba43478279052e22fa018c02d004e01ac31a801b003e218c0338893083212cc25a81cb0d061a7437482b9036e0ba41728dfd089612247798265006204e417680a30722000c61286728063202c4768daf10d60c1c35285df13561e8a016c041004e143c288803f004218d403384190062134c68d84a30886075c01686f305b619c437182fb0d1e0c9c191803500d22a82016c863004e00fc28785110042010401880010006216425e835109de224c241803109a62e3c0138893007e000428785110042000c42c8d1b03ae01042208443086a218c1a8863500ce10646d785650162020c021802d0d2e1b3c36e86770ce20e1c2ec819718a6071c11a81270e66077a018c04115be218c1a680270a1e144401f80210c6a019c6cf812d012e005c0eb80310de60b6c33b86e307061a0c4144031804e143c288803f0042218c0208d9f012e224c096802b0062022c56f84191cee0d4431a8b8f00c21a0c041812f0219020e1a6801703ae0d4460f838d070e19cc6d785d910d50186013850f0a2200fc010886300820d346cf8097002e075c096835115be18d4414838307121c8433b40418832218c01f80410d3a018453880270b3e143c28880210c6a000c00084ef1126020c25e84d31a36216430281d70ce619c41f786f30e3a0c22041c02710c6167c34e86350006000420c812d178200ec73b86050772162400a84011abe047a020c0270a1e144401f80210c6a218c20c804109a6346c0eb80830de60b6c03386710dc60bec341832700c22a82041c0270a1e144401f8021008200040018859097a224c277886301c610dc09a8a7100ce2a440418394826b038c01f8041086e000428785110042000c42c8027112612f4431806715220e6c099c00911d9038e013850f0a2200fc01080410002000c42c84bd09de224c431841900c2120a020c0270a1e144401f80210c6a000c20c812d00821bcc0ee82db00ce1b8c5098683077226da020c50f007e1444010812d0832218c27080270c6a000c00080410d061a2407182e9025e2f9c25c83b9002a10040338a91031a0e6403b800a825f0ba40a740e38a1e00fc2888021025a038a020c41910c600fc2708a71004e224c5e08e770742010435085a6825b000c013889310c6028441d820105ca0a3c1dc84010782264c3bd408387de084c18440418432090c2c789db06d2177c2ab894518ee16ec3c3875904de057a01fc5110a1e0084431803f06860d4401388930c6a001c02084bd09a6346c251844303ae05cc054812d01061bcc0338daf0ce2176408bc6a71249020e5c7808304ca23b40eb85a5025e045c0b3412d85ca1c7a054c2e9026a071a020c0270c6a00fc56f8863069a0d4444980410de6077416d80670cee1b8c33883830d061a3c30583171051010601f8d9f0116218c1a18007004e0d44449804114f602a408686a105d204d40fd8232821b1ccc15d8213043221c44ae8aa30d4a2aa2054c0270c6a218c1a885110a1e224c172894d02fe0a5c24f81350219010601f8d9f0116218c1a18007004e2b7c1a888930a221224020848f11d22a1c414801101521a143448083037204d4092811502e238846fd4083891229e403ec083183e0024131404190c6122401386350a22143c44982e5129a02640bf861d056e2e3c24f804103ae04d4097867304c60e1c629403f8a22143c010850f004e218c20c803f0d3a167c61c8cf51682162c2fb867b08ca12242ec86051a362f0458c8c290972))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0201dc6f30a3500e60c981888027004c392403590de047400b403186460ca469f81a301660ad2016c6a11041009e20985591321008e29e87d68027218c01380130a0e1bc40a44013804e004c31680670062134c68d8a2d00461bcc01d40238062346c01380130c5a134c5168ae70cfe12f4016802310c6019c23a889308f200d40038f1b007e1ba415c80cf05d633445fe8489007201f201fc68b0d1e1a842e8813d182e064401f826502ce286201fc04b072500d60098863004e019c01680310c5a346c2698a2d00420fec1d98976806310640098825005a008c013862d108e0082016c02310c6009c00984750c5a224c00d83f700d60c7c01684bd09a6346c51680fd00a619fc206817703ae1d5434586930ab612a400386e905720ac40d281210256122401c83931476010c11a8733042a1e5c4918784805b218c0188351004e106401184b5002631d4316831f00ce01ac1fb801b003e11d401686850d0610ec0298cf70dc21ba400880970bb219940e08007048203e4092800902a500b61a8801b1bfa11d420c8041089a00b404b8007043224bc3aa403180260fdc00d8419004612d46fe8c75004e18b418f806b003e218c23a8893006a1144342868319ee1ba42ec82b902dd008e01380670026143c28880230062008201dc1e30ce100c601386f310c611d4316841903ba0b6c2bc803b0cee1a0c269898d17820e0c226402d945a005c0eb8aa48047004c01388410046346c250840c8047009c449802d0562218c018835109de019c00984750c5a008c01d803f007a103c34286830dc606dc0de8e530cee175c2ec83ef095e02f4070815b10e2148c3f4403f804e004c316886308ea019c011803b0b56224c01682b100620d0c1a8851101fe00fc00387550bb208642aa886a807728b400b81d70ce1008e0138893005a0ac4431803106861444287801308ea18b40118685088e014c01d80ff007e02f400384af0302175a01dc0270026218c23a80230d0a014c008862d007600c42238689112600b4158834306a2144428784ef00ce01543aa867319ee1744003812307de0e1c05e839314e60384021804d02d2202c0fb8d1108e2148a02ac0270026218c23a80230d0a014c316803b0062111c21d86d7112600b420c85d900aa025c23984b9008601342e2880b038e049c0fb405590c60d0c01388930a22143c316800703020584054818a80a728b438c403b8cce06cc2e840238a22218c013801300620d0c02080ff112600b4158803b0d9e1064011803f000e050c095402390c6009c009851100620d0c020802d06a211d43168419145a005c3aa8aa51e86001c22685530d26008c097856b043101061fa840f120a001a01dc4750cce075c3aa8017000e103c07f803e806314442878027002600c468d84a1081a0082018c5110a1e0084018802d002616ac4bc40318a22143c01086d7004e224c01682b10a22218c00984750c5a00c401d8a2d002e1d540bb8f43034a156c090807712f100ee2888013006a03fc01386cf112600b4158803b0d1200fc029812f025500fe04b8b0c8077004c016841908a239dc01d83b5000e050c4bc4035804e218c20c84890892112c342803d145a3d0c6f040318832199c0eb81b30eaa14d400b85d1000e1a1401d8450805b14442878591002700b4431802700ce224c20c801306a20d0c1a6803100d61bcc01a803f096612ec25e8d1b0882078c43680210f1201e452b800706521b94193868b0d1e354c0cf8a1504c2020a01fc6f31aba273c1fd886d0cde078c3054035804e1bcc035841905a61b9c441803e8063218c009834306a200b40138893083200c424780411aba18d431984b3097602043c484bd004223b403c8a57000e015401a86a1111204c411940558012307a020c03110c6004c1a88027112600b402084bd00aa00d435081d30dd101560098041086a134c25e8031091e218c1a18351005a009c449841900aa1ba452b80fd00ae04cc74a405788320cb442d806080ab004c21a84d3097a00c4247886306860d44016802700ce224c20c86a111da002402a801d07f601840a0839c80ab1064324885b00c2032c60f4041802600c4013889310c60d0c1a8802d00ce106425984b5139e0f84045801d003e0fec02a8be700ba1a844448f2b05722354020805700222e2c04b8673000e07240f38131045e08d417e40578572022c1a68351002e028c4c1843b00ae0e7202ec863005a106400984b5011600c41a880271126043202ac863005a10640098027096a022c018848f11260d444c08683121a3caa018c013005a009c20c80311aba18d401fc63300c500c60168a0f10c6004c1a880aa802700b40138067112600c401f80130de6204402a863300f612f468d81e300420b74372868b0d0619ec033805d010729c43a786a70d561b2c2ec82970cf2287c193405d81d60ca41938261052e03346d78117095a177c02e407b804e18cc03d4055804e1bcc43189ef0856346c0f1886d0041004e018802d10c6009c03384190026134c68d80550d3a18144b9867b0b1215740cc800700f218cc1fd867280f324840104055802612f401f80271126093a020c9330426249a01ac02711260102009c03f004e224c1588031005a218c0338419096612d40e586830d1200d45f38055002618cc010809d01aa1b94119822d0ca2) (ReplayFast.packedGroup 6 0x113c4f180e901290d1e3e587ef090212541138f068683156c139858c8497167c58241a9835218541e886c4835325840d4889101921c2c394824b0d4e125c1d141a98c2a192c0d48946867f007c12d827911cd0cf609e8ca8843f087c59441558cb208940aa42ed8dde0b4c103412189c6278c44a8ad881ab34fc19140a781aa029a06cc22f01b208aa086c6a10c5a0432070c12101c10a2e3f184c30fad0876582811d13c5040634c8100812f157c2ae82ec80fb0b9c146817d051e024400b8a050136158417b8a31002617c42e7821d0dda1b3403e84bd13c61abc34b8411051e022c04b87d111c61f3a04bc6970822201c212407d85ce281404d8561012217c42e7821d0dda183c0098b110d7e208c3438097067e0d7c2ca85550fa61fa403e89d8812f004c1a08807012e0a2c21487be85ef06140be809b01220eac00b414d8036007416a814c81630a9405841c18de20ad44e8863303810ba609e8b02840f0a94347868311b6051e0a386b8825f001c00b40fd8d1a1a0c2438d65007a04ea05cc19701f9017607b825b0916168c097800914760bdc02782e9002e02dc05c805d00420fe41f382068667168446942cb91120d0c165432f83f234c2196c4f31c850cae1a18448839b06ac0e6431f84161eaa18bc01709b22302188c3fd148219dc52182fb0ca50b0e3f18bd90fad06de37881b6853b1bc437382c3053a0ff40f1830f09b21532186c6e31a8e1b82184c55b10cd0c1e2d08c5085ff0f8c182858c8563004c3a241578d06055c694857905610bf637d8ac485eb1eac49887bc84030bd4699820085eb1adc41b86ba85db116c22742eb8fc2130c3ea42e987fe0d3c1cf42df982e007c18242db98921a5a16bc5d10baa0f941db42d5910a0a32165c6890d2a1122164cb1901050b1e1a5858c858300542ff8caa838305842d98020805b36040e0802d00410afe0fc8713059d0aee16082fe818f031c364429d87fa0a7215ac6f113a20ac60b086e0853b1bcc440429b8ce22904321428b957e1f1213cc2d51dcd09be0b086e684db09b4069800084db07f40698002821b043437140db8dee036a08bc0f70dfa045a0b7c3e302dd036606c89fc84cb2ddc4134263875e1e72121c6a10485094e268869b1c521c1435b424f87ae06b4386424985b2096c19141c78d42071a122ca010f4d030627c80c10a4103ae20a80ea84871bb408685ab02c21b92047c051011e3bba120c487089a028c22d402b802600aa11bc0d7065d055604d8814829f08dc0aa405589b60152052c1f9029d028e20d80a2812b106c0524007812a001a047c08f000d026e04d8006806f00dc00340338066001a014c029000d029620e8006804b0094003402f805e001a001c0030149000600080a4814f000405340598002016211cc77709861dd2042c0850f61014e00f801b00ce014a0c0c6f50b560602114c03d09ba0d4409542278fca13c43f74225989223aa110c6c516923ad210fc2bf1009086e3d884150f5d08666df845f123e011c3ad410d8b560bac08642179d02200210ac5eb0e9d084e35f820d852e0832103c0f70916152205ac3cd064a0c8c05a819d002d080e28c84f1040637a2102c54b0aa2142c20441558836138c4f185f31e3a05ec0aa83b68407004c3f142018d76139457041ff95ea1fc2050c0a10f1d07de05b836a83c334d44f18601188500ae0fc82e3009a1b8c1f582770c7e0b3c0df8b73052a0aa401580a483bf1da43f7847b0fb1076e3d787b308f61d620eccc6f0fa9075e010804f05ae2ada0eac91309b6246c06641d3803a006c32141c79736071c0208d86838f30340b08bfa83831b8c06e86e0822302bc615828f022206220dcc1f50f5501460288006836f01040c04147879a0bec0a341a582d61b8a0cfc1dd1b410606350881102ae06020ccc9dd05e6152400e8408831b136c0ea418b8b0e16242ae88f50d7d0606285802082df037403341618a1605820b6c27702d70fac033416990ba0f2407241618a1a00820afc55b0c9e23ac56b82010696001a0aec69b09bd056e34c8b0e82ab1a440a9c5d107ca17520a8c25b1165053e16f8bd6829b0a4c14680d505e905262e08b9c828f0a3c18b80af002d050e0c288f082831bf42bf413d883a106c00386870d22041e1a88106827713646b4413985a20a3209ac3bb0b9d04ce69f82d1064d04be07b848b059504b63418d988257112c3438452824b12145814123890e0332090c6c503621b2208bc2611169044e2d18b40821b00842858cb48203156c2f58b630b0a0f2425840fd889211341e5863a819f1a6c06740f98bb201ea075c4bf0849039634c85eb0ab62c8a071c5f10d7d03861e980e50a41036e26d8c80819f091c26d81a31821033634d84db0899032e24284db16050316008817d1a1902c637c8a468157121c05140a980160e7a051c69d1601028627a84f10f32004c3c640578ed21fbc3cb80570fc9027659b8013012f104c4f840858f76130c3d7408396fe32e4147408183fe19b203ec7d30fbe12fc3f4407b8d061afa03cc0c50fca1fbc25f87d880ef036c033406b8d32005c45288d880cf144c009851480c7004c04240618fc626743f6405d803e006c0ec816d118e0c8202bc417178d015637b8c3e80a718e418f404d8d420b8c372404b81d61982020c635005900fe3a18747098a)) (q (ReplayFast.packedGroup 6 0x1a84119813718ca00d4348855d02aa00843198a0f010b0f74339403380062dcc0fc82e30d42013411981bb0c3208b411a869d0066070409b825f08da0112019c69d00062dcc0fc82e30d42013411986190376062401c8a2302e21d3c084815103b20ee2001c1f905c61a8402682330006042c0dd82850b95000e001808b03f20b8c14a86a1009a08b411982370e56054418a8d5b01460afa001c04d011607e417186a1015e319414a80ad052e08b4119874f002608dc2d68111000604dc019801f03860b3c50783150e0e14a40928084815f022c0fc82e3052a02b414b86a1009a08cc093874f015e063c0a882b70772183c0bf836506e905fe00986ab0586285c17540af811607e41718295015a0a5c350804d045a08cc3a78013014608dc08880030c7a0b3c1ae8025141e0c5403385290a5a02bc1bb8084815f1d3c00985870d3a0212051c2e303f2004c00e801f022204da045c1f905c60a540568297009a1d3c30280a30d4207040fc82e30466022c09b81c30672283a045c6a1038207e417182950466004c2af81030222035c5f885870d3a022a051c0ad0c0a1a840e0829703f20b8c11682330026097c0a88131056e022c04a869d06ca124c164408b80260962026c2e303f2004c02682fd0519013602682e303f21a840098071037e283c04582b50671022e35081f900260b8c0268071037e0fdc0dd808b051e278414b8c9b141e13bc0ba80430e9e1b0438385290a5a028c12f8083186611a404e882f08bd028e009826904e2028c042c6ab010a0b0a045c01303f20b8c0268071037e283c19c804d002609b405781fd011607e41718071037e0fdc50784ef0e9e1a843a286c1038214b437a80a30996027424e828b010b08e412a80848177157434383310b1901c62e58189002209b2026c2e303f2004c034817f009901a66d88110809b05c402681610422283c0bc81f900260b8c1f68c9b066e013c03480710176008219bc6a102e201340e08161141e09dc4fe41d98c1e01b6009806d05d62ce2036c0130e8a1f74261828b0bba0762026c1f905c6004c1f68c9b0e9e0f7c507804d00da0186307804300261d144d1899d0fd6018424b8dbc80c3010c00986ab122a0a5c03088c90c66034c010406d88ca29c4403880d04ba01b419b86550e0d0f7e02183bb89de004c3a2836b1345044614683bb052902ee1ef80bb0222000446443ff8d4207e41718233024e1ff430788ac8137312404d43878c1e1a841c343fb8ba204bc2e743b98dc60ee437443f78d4230021fac36b13390d7e378835f0381041624483368073041401c43df87d60f7c2a443f39892172416d43ab8b9e204c1d58a6d002d0f362248a6f079a0efc2e740bb81760ada1f6c10b05fa18621f3c1b51c850f864fa86a9053e1eca195c9e30655080634d820087b7178c2ad85d11b4e173c5848d9a87af158c64442c78aba0b1a172c6eb05c90f5634c88ea85db1afc470817d13c505be31686eb0bca0bb40b786e31a720aa4345868310ba2a621a7c4610d010bb631686eb129e05bc73c416b8c5a1bac37186e70cea1a2c60a8135080d052615286ef05a60bb433486e302d6035c0a443418dde1a642f5887f112a21741a7834082431a64377812107a71a643778d9087a306bc47d43cb8b9e2c2433943c78ab6044a1e0c4bd089201e21ddc0ad00010e461c884de872f185430d83630032166a1c3cbe517fd0cae04a832b072d0d962d18386866707e416a82fd85fa0a5216bca2f05ad0c6e0f2833285ef10142cf866e825304a42ac8365138221ec4a980c911f504be0c1817d05ee00841d3831b025d06a62ee81a8826b0f1c09a402d8d4200b21dcc1610e0d0e8e17e828c80571bb4350824300550e4e17186a103f218cc0b5807701ae0e4a1cfc7df00261fe21cdc51d0fb1072e27787e71a36072a1ccc5d50ba207b41f2863c820f1a742af8106872f0254224844d069a3baa060c0c107a623ea070c0c101c10b961728912872b028c226844908b600f41a9855f12d5025e2448096834b1a840d2881085cb34cc455416f85ce0b9401086330bca0e5c42a816f07c61a141ca85d2872f179434586830ba20e5613e86b8872712dc63c823282df1794316816f0dc1062e34c818a85bb0b7401d425584aa039a1c8c68303810e3634e82128017167c1a88485080a02a41cf811d00150ba6452803d01d102a62cf8351090a101426c82e901510e2e34e8b2e8713079435943858642199c19242c9859211341c2844e870f04745824385879213ac0578850870703b402780868703119c454437f944a33640d2409b81360a3a1bec103026d080e10187ec85fb02b413642539612174a025c2dd0095018e4bf82fd0bf61d3403187f113621f32031c37d12fa25fc17e85fb0fce3794031825286fb0bf463687ad12f904ae34d812a84a725fc17e869b0ab617ac178858506a60d2c44a825305ae2c440c989e286f70dec074c69d01d10dee218820d841a208a04bc3511b4e1a4404b4379841a18621bbc6850d2211321b6c20b0f410dae238874686d31c5438840978d3a025a1afc71b04dd0d7639885cc82df1b8c0b785ce8673007c00d806683f71d7c278876081b307ec06c433786a20e6c1cf83db06720cdc67a43598f8213c43e1421d8b461394452821c869334e4411412b8d622a9c2f840e98256) (q (ReplayFast.packedGroup 6 0xd020a3c1f10e660a940a341c184a226541058768814f121c06b80a6818f140c06341bd824e00ca0ddc1cd03a1029e34d80a683670f5c1fd41a580221a7a0c8c4950a2d000624a8000831f12542114185892a0eda0bfc4b90e8905de25a874482e339443a2416f899e1d120b5c4d30e89058626b874482af12a43a2409381261d1204cc0990e89027e04f874482ab129c3a2414f89a21d120a6c3a90e89052e26a8744827714243a241398a0a1d12097c4cd0e8904b62648744824f131c3a2411187661d12086c3a50e8904261da874481ff0eb43a240db907a1d1206bc4190e8902fe34d8394816b0b640d240af8d320b02055c25d03ad029e37b81d481471a644b540a1890a0c5a047c68306fd00d62d0803481172224047408782720532042c69d027501fe34d832a80570e4401540798de62042038c1f905a901b634d887880d30bec05a4061891208a202cc69903c1015e20d80aa809f1a644d2404d8d3a0b1a024c185025d010e34d80da805b1bb4016403b829e025201cc6eb038d00ce2598744805312ec3a2401d86c6117402486290c560da200dc09706a2122434e813d14da1812009c7170c5a004c2ad85e30072173c00e86f100360c1c0ab802900760f8c1828a62805318b400e86f100360c3402681570ab6178c2e782f712221b7414e8eb680370074378855b0c5a178c2e780390026366c1fe8305003615d40b080210dc20b9c341891080370074378862d0bc600e46cd83fd0ab6173c009840306760edc17b801b0dc60d7c373826f0d0613bc295817700d20eac2d086c1013a3aec48f8936803b156c31685e30b9e0e8400987450d8200740b780290d061a7404e80790066013c374403385c6017a014c01d009a05bc01c81830c5a178c1eb836b0ab6173c1d080130e8a00a4173802107620f646cd86d105b6104404a8079093621dc55a4029803a00e431685e307ae156c2e7812f005215f42c685a104f500a600e804d005205bc01c862d0bc60f5c2ad85cf025e004c3a2872f060a0ef462482d707c635ac14780370d1a0a5c777804300661aac1fa87ee80670074026802902de0dac009874500f200cc20b89a313520d62026c0390c5a178c1eb855b0b9e04bc00982d30de60c1c01d812d04f60bfa014c36b00521a8479e40298c5a178c00e83d70ab617a40b7804d0052369c04a849307560892014c62d0ab6178c2e7801d02de013401c83d7025e060c00984e700ae1ba4173827d050e008407f88eb07620e9c01480bd05ad015e00e816f002601e4360809d0ab618b42f185cf0742013c3a2404d8d821a7404e804c809f13bc24d404d802601e43a2839b03be2f340ed401d8c5a004c0278059003a1a0c34e86990dd21b8403c82b90de62ff200ec059009e0dac2ad862d0bc6173c01c80130e8a01a42cf801d0076286c15c8417043207ec11d80a0803b156c31685e30b9e004c01c804d182e1634182801d00d2167c75b83bd0e5e168402c804f074205c43a284a501fe015c35088890dd207ac15c8411012a10cc217834702f6029c00b806d017a01842788297093209d43d04057926e0ebc11f404d8ab618b42f185cf002600e4034859f16120164249804f07421d1400f81bd00a606cc4c983050dd205ac3468057079a0f04030804c80d3178c2ad807080b3156c31685e30b9e00e400980590b3e01a4038c58705be15f2034c0590066013c31680130d061a6437080790de616ba02cc55b0c5a178c2e780391612016433981b3182e16242c3869d1d6d01662ad862d0bc6173c584804f00721684007806900761bcc50d899305ba2d7c18586e10cea305c0c38683061e163402c80871d6e10f403f40698c5a156c2f185cf16120e8401c8d9b0dd601a4036c36b00261d145cf80130e8a105c78384c1123e1f0a034c17100261d1411380610982126469587a080c313c437f404f8ab618b42f185cf074200e400984ef07c60ce40338305182e03740ad858d025a1a74026c0130e8a01e439e849b082a086c45387d88073178c18440338bc6025a00dc6f10219005600180391cba124400d80030072397400a80331bd90056001801303f20b8c00a801b00da01a40b880391cba1a841dc860f00e100ce009874500660584108401b800600e472e85810006006c009801505c6007c19981bf141e0ce437a80391cba36bc35485671cc900e600a86a10382000c17181f900261d3c01c806d00d205c402686330042013c5388060809b005435081c100860eec50740398d420704009874500361bcc02640158d4207e41718233024e000c0098015010a000c35081f905c608cc093813702a200e41dc860f07fe29d45ff8e64810b000c6d786a103f20b8c11682330036063c0e181bb141e0a3418a8339038202fa00dc01b003e0b8c0fc801307ee0b3c0df833280e336bc2db85690fe501b62e58071074500e60fc82e300061a841168151046604c4036814b18ca070401c84b707260214033406d9716288c3b740398d4205440e081f905c6000c0098745141e00e4026c89707c100e61c387f6806727d46eb40158216044414a80d7141e183c430400385c607e4350804d0466000c30c8b73037604dc02681f905c61a8411980030c322dcc0dd8a230312005400881910066022c01c8171024e1d3c63281510b120ee4307806d06a20dd2045c1f905c6) (ReplayFast.packedGroup 6 0x23e2015c3af0f99007e07f817f0023096404f8d28800b026404084510a9e1122000c69b09b6017c0008039048e00ac0678c11005a1bb412189df002e181c05b80b300220014242835101d1001604a80050d2a1a444ef86a1040a121c216802f0b162a746a180d880231a6c228834b0aee22240824001800200f400880a7090e1bdc26d8055080a154407980ed118606440c6801f07d604ba01ec001007a004600885f500d900f637b84db0d36121415a40118022035c0288750802300040ae804300222cfc01e805100cb1fe40dc8ac70ffd0146000815d008613ec3648ed90e6a09ec540403d82ba136c34d817f16ba01b405685fd055d004600084db0d36114426d869b16ba273403640018002035c15f81cd0003017c032800109b61a6c24284490686033416582f5002200f422d80a100a22c4c2f8856302f607dc1cc811480a3019426d848500be000414382f4802308040668b1909b605dc27782208003136c34d848508920d0c1a680cd01960b2c69c8823002204ac01e845b00fe09d405c8001034206741fc813900661524028807500e60e744c385a880231a6c2248343069a004458c807e80cb019406b807b04020bd403dc07b090e019404a871700be136c0518ab1010a3a4c2f58b1118960dec1de8d388147025434a868d0d22097c0988119045634f41188bf305d215ec0b3408581ae13ec1f3809480f7019406b871700be0afc06b86950d1a040c2f5828480cb1c5c02f84db0d36037c051848700ae048c05f84491112116c01e857b0b0615cc1a98d43010a04540b9819500f6019417980ed0331028e06f82bf0ea2017c38b82910ab61a6c26d80df0a620754088827d162217ac107822109de05dc05680a3002e16b40ca813f0ba2183c32086c7034e368c0648295072e1ee214ac39705290a4606f8e93052214ca06fc71709b6037c24382b681bf1a6c02f871709b60a8414285eb16220a9c69c82a906a6021406f84508543016426d869b05422c4441182ad01322292142c2851d2502e634d8823017201c215fc751040313ec11041d583aa00cc296844c81bf080426d85450a8214b441182a91a721a6c58c843d16c2029431783a700420b8406f41cd81ae02543a884fb07cd04ae100869b039a04ac1a44287850e074215bc69b089202fc1a9857b06910ad62028b750aa202cc5ae407f9a72312413a8b851045004658c8011016e0a9c64c807e80232c4c0a1801100fd068e34d80d703450ab606b81770102360a150c0d709b61a6c69c827d10ba0f0c59d817e853b1edc4af87b2853737644f9429590060af43d3429198e63a4c15e8a8283a31a6c06b81d10899021e6db8044810305fc56f8176800305e4040808700010a3645e875083a31a6c06b81d503a21122145c7a10ee226b2143c2870f6e302c3dc428789f622dc479873518161e9a142c1e914710a0e0648c7c84fb035c13e8b1902fe05dc1de8d8284fb035c22684510a5a0ef4019427b8bb201b213ac6070d36005c4f1844d016e1afa0d1c6b70d76068c01982ef02ed09be088803284db03fc2ea4259813209541c7817084ab04242b085ce847f05f46ba85b102ae24e211ec1110b6108ee0c186390ba1089e2ad80f7044e16c411d82a108f908ee07b812d047603fc69f8037002d08ee7a58c4b0042036c09d8032844f04440d28c4b044d08e611e873a846f035c34e81eb03e2066a05ec6c51296147a01bc099028602f406d8037021205fa078c60501e20a8c1c24093812605da114cb11006603fc44a4227825a036c112c111027200ca0ddc2a1054602120d5c4f909ee1b0c32681ab13da06ea10bc4f3098203820f3c0ff0065072e156806a832f02640bf413d9212041a082c6a1181100960828025001204f4065810794e20112082c009004a087409e80cb11fe0f4c023c2510ed61d9c5068760804b002409e8047004a0cf458c875103d2390c2778a3902ed00962d1813d039633d4023813d03960e2c08386930aba009408284d906ca065c0d185d90526085c0f38805020a309c0934105808e0d4434e810483cf12f426c891906c9072e02383510d3a1214082c10506ca1d440e58e42820b12f42ec87510d4e0d5a023c2b1082e041400481e7056204f4023873b002a07cc112887c83e7082c3d2404783e621f43b2804708ee0d3a082c00903ce094479d87650ece00542ee8a6b132900262d18009020908960fa87a70bba1a9c25e84c1024a237a0f3c2b10ffa105c43e81f303ea1e5c00a87a8833705c40bb412f880a19d4337819b0b4a079a069c0d3046504b6096812f002d086e37e83fd07ca05041ad42198dfa0c6a0dfc1dd037e19d2108c3fd02721532099c5a10dfa079407788d30265014619a8b2680831a8437986930aba157c05a8041026e014411941c58b4219e414d8671038a06fc148828d01321a4c344890f006907ee2ae8a3483e3157c4e941eb8d3a15741a5858483b705840ed4103812a34f4002802f82060464134802e83c3035c34e8b191925077e166828d065e0a0c19186190f91076e0a5801683b31be418141d78d721adc0a5889483ab00cc77e817e83a32b7c4e78be302ed073624488c081b3354c08a402f81b200bc11740a98ab22f7431140618ab218841b0400b8016018430280968017002c05485f90495071e2c2858d0b461cc20e1c3e90292)))) (q (q (ReplayFast.packedGroup 6 0x282400040238002001437c803b00460a94166872d03f202fc103802704ba2f9c4ff8233021e0c9c08581e30311008e01c803b000200141078029007a0b643508c0d0bf6286c20b86330156223c011403d809200f403240498fd21fac40b8ac6807b0dac014800105f213c457487a5082e28e436486270c4a0a0c47d4039807600140148039159500ee00080050df200a42fd85e5007600f415282cd0e5a07e405f80b1140a081c0248685172e34a45e980d2807b00a418e836b00522ba4075879e80770014014807f159500e601286890d06000437c82a5059a1cb40138099013e097446180fb03b20c9c0f181da8053000438b83e90002001438b85f50b4230dc34c86f903ca00a429f8ac0804b000437c80248053000437c85f504fe0f145b2402780020a940ef402583ae17f446181db113d00362d88326800b001438b800d004a00041f486ef05b21a8405a86e304ee04040e185ac804b0014000871707d2003409083d3097a1a6415880290e8e00942138cd2804b001400689090e2e00043778a0b10fd003600287170d3200041e983e9001a00a409086c1013a0dac25e8025004d00a600086ef0e660b4c0a34027884a0202012c23900020fa4377887f02920a5c18040238fd21f4c6bb8762801b00044cf86a10dde0b64371816d00021bbc12d82d9011e267c35086e307d616ac4188ab900ee0344034822d18c20c9414085d5077e2252002c7510e4a1d3400680a50046035c0a78b0b012e009c002802515d201ba012c0a50046009c04b800105f204fc01281e9137622f436280a70ef100160a780d70d3237ac00288a4804f053c00080c3162222541a980ff01c9008e04b8c270fda00f467687d6801b008c02f80a5012e00e4031800d113600a4013400d8046018c01c809700be029400680748073025c01187ed0ece09440528adb0fae00ec19640298d32000439681f9017e026404f88a51bd6076c0ab815502ea05e4010817106ce07ea011c09700c611b401189090089009e00082a50e5a07e405f80990e6222942d6818a804700a404b806300be0294011806b141a1fac01387d0804701ec02f802903d204fc04b806300020be401c80b70a6625f40d583f115a6008c74b879c80f7017c014809700c601ec000406b8b46000412d82a5059a1cb40fc80bf13fe0cfc23e8617031201ac098809113fa303a03dc1e9041e0be44d787eb0fa2258452784150ab213f445684ff15760f42014c06300be0294613807b1596003603d855b0002096c00685a305e204740ed80c4801b17ac000869903ae156c00680cf1622076c0b0814b02b2047475b83550176173c6d281ed07d6325c01440cf80022254155831904da03fc577827302c9018e031805f014a025c01e814f019e07440f488a3029e035c34c8b1b02ed033e0a7800103c21cb2066c34b167500f601e84f300c6390a01ec063012e1dc451c403b8186226c01e803b0c1e26ba065c55b047e04440d24063814a1a6404b80010bd6156c0318351038e17443078a7f1472035c0a78228818b072c58840c38ab617ac000811300c50296052874c817f00041668bb6814b02fc0f4892d014902fe04b8949141a017c04b80bf0f421554468845712f902fe613807b80020a94166872d03f2281412b8bb70306012403d40b984a21d9205bc00104b60a94166872d03f227fc04c8bb7067e0c8423e8017039206240a5864b01f21db203dc09f013205c406d80210be2005c2b085cf07d601ea056c2510eb9029e1f881aa814b025c3a3403d8d36053c01e40a3821200a2050c26f02ee027c010403d80020a9405080e3007a036a050c001054a1afc0718197021204442e28c490b622eda04bc00107d21c5a042c3e90001020643e87d480ff1794008807f029603fc00f8c4b01b501fe05281f91a72050c147829301b60b840be8021002e04440b0819680e71f6c3ff841500e501f64a987ea80f7052c0f340758fda257c3fd4073837221f2036c60f05ee030a02cc09f027605da02ac0c907a1014604c801680870294010403d8132050a000c0010e4900b606d819a80031cfc000802c8057205c56787ea800300ac47f87170d3601640008351007a17ac2ad823b0076056c08981c70d9a20c436a837d0086014434a837b00fa122439d82970589014602c803b0d9a08241ea404383f236c4119403d8e2e00ac1728001004a23fc3a680e70e7100ee2ad80c513c60142000c741005600041d782b0800300ac00088ff0e2e1a6c3e1803d0bd6010c04a803b07ae1afc307829704c9010e2ad805905ca1a6c02889e3008603142d686cd02bd01462f5820c8087156c2f582b10d36278c271817d034a05640a9834b030900f6000802b05ca1fb401cca77137500ae39f802d0e2e00f42fa88ff00b2010c0158da7012e092c34586930aba157c1c689e3043a1ad40c9826906ba0a4c15c8beb03fa22dc117877e8057010c01e800111fe1c5c02884f100aa00ac2ad85f50d9228e401c81b50572183c14b82a71a720aa45d88421146616841ae405586d613c402a8955005501564d987c680a3010c00087f10f860dac50e40438e2e00f42fa88ff0d36053c109403d80021c5c3a887050a62016401e82bd051a0a2a01ec7a10f4a1e9c30989af0d8a053c27781a280731a6c36486c50572183c176402f82e20ce42e5402d91fe) (ReplayFast.packedGroup 6 0x156c16681f9106a05f400785ed02de0d4c07f8135079d003e028846a800f00143a88091011a1b12002c00511fe003c0038005036e08e2007c00511fe005c00280071212001411c82350de60b640478013002a07941248329010202cc0188035001e2a840b14017800a23fc003800504720b643798013002a08d4128890903ca092414b80810062003c0398765128a1d8a007c1e50de601e40258c1500cd001e0038005121223fc00786fd03ca08e411a87170432000416680d4801f1bf40f280050472045c1c480f704f20c442d08716800f0dac00288ff0472083c1288717000e1d843b584f5001e00743ad400f800a003c4af80b8801f13d4002825100e624242d081e50ab6178c6d380ad098a02f2003c005121208e447f871704a21c9410780070036003c00b802f0051003e00d80070d3a16840f2855b0bc615f40f58587001e0d4c138845b023a025401a8ba5030e022c6948253003d00a61b5808d003a0192013c36b1bb21e7400ec0c70039007e2f18d290ce50016002805e802302143cf8bad0ead00160028013002a23e2005c20b04c61e82002c005003e002c01488b10e7d002e00f800500221c5c011800b0e7e2f343a1401f8ea2001400f8b690e81007e01180110e2e00ac002801f00220b4438b813301de167c37e826b004e2f6462f82970bb20c9c17b81e303a6281404d811f068a1622013c00b0dfa0be401384fb0bc6240c17b401f8b3e007c005836f0dfa1d0c62f85d900da28e2015c73d0416008a014c06916d20192002c0050e49009e3ba81290fa9005e18f8068800b1d4400280110e2e23e400b8029024e035c34e86a3028a1964277802702ee033401640298016049c06b80870d3a009c2af865901fa046c118822306f1005e09380d700b21a74021855b0bc634a4351825505b5003e2d081f0800b008c0088717000a003c005820b0f5600ac017400f8016003c37e812701ae1a7402c80330042077401485b10c0a005c3518659004e099c1948323037634fc2a1852f06a60f3c0a6802c804f1a7412040178dfa00cc09380d700b200840ee8029004e0b340fc86fd0d3a181400b840306a606fc1598450802f34fc00b817500e100ce09380d707fa04e40a080330c0a043410d402b8dfa049c00580d70d3a02742f182250056121c4b18057089a04ec387845a805736dc10583730f39001600881270e2e002c0158005005e0c7a002c1e504321bf469f81c50c0a03d41088004805f082c189402b8b42086409380d70d3a156c00f802b0069007e2f1803c803332943a1400d801a01ba008c7250ea200bc03a801915d21c5c01c87470022257c3a5401180ea004404a8b310369004634e83db0c1e18c436286c709de13cc15c80a1003e004462280a307e500e603d8716805f1d4400c8ae90e8e1c5c17c873d005e00e4094874a8073257c3be402f8bc600bc06b8049003e032c0b58016805f13cc2f1855b113a1b140da82b90c1e17a40d9811f009a108462482a3051d006602a87170b421a7400c80690fe21ef4105829f122e20743d584bd0982176411b80d703e207ac5d8817102fe0f8c033807701ba020c777401980aa01d409f87170c8a011400c808d00c2025c01c803a8033011402a80750e2e082c03d805f00ea168409f869d041e07e401c8e8f053a006415c8917103a12f426085d9046e07c40f5802e807307e42d0869d0ab6178c2be809f0b0e00e40f881eb06a61a3408e8d29002e3724045407b89da0a6c30783da808b0dac38b801b00890186046895300f500660ff807d0fd61f0c3d986c7115a0324030829f0152006202ac1e50e2e168402a8069011a0dac4a986c500f6183c2ad85e30ce6369c1f7806501260dc204fc5a10d3a178c47581f10129015602f871700aa041c003c1f9059a096c2d0869d01e207c40f5809504e2116c6308eef0b0a001c1a9803480ab083c0f282f90b421a7410587a10f56235c02a87a50ab6178c2be81f103d60d4c5a08095006a37240458d290795015643d895300aa251a021c0d7024e0164008822500850276093804880ff01fc54a40018002070204cc0010db5005600080148007000400140978002087a049c0010511024600081ee810700040414031800200c2046c0011bdd02260008088810b00046e94081800236aa03fc00114d101ee00087fc80eb0004381407380021da2037c0010fb101ae00087ee80d30004402406580021f2a031c0010fed013e00087a88083049c02780a1021203fc0c18040809f035c0de404981ae0044024823d02fd012600f80111a7e24e4147817d1892005c084816b02fd007e0b785e7003d01066248886807b1bf4694866f0ce20ff45b34039807219ba01dc0010f761ea45ad8299135a23cc12682bb035a093c39181ce80732c242e7402b8276024a014c0f50009009e37e825d01ee121c0cf821107060082012c1af15d5004604c8a2d0021008e000874e801b082c3cf400585460032000c005010a0002002c74900522424602400180be0014011802b007a000437c86990bea009c01280290076048401c87ff03722b3a01dc005004600ac01e80010df21a642fa8027004a00a401d82d907a6013c0208895079202bc0c78848805700f400086f90d3217d4013802b004900f634c80010df200a443f8c8102d2225201dc07300732ba404689ae804f)) (q (ReplayFast.packedGroup 4 0x23ea001c8f90012001c00988fd0e2e309c001875080270ac43a8800911f2001c44881a90e4a185436284ef0572035c020874a802306a409f87250c2a1b1406484ef0572035c0938041024a1f1c1ba81af072d000e0c08002801f098407b82270bde2e3409682a3006d0036002800b84160262003c02300be001c09e87470012003415880070982082c4fa89150d56176414b800b0d4205445f388c880171c5c00881f3078e002a006c005000e011c08380078046017c003800d001e0b64350825d002a07e464d805313ae04dc41884e8801f001c565400d8e8e1d44006836b00b60be40078a0d000a022410180e0801f0dac02d82f9042e283400287170406390c362860f001d00360028751000e283444d4009800a1d32003c05f04c2001400382b10d420b643b68009002a07e43238d5b13ae09c441880210ac21ba41d885cf0bb2003438b874318be0852006c561012a01fa004c00d00d6013c0fa84f1082e1a045ab855500ca018c1c0800900dd0036002801300160db40048ced0019004e10587a3048a1e82003c747000e005c1b5826b0e2e00143a8820f027e016c17c8019042e004c30781e90a76003c0d88743098a030200cc0090031005e38b8751041e016c00b8009007d005e1058026802714ec36280c904061eb40128396801f) (q (ReplayFast.packedGroup 2 0x8e40038005041600043d5805d03022a0a007c00304a2242411c8007000a0ac400980110ed6005c007805d1d25005e008800916de0e7a008c0030472004c4848009041e001c38b861500221b1a009c2b1063e002e00180090472001c0028615001625f428185011212083c17c820b00020174363879d004a) (ReplayFast.packedGroup 1 0x8c00088ff11621cfc000c023000608e40038001000a1d440c08014800b0024613800e8003000c005800d1212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2303457 : (runProg 6 (evenMask 217) (s2303457,get4 s2303457 0) p2303457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h51 h52 h58 h59 h60 h61 h64 h90 h107 h125 h188
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2303457 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z4163,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1261 121),Z2049,Z2797⟩,⟨Z575,Z1459,(R u60 Z2240 60),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z791 u72 72),(R (R Z1612 u64 64) u160 160),(R u43 Z2399 43),(R Z3312 u124 124)⟩,⟨Z1043,Z1835,Z2582,Z4046⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1365,(R u121 Z2109 121),(R u51 Z2818 51)⟩,⟨Z625,Z1509,Z2304,(R u121 Z3038 121)⟩,⟨(R (R Z895 u66 66) u90 90),Z1634,(R (R Z2458 u64 64) u176 176),Z3505⟩,⟨(R u70 Z1102 70),Z1852,Z2686,Z4082⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),Z1381,Z2160,(R Z2857 u115 115)⟩,⟨(R u7 Z694 7),Z1544,Z2332,Z3211⟩,⟨(R (R (R Z973 u18 18) u52 52) u148 148),Z1720,Z2478,(R u2 Z3915 2)⟩,⟨(R u71 Z1153 71),(R u70 Z1941 70),Z2730,Z4104⟩⟩,⟨⟨(R (R (R Z553 u4 4) u10 10) u140 140),Z1418,(R (R (R u43 Z2194 43) u59 59) u171 171),Z2897⟩,⟨Z739,Z1572,Z2371,(R Z3258 u125 125)⟩,⟨Z996,(R u51 Z1752 51),(R u121 Z2531 121),Z4024⟩,⟨Z1202,(R u71 Z1997 71),Z2764,Z4135⟩⟩⟩,⟨⟨⟨Z187,(R (R (R u26 (R (R Z1293 u10 10) u18 18) 26) u58 58) u154 154),(R Z2060 u72 72),Z2803⟩,⟨Z579,Z1466,Z2264,(R u121 Z2934 121)⟩,⟨(R u65 Z828 65),Z1617,Z2412,Z3318⟩,⟨(R Z1053 u69 69),Z1839,Z2590,Z4065⟩⟩,⟨⟨(R u65 Z403 65),Z1369,(R (R (R (R Z2141 u10 10) u34 34) u58 58) u170 170),(R u51 Z2823 51)⟩,⟨(R u70 Z661 70),Z1517,Z2311,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u51 Z905 51),Z1638,Z2464,Z3670⟩,⟨(R u7 Z1116 7),Z1883,(R (R Z2695 u115 115) u124 124),Z4088⟩⟩,⟨⟨(R (R Z495 u3 3) u9 9),(R u26 Z1386 26),Z2164,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u7 Z706 7),Z1555,Z2357,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z981,Z1725,Z2483,(R u2 Z3925 2)⟩,⟨Z1163,(R u70 Z1949 70),Z2739,Z4109⟩⟩,⟨⟨Z559,(R (R Z1427 u90 90) u124 124),(R u43 Z2225 43),Z2902⟩,⟨Z768,Z1578,Z2378,(R Z3263 u125 125)⟩,⟨Z1000,(R (R (R Z1796 u67 67) u107 107) u115 115),(R (R (R (R Z2563 u18 18) u52 52) u58 58) u178 178),Z4030⟩,⟨(R Z1212 u72 72),(R u71 Z2003 71),Z2783,Z4140⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1339,Z2064,(R u51 Z2807 51)⟩,⟨Z609,(R Z1478 u125 125),(R (R Z2273 u107 107) u124 124),(R u121 Z2942 121)⟩,⟨(R u65 Z835 65),Z1622,Z2424,Z3385⟩,⟨(R u70 Z1086 70),Z1843,(R u51 Z2607 51),Z4070⟩⟩,⟨⟨(R u65 Z411 65),Z1373,Z2150,Z2836⟩,⟨(R u70 Z670 70),(R Z1529 u90 90),Z2320,Z3198⟩,⟨Z926,(R u65 Z1675 65),Z2469,Z3854⟩,⟨(R u7 Z1130 7),Z1890,Z2704,Z4093⟩⟩,⟨⟨Z512,(R u60 (R u26 Z1391 26) 60),Z2168,Z2887⟩,⟨(R u71 Z721 71),Z1563,Z2361,Z3244⟩,⟨Z986,Z1733,Z2487,(R u2 Z3937 2)⟩,⟨(R (R Z1189 u8 8) u22 22),(R u7 Z1967 7),(R Z2748 u125 125),Z4115⟩⟩,⟨⟨Z563,(R (R Z1450 u61 61) u157 157),(R u60 (R u43 Z2229 43) 60),Z2907⟩,⟨Z777,Z1583,(R u43 Z2383 43),Z3298⟩,⟨Z1004,(R (R (R Z1820 u34 34) u52 52) u164 164),Z2568,Z4035⟩,⟨Z1216,Z2028,Z2787,Z4146⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1350,(R u121 Z2096 121),(R u51 Z2813 51)⟩,⟨Z616,(R u26 Z1482 26),Z2280,(R u121 Z2977 121)⟩,⟨Z875,Z1628,Z2435,Z3425⟩,⟨(R u70 Z1095 70),Z1848,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),Z4076⟩⟩,⟨⟨Z451,(R u26 Z1377 26),Z2156,Z2847⟩,⟨(R u70 Z677 70),Z1534,(R Z2327 u125 125),(R Z3206 u125 125)⟩,⟨(R (R Z948 u67 67) u115 115),(R u65 Z1682 65),Z2473,(R u2 Z3905 2)⟩,⟨(R u71 Z1146 71),(R Z1901 u69 69),(R (R Z2724 u61 61) u181 181),Z4098⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u60 Z1395 60),(R u43 Z2185 43),Z2892⟩,⟨(R u71 Z729 71),Z1567,Z2366,Z3254⟩,⟨Z992,(R Z1743 u66 66),(R u57 (R u51 Z2499 51) 57),Z4019⟩,⟨Z1194,(R u71 Z1988 71),Z2753,Z4121⟩⟩,⟨⟨Z567,(R (R Z1454 u61 61) u157 157),(R u60 Z2235 60),Z2911⟩,⟨(R Z786 u72 72),Z1587,Z2392,Z3305⟩,⟨Z1035,Z1830,Z2578,Z4040⟩,⟨(R u121 Z1255 121),Z2042,Z2792,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1263 u90 90),Z2051,Z2800⟩,⟨Z576,Z1460,(R u60 Z2242 60),(R u121 Z2930 121)⟩,⟨(R u65 Z821 65),(R (R Z1613 u64 64) u160 160),(R u43 Z2401 43),(R Z3313 u124 124)⟩,⟨Z1045,Z1836,Z2583,Z4047⟩⟩,⟨⟨(R u65 Z396 65),Z1366,(R Z2112 u107 107),(R u51 Z2819 51)⟩,⟨(R Z627 u69 69),Z1510,Z2306,(R (R (R Z3050 u107 107) u115 115) u124 124)⟩,⟨(R (R Z896 u66 66) u90 90),Z1635,(R (R Z2460 u64 64) u176 176),Z3545⟩,⟨(R u70 Z1103 70),(R (R (R Z1874 u5 5) u33 33) u38 38),Z2689,Z4083⟩⟩,⟨⟨Z474,(R u60 Z1382 60),Z2161,(R Z2858 u115 115)⟩,⟨(R u7 Z695 7),Z1547,Z2335,Z3231⟩,⟨(R (R (R (R Z975 u4 4) u18 18) u52 52) u148 148),Z1721,Z2479,(R u2 Z3917 2)⟩,⟨(R u71 Z1155 71),(R u70 Z1944 70),Z2732,Z4105⟩⟩,⟨⟨Z554,(R (R Z1423 u90 90) u124 124),(R (R (R u43 Z2195 43) u59 59) u171 171),Z2898⟩,⟨Z758,Z1573,Z2372,(R Z3259 u125 125)⟩,⟨Z997,(R u51 (R u43 Z1754 43) 51),(R u121 Z2532 121),Z4025⟩,⟨Z1204,(R u71 Z1999 71),Z2780,Z4136⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R u26 (R (R Z1294 u10 10) u18 18) 26) u58 58) u154 154),(R Z2061 u72 72),Z2804⟩,⟨Z580,Z1468,Z2267,(R u121 Z2936 121)⟩,⟨(R u65 Z830 65),Z1618,Z2416,Z3328⟩,⟨(R Z1054 u69 69),Z1840,Z2591,Z4066⟩⟩,⟨⟨(R u65 Z405 65),Z1370,(R (R (R (R Z2143 u10 10) u34 34) u58 58) u170 170),(R u51 Z2824 51)⟩,⟨(R u70 Z664 70),Z1522,Z2313,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u51 Z907 51),Z1639,Z2466,Z3689⟩,⟨(R u7 Z1118 7),Z1884,(R (R Z2697 u115 115) u124 124),Z4089⟩⟩,⟨⟨Z501,(R u26 Z1387 26),Z2165,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z714 71),Z1558,Z2358,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z982,Z1727,Z2484,(R u2 Z3929 2)⟩,⟨Z1181,(R u70 Z1950 70),Z2742,Z4111⟩⟩,⟨⟨Z560,Z1428,(R u60 (R u43 Z2226 43) 60),Z2903⟩,⟨Z771,Z1579,Z2379,Z3292⟩,⟨Z1001,(R (R (R Z1797 u67 67) u107 107) u115 115),(R (R (R (R (R Z2565 u18 18) u34 34) u52 52) u58 58) u178 178),Z4031⟩,⟨(R Z1213 u72 72),(R u71 Z2004 71),Z2784,Z4142⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1344 u59 59) u155 155),(R u57 (R u43 Z2067 43) 57),Z2808⟩,⟨Z610,(R Z1479 u125 125),(R (R Z2274 u107 107) u124 124),(R u121 Z2943 121)⟩,⟨(R u65 Z837 65),Z1623,(R Z2430 u107 107),Z3386⟩,⟨(R u70 Z1089 70),Z1845,(R u51 Z2610 51),Z4072⟩⟩,⟨⟨(R u65 Z412 65),Z1374,Z2152,Z2840⟩,⟨(R u70 Z673 70),(R Z1530 u90 90),(R Z2323 u125 125),Z3199⟩,⟨Z929,(R u65 Z1676 65),Z2470,Z3866⟩,⟨(R u71 Z1139 71),Z1892,Z2707,Z4094⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1392,Z2169,Z2888⟩,⟨(R u71 Z723 71),Z1564,Z2362,Z3245⟩,⟨Z987,Z1736,Z2488,Z4015⟩,⟨Z1190,(R u7 Z1968 7),(R Z2750 u125 125),Z4116⟩⟩,⟨⟨Z564,(R (R Z1451 u61 61) u157 157),(R u43 Z2230 43),Z2908⟩,⟨Z778,Z1584,Z2385,Z3299⟩,⟨Z1031,(R (R (R (R Z1823 u4 4) u34 34) u52 52) u164 164),Z2570,Z4036⟩,⟨(R u57 (R u26 Z1220 26) 57),(R (R Z2033 u8 8) u38 38),Z2788,Z4148⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1353,(R u121 Z2098 121),Z2814⟩,⟨Z618,Z1485,(R (R Z2297 u61 61) u173 173),(R u121 Z2978 121)⟩,⟨Z878,Z1629,Z2437,Z3443⟩,⟨(R u70 Z1097 70),Z1849,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z4077⟩⟩,⟨⟨Z454,(R u26 Z1378 26),Z2157,(R Z2853 u115 115)⟩,⟨(R u70 Z679 70),Z1535,(R Z2328 u125 125),(R Z3207 u125 125)⟩,⟨(R (R Z949 u67 67) u115 115),(R u65 Z1684 65),Z2475,(R u2 Z3909 2)⟩,⟨(R u71 Z1148 71),(R u70 Z1935 70),(R (R Z2725 u61 61) u181 181),Z4100⟩⟩,⟨⟨Z527,Z1406,(R u43 Z2188 43),Z2893⟩,⟨(R u71 Z730 71),Z1569,Z2367,Z3255⟩,⟨Z993,(R Z1744 u66 66),(R u121 Z2519 121),Z4020⟩,⟨Z1196,(R u71 Z1991 71),Z2754,Z4122⟩⟩,⟨⟨Z569,Z1455,Z2236,(R u57 Z2926 57)⟩,⟨(R Z787 u72 72),Z1590,(R u43 Z2394 43),Z3306⟩,⟨Z1037,Z1832,Z2579,Z4041⟩,⟨(R u121 Z1257 121),Z2043,Z2793,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4167,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R u26 (R Z1291 u18 18) 26) u58 58) u154 154),Z2054,Z2801⟩,⟨Z577,Z1462,Z2260,(R u121 Z2932 121)⟩,⟨(R u65 Z824 65),Z1615,Z2410,(R Z3315 u124 124)⟩,⟨Z1048,Z1837,Z2588,Z4063⟩⟩,⟨⟨(R u65 Z399 65),Z1367,(R (R (R Z2138 u34 34) u58 58) u170 170),Z2820⟩,⟨(R Z628 u69 69),Z1511,Z2307,Z3178⟩,⟨(R (R Z897 u66 66) u90 90),Z1636,(R (R Z2461 u64 64) u176 176),Z3606⟩,⟨Z1105,Z1880,Z2692,Z4085⟩⟩,⟨⟨(R u43 Z481 43),(R u60 Z1384 60),Z2162,Z2859⟩,⟨(R u7 Z697 7),Z1549,Z2341,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R (R (R Z977 u4 4) u18 18) u52 52) u148 148),Z1722,Z2480,(R u2 Z3921 2)⟩,⟨(R u71 Z1156 71),(R u70 Z1946 70),Z2736,Z4106⟩⟩,⟨⟨Z556,(R (R Z1424 u90 90) u124 124),Z2223,Z2899⟩,⟨(R (R Z760 u8 8) u14 14),Z1575,Z2374,(R Z3260 u125 125)⟩,⟨Z998,(R u51 (R u43 Z1763 43) 51),(R Z2537 u115 115),Z4027⟩,⟨Z1207,(R u71 Z2000 71),Z2781,Z4138⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R u26 (R (R Z1295 u10 10) u18 18) 26) u58 58) u154 154),(R Z2062 u72 72),Z2805⟩,⟨(R (R (R Z602 u5 5) u9 9) u14 14),(R Z1476 u125 125),(R (R Z2270 u107 107) u124 124),(R u121 Z2937 121)⟩,⟨(R u65 Z832 65),Z1620,Z2418,Z3382⟩,⟨(R Z1055 u69 69),Z1841,Z2592,Z4068⟩⟩,⟨⟨(R u65 Z408 65),Z1371,Z2145,Z2834⟩,⟨(R u70 Z667 70),Z1523,Z2315,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z919 u3 3) u17 17),(R u65 Z1670 65),Z2467,Z3756⟩,⟨(R u7 Z1120 7),Z1886,(R (R Z2698 u115 115) u124 124),Z4090⟩⟩,⟨⟨Z503,(R u60 (R u26 Z1388 26) 60),Z2166,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z717 71),Z1561,Z2359,Z3242⟩,⟨Z983,Z1730,Z2485,(R u2 Z3931 2)⟩,⟨(R (R Z1184 u8 8) u22 22),(R u70 Z1951 70),Z2745,Z4112⟩⟩,⟨⟨Z561,Z1430,(R u43 Z2227 43),Z2904⟩,⟨Z772,Z1581,Z2381,Z3293⟩,⟨Z1002,(R (R (R Z1798 u67 67) u107 107) u115 115),(R (R (R (R Z2566 u18 18) u34 34) u58 58) u178 178),Z4033⟩,⟨(R Z1214 u72 72),Z2005,Z2785,Z4143⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z1345 u59 59) u155 155),(R u57 Z2070 57),(R u51 Z2811 51)⟩,⟨Z612,(R Z1480 u125 125),Z2276,(R u121 Z2944 121)⟩,⟨Z840,Z1626,(R Z2433 u107 107),Z3388⟩,⟨(R u70 Z1091 70),Z1846,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),Z4073⟩⟩,⟨⟨Z417,Z1375,Z2154,Z2841⟩,⟨(R u70 Z674 70),(R Z1532 u90 90),(R Z2325 u125 125),Z3200⟩,⟨Z935,(R u65 Z1679 65),Z2471,Z3868⟩,⟨(R u71 Z1142 71),Z1895,(R (R Z2721 u61 61) u181 181),Z4095⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R u60 Z1393 60),(R u43 Z2177 43),Z2890⟩,⟨(R u71 Z726 71),Z1565,Z2363,Z3246⟩,⟨Z988,(R Z1741 u66 66),(R u57 (R u51 Z2490 51) 57),Z4017⟩,⟨Z1191,(R u7 Z1976 7),(R Z2751 u125 125),Z4118⟩⟩,⟨⟨Z565,(R (R Z1452 u61 61) u157 157),(R u60 (R u43 Z2231 43) 60),Z2909⟩,⟨Z781,Z1585,(R u43 Z2388 43),Z3300⟩,⟨Z1032,(R (R (R (R Z1825 u4 4) u34 34) u52 52) u164 164),Z2571,Z4037⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2038,Z2790,Z4149⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1354,(R u121 Z2100 121),Z2815⟩,⟨Z619,(R u26 Z1488 26),(R (R Z2299 u61 61) u173 173),(R u121 Z2980 121)⟩,⟨Z884,Z1632,Z2444,Z3469⟩,⟨(R u70 Z1099 70),Z1850,(R (R (R u51 Z2620 51) u59 59) u179 179),Z4078⟩⟩,⟨⟨Z460,(R u60 (R u26 Z1379 26) 60),Z2158,(R Z2854 u115 115)⟩,⟨Z682,Z1538,Z2329,(R Z3208 u125 125)⟩,⟨(R (R Z950 u67 67) u115 115),(R u65 Z1685 65),Z2476,(R u2 Z3911 2)⟩,⟨(R u71 Z1150 71),(R u70 Z1938 70),(R (R Z2726 u61 61) u181 181),Z4101⟩⟩,⟨⟨(R (R Z550 u10 10) u140 140),Z1407,(R (R (R u43 Z2191 43) u59 59) u171 171),Z2894⟩,⟨(R u71 Z732 71),Z1570,Z2368,Z3256⟩,⟨Z994,(R Z1745 u66 66),(R u121 Z2522 121),Z4021⟩,⟨Z1198,(R u71 Z1993 71),Z2755,Z4132⟩⟩,⟨⟨Z572,Z1456,(R u60 Z2237 60),(R u57 Z2927 57)⟩,⟨(R Z789 u72 72),(R (R Z1609 u64 64) u160 160),Z2396,Z3310⟩,⟨Z1039,Z1833,Z2580,Z4043⟩,⟨(R u121 Z1258 121),Z2045,Z2794,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R u26 (R Z1292 u10 10) 26) u58 58) u154 154),(R Z2059 u72 72),Z2802⟩,⟨Z578,Z1465,Z2262,(R u121 Z2933 121)⟩,⟨(R u65 Z826 65),Z1616,Z2411,(R Z3316 u124 124)⟩,⟨(R Z1051 u69 69),Z1838,Z2589,Z4064⟩⟩,⟨⟨(R u65 Z402 65),Z1368,(R (R (R Z2140 u10 10) u58 58) u170 170),Z2821⟩,⟨(R Z632 u69 69),Z1516,Z2309,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z898,Z1637,Z2463,Z3610⟩,⟨Z1110,Z1881,(R (R Z2694 u115 115) u124 124),Z4086⟩⟩,⟨⟨(R u43 Z484 43),(R u60 Z1385 60),Z2163,Z2875⟩,⟨(R u7 Z703 7),Z1550,Z2356,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z979,Z1724,Z2482,(R u2 Z3923 2)⟩,⟨Z1158,(R u70 Z1947 70),Z2738,Z4108⟩⟩,⟨⟨Z557,(R (R Z1425 u90 90) u124 124),(R u43 Z2224 43),Z2900⟩,⟨(R (R Z763 u8 8) u14 14),Z1576,Z2376,(R Z3261 u125 125)⟩,⟨Z999,Z1773,(R (R (R (R Z2562 u34 34) u52 52) u58 58) u178 178),Z4028⟩,⟨(R Z1210 u72 72),(R u71 Z2002 71),Z2782,Z4139⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1322,(R Z2063 u72 72),Z2806⟩,⟨Z607,(R Z1477 u125 125),(R (R Z2272 u107 107) u124 124),(R u121 Z2938 121)⟩,⟨(R u65 Z834 65),Z1621,Z2422,Z3384⟩,⟨(R Z1056 u69 69),Z1842,Z2593,Z4069⟩⟩,⟨⟨(R u65 Z409 65),Z1372,Z2148,Z2835⟩,⟨(R u70 Z668 70),(R Z1528 u90 90),Z2317,Z3196⟩,⟨Z925,(R u65 Z1673 65),Z2468,Z3823⟩,⟨(R u7 Z1127 7),Z1889,(R Z2699 u124 124),Z4091⟩⟩,⟨⟨Z506,(R u60 (R u26 Z1390 26) 60),Z2167,Z2886⟩,⟨(R u71 Z720 71),Z1562,Z2360,Z3243⟩,⟨Z984,Z1731,Z2486,(R u2 Z3935 2)⟩,⟨(R (R Z1186 u8 8) u22 22),Z1952,(R Z2747 u125 125),Z4114⟩⟩,⟨⟨Z562,Z1433,(R u43 Z2228 43),Z2906⟩,⟨Z775,Z1582,Z2382,Z3294⟩,⟨Z1003,Z1799,(R (R (R (R (R Z2567 u18 18) u34 34) u52 52) u58 58) u178 178),Z4034⟩,⟨(R Z1215 u72 72),Z2011,Z2786,Z4145⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1346 u59 59) u155 155),(R u57 (R u43 Z2076 43) 57),(R u51 Z2812 51)⟩,⟨Z613,Z1481,Z2278,(R (R u121 Z2945 121) u125 125)⟩,⟨Z872,Z1627,(R Z2434 u107 107),Z3390⟩,⟨(R u70 Z1093 70),Z1847,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),Z4075⟩⟩,⟨⟨Z448,(R u26 Z1376 26),Z2155,Z2846⟩,⟨(R u70 Z676 70),(R Z1533 u90 90),(R Z2326 u125 125),(R Z3205 u125 125)⟩,⟨(R (R Z947 u67 67) u115 115),(R u65 Z1681 65),Z2472,(R u2 Z3903 2)⟩,⟨(R u71 Z1144 71),(R Z1900 u69 69),(R (R Z2722 u61 61) u181 181),Z4097⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u60 Z1394 60),(R u43 Z2181 43),Z2891⟩,⟨(R u71 Z727 71),Z1566,Z2365,Z3247⟩,⟨Z990,(R Z1742 u66 66),(R u57 Z2493 57),Z4018⟩,⟨Z1193,(R u7 Z1978 7),(R Z2752 u125 125),Z4119⟩⟩,⟨⟨Z566,(R (R Z1453 u61 61) u157 157),(R u60 (R u43 Z2233 43) 60),Z2910⟩,⟨Z784,Z1586,Z2390,Z3304⟩,⟨Z1034,Z1828,Z2573,Z4039⟩,⟨(R u57 Z1229 57),Z2040,Z2791,Z4151⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1357,(R u121 Z2107 121),(R u51 Z2817 51)⟩,⟨Z622,(R u26 Z1494 26),Z2303,(R (R Z2998 u90 90) u124 124)⟩,⟨(R (R Z892 u66 66) u90 90),Z1633,(R (R Z2456 u64 64) u176 176),Z3472⟩,⟨(R u70 Z1100 70),Z1851,Z2685,Z4079⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1380,Z2159,(R Z2855 u115 115)⟩,⟨Z686,Z1541,Z2330,(R Z3209 u125 125)⟩,⟨Z951,Z1687,Z2477,(R u2 Z3913 2)⟩,⟨(R u71 Z1152 71),(R u70 Z1940 70),Z2729,Z4102⟩⟩,⟨⟨(R (R (R Z551 u4 4) u10 10) u140 140),Z1409,(R (R (R u43 Z2193 43) u59 59) u171 171),Z2896⟩,⟨Z735,Z1571,Z2369,Z3257⟩,⟨Z995,Z1746,(R u121 Z2523 121),Z4023⟩,⟨Z1200,(R u71 Z1994 71),Z2758,Z4133⟩⟩,⟨⟨Z574,Z1457,(R u60 Z2239 60),(R u57 Z2928 57)⟩,⟨(R Z790 u72 72),(R (R Z1610 u64 64) u160 160),Z2398,(R Z3311 u124 124)⟩,⟨Z1041,Z1834,Z2581,Z4044⟩,⟨(R u121 Z1260 121),Z2048,Z2796,Z4161⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2303457 ok2303457)
