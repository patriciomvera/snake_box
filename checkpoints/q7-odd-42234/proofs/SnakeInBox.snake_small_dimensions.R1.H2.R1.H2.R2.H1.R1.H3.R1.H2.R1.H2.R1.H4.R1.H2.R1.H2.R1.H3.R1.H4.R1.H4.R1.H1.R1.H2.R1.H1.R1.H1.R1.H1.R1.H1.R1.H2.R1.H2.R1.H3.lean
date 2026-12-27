import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2457789 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227927) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 92369177608216) (lf 15235113123) (lf 15235113123)) (lf 12685090993) (lf 121510263619740)) (node (node (lf 647199) (lf 3162439) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 125358956118106) (lf 58827831877675) (lf 58827831877675)) (lf 15638143175) (lf 13134568226422339960868)) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1450153) (lf 14027448519) (lf 13355938164705535475754)) (node (node (lf 4093878299) (lf 1089656) (lf 4093878299) (lf 4093878299)) (lf 12416622745) (lf 1540282755446259734) (lf 811059))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 117659019165736) (lf 99517413499043) (lf 99517413499043)) (lf 6644359235) (lf 105784551419033653416149022)) (node (node (lf 401425) (lf 3391829) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 15301853284) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175256455500821782594) (lf 61029942616103)) (node (node (lf 711652314142883974) (lf 3506553) (lf 711652314142883974) (lf 711652314142883974)) (lf 837768498751226002) (lf 1728595) (lf 1941613)) (node (node (lf 14832607389) (lf 14227767303) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 9076798001593970114710) (lf 206716307046456))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 128654940913716) (lf 6912532515) (lf 6912532515)) (lf 11953868503918561476612) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 1679437) (lf 9076870068535266394310)) (node (node (lf 84122774184073) (lf 3506559) (lf 84122774184073) (lf 84122774184073)) (lf 101716973625493) (lf 14430134467) (lf 15906676909)) (node (node (lf 14966595743) (lf 1015815) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 122610379350219) (lf 3252619))) (node (node (node (lf 630813) (lf 3309881) (lf 630813) (lf 630813)) (node (lf 89464347826474012186542088) (lf 14227865684) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12027664488512300269574) (lf 15772442787)) (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 14832771277) (lf 128108608659625)) (node (node (lf 87421711769747) (lf 12483338298) (lf 87421711769747) (lf 87421711769747)) (lf 1396146674166186006) (lf 119311307415701) (lf 16040911023)) (node (node (lf 725166411895472272) (lf 14630469649) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341807) (lf 68725718605909) (lf 3244301)))) (node (node (node (node (lf 548871) (lf 3162395) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 117657945423896) (lf 55528088969251) (lf 55528088969251)) (lf 1548449) (lf 69825498701915)) (node (node (lf 1433745) (lf 3162443) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 14630748250) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15638143173) (lf 130307497681061)) (node (node (lf 1677910035) (lf 3359091) (lf 1677910035) (lf 1677910035)) (lf 3557187619) (lf 14966972619) (lf 130307900334283)) (node (node (lf 4093878293) (lf 1089662) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 135804250415303) (lf 2023635))) (node (node (node (lf 73733) (lf 3211559) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 126455112319016) (lf 125906229469349) (lf 125906229469349)) (lf 14161584323) (lf 122610177982622)) (node (node (lf 1450129) (lf 3539285) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 15436071014) (lf 1417261) (lf 1417261)) (lf 129206509478091) (lf 13208364209916567371846)) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (lf 33538661834773) (lf 5704933395) (lf 68726792478797)) (node (node (lf 2214846487) (lf 14630469639) (lf 2214846487) (lf 2214846487)) (lf 103916399648939) (lf 14564368537) (lf 208915598639164))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (lf 15369543875) (lf 6913024035)) (node (node (lf 14161191059) (lf 3440993) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486564) (lf 7315497035) (lf 9076870068535266164902)) (node (node (lf 88520954912905) (lf 1089543) (lf 88520954912905) (lf 88520954912905)) (lf 828761849185206420) (lf 1744981) (lf 61030076833871)) (node (node (lf 12819095703) (lf 10200743953) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 122610245001371) (lf 3350935))) (node (node (node (lf 1679505) (lf 3522875) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 14228062292) (lf 101716168335525) (lf 101716168335525)) (lf 15503777987) (lf 57731139264549)) (node (node (lf 83418980840616371454885892) (lf 3178857) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226791) (lf 8707854109071898132676) (lf 1908965)) (node (node (lf 120407060603027) (lf 14362386518) (lf 120407060603027) (lf 120407060603027)) (lf 3825639465) (lf 990910679573217428) (lf 1958125)) (node (node (lf 6644080675) (lf 15301640209) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 68725987057749) (lf 3162383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 126454038577176) (lf 55528894308389) (lf 55528894308389)) (lf 855787295642878112) (lf 69825498701903)) (node (node (lf 1695879) (lf 3178833) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 15704342624) (lf 129204361732267) (lf 129204361732267)) (lf 1044949476048404616) (lf 1062977070778040516)) (node (node (lf 5838675991) (lf 3506547) (lf 5838675991) (lf 5838675991)) (lf 417811) (lf 16040845519) (lf 131407411765419)) (node (node (lf 10537361557) (lf 10200743943) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 122609976533143) (lf 1728691))) (node (node (node (lf 1122437) (lf 3424553) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 11275321384) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15235342531) (lf 1585320401457348688)) (node (node (lf 1812111379) (lf 3490135) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 1015928) (lf 4094042157) (lf 4094042157)) (lf 120410416439491) (lf 13208364209366475784230)) (node (node (lf 31338296188951) (lf 3473789) (lf 31338296188951) (lf 31338296188951)) (lf 93089501971846011145191444) (lf 6107586627) (lf 13429720636300764741676)) (node (node (lf 4228112411) (lf 15301640199) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 52233044189211) (lf 210015244632126))) (node (node (node (lf 11342651529) (lf 3522869) (lf 11342651529) (lf 11342651529)) (node (lf 1035920284480454790) (lf 125356808634426) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14295867589) (lf 15504023779)) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 6241755205) (lf 57731273498665)) (node (node (lf 7969714099905612644488) (lf 1187973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228325415) (lf 1531274456545771588) (lf 69826438291535)) (node (node (lf 1318945) (lf 12080021521) (lf 1318945) (lf 1318945)) (lf 12685107381) (lf 999920078253801626) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 3162431) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 14362083414) (lf 97318121808009) (lf 97318121808009)) (lf 127008023044291) (lf 59930430971973)) (node (node (lf 99516339626131) (lf 3391851) (lf 99516339626131) (lf 99516339626131)) (lf 1369121227842879504) (lf 7449747535) (lf 1925227)) (node (node (lf 120409073901723) (lf 1089632) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 1761367) (lf 1958097)) (node (node (lf 11208532131) (lf 15704342545) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 68725718556749) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3391779) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 10201579544) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 5570601027) (lf 69825364451407)) (node (node (lf 927837191354318982) (lf 3227987) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 126459138850916) (lf 102816082649251) (lf 102816082649251)) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 87421443301523) (lf 3408249) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 14027448525) (lf 8781713157805590528170)) (node (node (lf 12684894365) (lf 12080021511) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 8191327264458147414166) (lf 25233924200))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 119858847760436) (lf 2751782947) (lf 2751782947)) (lf 46734412128323) (lf 1585320401323032608)) (node (node (lf 3422740499) (lf 3490139) (lf 3422740499) (lf 3422740499)) (lf 7315365933) (lf 981897982156300482) (lf 131407143526567)) (node (node (lf 10330428896601853558792) (lf 3383707) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464594523139899412) (lf 14698586323) (lf 15906726061)) (node (node (lf 6375858207) (lf 15704342535) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 12765570287955624935450) (lf 3187075))) (node (node (node (lf 630801) (lf 3473719) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 12483264570) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172895966150788) (lf 15772475619)) (node (node (lf 46731190509587) (lf 3457381) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 13758980293) (lf 1621361843598311464)) (node (node (lf 7969822190145161560200) (lf 11275378728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3422871575) (lf 1531274456545656852) (lf 16040943847)) (node (node (lf 10625756950164884652048) (lf 14227767313) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103916399665309) (lf 53332555817045) (lf 3211529))) (node (node (node (lf 253959) (lf 3178821) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 14362280022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14564253893) (lf 13134568226422340206660)) (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (lf 1450159) (lf 6375989319) (lf 59930565173291)) (node (node (lf 981886983952629915) (lf 15436128358) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279119897) (lf 52232641372183) (lf 1941681)) (node (node (lf 11476983971) (lf 1015825) (lf 11476983971) (lf 11476983971)) (lf 12819308721) (lf 121510733455517) (lf 3195157))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 98966247473176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548473) (lf 1826911)) (node (node (lf 647215) (lf 3211591) (lf 647215) (lf 647215)) (node (lf 58827026554915) (lf 126458467762266) (lf 58827026554915) (lf 58827026554915)) (lf 15637995657) (lf 128108474425541)) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1466419) (lf 14966989007) (lf 13355938164705535279146)) (node (node (lf 6241361947) (lf 1015813) (lf 6241361947) (lf 6241361947)) (lf 101716973658265) (lf 119311441748167) (lf 679987))) (node (node (node (lf 1597603) (lf 3195173) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 119858042454056) (lf 125906229436579) (lf 125906229436579)) (lf 5570650179) (lf 122610245099727)) (node (node (lf 663569) (lf 3424597) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 128658296356966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175328513094859710530) (lf 61029808365639)) (node (node (lf 963853893275631750) (lf 3539321) (lf 963853893275631750) (lf 963853893275631750)) (lf 1482805) (lf 5839167571) (lf 68726792478821)) (node (node (lf 8117414157133615939732) (lf 14228185172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559987) (lf 14564384981) (lf 68726792364093))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 12080578612) (lf 6912598055) (lf 6912598055)) (lf 11953940561512599404548) (lf 6778806307)) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 5436448843) (lf 9076870068535266394278)) (node (node (lf 119307280507029) (lf 3539327) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 14430134419) (lf 1067481769849749676)) (node (node (lf 10671579287) (lf 1106044) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 122610379350171) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3359035) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582280) (lf 125358553464916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12027736546106338197510) (lf 8634112179769926238370)) (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 14832738501) (lf 1908967)) (node (node (lf 102815008792731) (lf 14227767301) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973103722518) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 1335331) (lf 14630920282) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 68725718605901) (lf 3260685)))) (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 119856968712216) (lf 55528894275619) (lf 55528894275619)) (lf 1515697) (lf 53332690001999)) (node (node (lf 1695889) (lf 3195211) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 14630764634) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15637979273) (lf 125909316706469)) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 16040714443) (lf 130307900137643)) (node (node (lf 6241361941) (lf 1187847) (lf 6241361941) (lf 6241361941)) (lf 34638710399019) (lf 135804250415255) (lf 2023603))) (node (node (node (lf 172037) (lf 3227943) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 128654135607336) (lf 125906229502117) (lf 125906229502117)) (lf 15235326147) (lf 122610177917086)) (node (node (lf 1712273) (lf 3359063) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 15704457322) (lf 3020251173) (lf 3020251173)) (lf 120410282221763) (lf 13208364209916567371814)) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (lf 29140480991253) (lf 6107619411) (lf 68726792478765)) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 119311374647448) (lf 1711436585126035516))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (lf 117111747289283) (lf 7181459523)) (node (node (lf 10403111059) (lf 3490145) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 5436448837) (lf 9076870067985174806694)) (node (node (lf 119307817394325) (lf 139269) (lf 119307817394325) (lf 119307817394325)) (lf 846776247694688404) (lf 51132995625029) (lf 61030076833839)) (node (node (lf 14966579351) (lf 10201735192) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 120410684874907) (lf 3416479))) (node (node (node (lf 1417373) (lf 3178813) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 14228095060) (lf 92919941079177) (lf 92919941079177)) (lf 14430101703) (lf 59930162520133)) (node (node (lf 86321931657363) (lf 3211625) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 1695823) (lf 15638241449)) (node (node (lf 120409073885339) (lf 14630469637) (lf 120409073885339) (lf 120409073885339)) (lf 3825639449) (lf 972894631594852500) (lf 16040960209)) (node (node (lf 2886000675) (lf 15302008932) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 53332555767837) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 128653061865496) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 69825498701855)) (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 983136) (lf 102815948431523) (lf 102815948431523)) (lf 1044953874094915720) (lf 1062977070778040484)) (node (node (lf 5838659603) (lf 3539315) (lf 5838659603) (lf 5838659603)) (lf 3959840803) (lf 8781650092566125297862) (lf 129207851638955)) (node (node (lf 12684861595) (lf 10201653272) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 135804653068439) (lf 135255098540210))) (node (node (node (lf 1220741) (lf 3457321) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 102266661453876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15235375299) (lf 1585320401457348640)) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 1032312) (lf 7315267629) (lf 7315267629)) (lf 129206509461699) (lf 128108608643271)) (node (node (lf 18143619751945) (lf 3506557) (lf 18143619751945) (lf 18143619751945)) (lf 11363464596172608782372) (lf 6107586579) (lf 13429788191944845393964)) (node (node (lf 6375596059) (lf 15301927012) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 51133398278171) (lf 210015244501054))) (node (node (node (lf 6198790635083801870468) (lf 3359031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 126456320278586) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15369609413) (lf 15772459235)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 7315497029) (lf 66527500754985)) (node (node (lf 7969822190145161576596) (lf 10200743941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228325399) (lf 1531274456545771540) (lf 69826438291503)) (node (node (lf 53328528793625) (lf 12080783412) (lf 53328528793625) (lf 53328528793625)) (lf 12685107373) (lf 990912328639266970) (lf 3547567))) (node (node (node (lf 253969) (lf 3309887) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 125358687682646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023109831) (lf 59930430971941)) (node (node (lf 117108525670547) (lf 3441003) (lf 117108525670547) (lf 117108525670547)) (lf 11879702701) (lf 5302214727) (lf 61030211084387)) (node (node (lf 120409073868947) (lf 15301640197) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 52232641470535) (lf 1958065)) (node (node (lf 11476967587) (lf 15704662122) (lf 11476967587) (lf 11476967587)) (lf 12819325087) (lf 68725718556701) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3424547) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 98967321215016) (lf 95119098552483) (lf 95119098552483)) (lf 6644342851) (lf 69825364451359)) (node (node (lf 1187857) (lf 3277139) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 58829979623499) (lf 1062977070777794724)) (node (node (lf 118207768879251) (lf 3424633) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 14027448525) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 12080701492) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 9076798002144061571222) (lf 206716307046456))) (node (node (node (lf 73735) (lf 3244331) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 12080382004) (lf 56627600613411) (lf 56627600613411)) (lf 55530505150531) (lf 1859683)) (node (node (lf 5570224147) (lf 3178845) (lf 5570224147) (lf 5570224147)) (lf 11611234469) (lf 1053955576194228418) (lf 135805726941351)) (node (node (lf 10330428900450345598984) (lf 3408255) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608667668) (lf 14295916739) (lf 130307900350669)) (node (node (lf 10805829787) (lf 15704580202) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 12765561280206010400794) (lf 3195139))) (node (node (node (lf 237573) (lf 3506487) (lf 237573) (lf 237573)) (node (lf 57728185999397) (lf 12483280954) (lf 57728185999397) (lf 57728185999397)) (lf 1630279) (lf 15504007363)) (node (node (lf 46732801122323) (lf 3506533) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 14832738507) (lf 1621361843598295080)) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (lf 4228177943) (lf 119311307530389) (lf 16040943823)) (node (node (lf 10805829789) (lf 14228267092) (lf 10805829789) (lf 10805829789)) (lf 12685058221) (lf 53332555817037) (lf 3227913))) (node (node (node (lf 385031) (lf 3195205) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 14362312790) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15637995717) (lf 13134568226422340206628)) (node (node (lf 117110136316053) (lf 3342701) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 7449731143) (lf 61030076801099)) (node (node (lf 1286173) (lf 15704342533) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 1540282755446358086) (lf 1908913)) (node (node (lf 12013854883) (lf 1187964) (lf 12013854883) (lf 12013854883)) (lf 1564857) (lf 121510666338508) (lf 3227925))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 102264782405656) (lf 1351717) (lf 1351717)) (lf 12685025441) (lf 53332690034775)) (node (node (lf 9961593105864873607174) (lf 3227975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 128657491050586) (lf 58827831894059) (lf 58827831894059)) (lf 14564335813) (lf 128108474425509)) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 434227) (lf 16040730831) (lf 13355929156955920744490)) (node (node (lf 2214830101) (lf 1089660) (lf 2214830101) (lf 2214830101)) (lf 12416524441) (lf 122610110881991) (lf 203416228479026))) (node (node (node (lf 873787397950718084) (lf 3227941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 11275075624) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 1187977) (lf 3473749) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 15436021862) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113813212455107) (lf 61029808365607)) (node (node (lf 963857191877664902) (lf 3187075) (lf 963857191877664902) (lf 963857191877664902)) (lf 31339638579221) (lf 6107603027) (lf 59930565189709)) (node (node (lf 1302559) (lf 14362001415) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 119311441764505) (lf 208915598770268))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 12080611380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13758931139) (lf 7181492323)) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 5167996997) (lf 8781695141208057757862)) (node (node (lf 88520954929289) (lf 57349) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163571364) (lf 14698569923) (lf 1957999)) (node (node (lf 12819095707) (lf 1032199) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 121510733373595) (lf 3285391))) (node (node (node (lf 1286289) (lf 3391803) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678565896) (lf 126458065109076) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13893165251) (lf 1876069)) (node (node (lf 83417800140907063963435012) (lf 3457383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226795) (lf 15906480325) (lf 15638257833)) (node (node (lf 120407194837147) (lf 14228168788) (lf 120407194837147) (lf 120407194837147)) (lf 1396149972701069334) (lf 990910679573217476) (lf 131407411994799)) (node (node (lf 2617548835) (lf 786449) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 68725718605853) (lf 3293453)))) (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 10201333784) (lf 29140078370853) (lf 29140078370853)) (lf 1515681) (lf 69825498701911)) (node (node (lf 1302663) (lf 3293515) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 15301640288) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1044953874766020804) (lf 128108474179749)) (node (node (lf 2080579607) (lf 3424627) (lf 2080579607) (lf 2080579607)) (lf 483379) (lf 14966972615) (lf 131407411962059)) (node (node (lf 6241624093) (lf 1105937) (lf 6241624093) (lf 6241624093)) (lf 34638710399003) (lf 118211661586583) (lf 1859795))) (node (node (node (lf 303109) (lf 3375401) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 11275272232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624729795) (lf 122609909481630)) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 15704490090) (lf 4094009387) (lf 4094009387)) (lf 129206375243971) (lf 13208337187768711561254)) (node (node (lf 31337759301653) (lf 3416479) (lf 31337759301653) (lf 31337759301653)) (lf 33538930286613) (lf 5839151171) (lf 68726792429645)) (node (node (lf 6375612447) (lf 786439) (lf 6375612447) (lf 6375612447)) (lf 105015911276715) (lf 1794139) (lf 69826438225983))) (node (node (node (lf 9739988966106397196292) (lf 3473717) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338427555) (lf 119859250413626) (lf 127005338427555) (lf 127005338427555)) (lf 125907840311491) (lf 7181459491)) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 6241787981) (lf 1908841)) (node (node (lf 119307280490633) (lf 1187845) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163456660) (lf 51132995624981) (lf 69826438324303)) (node (node (lf 14966841503) (lf 11274616849) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 999920078253867210) (lf 3449251))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 14228111444) (lf 128104984289447) (lf 128104984289447)) (lf 15503843527) (lf 59930162520101)) (node (node (lf 99516071190675) (lf 3228009) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 5436465223) (lf 15638241449)) (node (node (lf 102815008776339) (lf 14630821978) (lf 102815008776339) (lf 102815008776339)) (lf 8120639541) (lf 990909030104334484) (lf 1958121)) (node (node (lf 6644129827) (lf 15435874321) (lf 6644129827) (lf 6644129827)) (lf 8523341855) (lf 68725987057741) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 10201530392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 69825364451415)) (node (node (lf 1695903) (lf 3342673) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 1015904) (lf 129204227498147) (lf 129204227498147)) (lf 1044953874766020744) (lf 8707908163813707907236)) (node (node (lf 5838725143) (lf 3252619) (lf 5838725143) (lf 5838725143)) (lf 3959840787) (lf 1712209) (lf 1071986469458690250)) (node (node (lf 14832345243) (lf 11274616839) (lf 14832345243) (lf 14832345243)) (lf 34638576115755) (lf 135804116066455) (lf 16577781975))) (node (node (node (lf 1351813) (lf 3522857) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 116560312827956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8338874188302428700867) (lf 12986944728738600452128)) (node (node (lf 5570207763) (lf 3391835) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 1032316) (lf 4094009381) (lf 4094009381)) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 31338296188949) (lf 3539325) (lf 31338296188949) (lf 31338296188949)) (lf 11363464596172608782356) (lf 102157552558725185994768402) (lf 15906726117)) (node (node (lf 4228112407) (lf 15435874311) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 12765570287955625001034) (lf 1720444884026638398))) (node (node (node (lf 237585) (lf 3408183) (lf 237585) (lf 237585)) (node (lf 1035923583015338118) (lf 128655343566906) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15369674949) (lf 15369789635)) (node (node (lf 29138736029715) (lf 3391845) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 7315628109) (lf 66527500738601)) (node (node (lf 7969822186296669536392) (lf 10201636888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228276263) (lf 1531270608053633044) (lf 13503516619794991923246)) (node (node (lf 53328528777241) (lf 12482723857) (lf 53328528777241) (lf 53328528777241)) (lf 12685107357) (lf 999919527894007962) (lf 3383707))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 126458199326806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486466157489704943750) (lf 57731139018789)) (node (node (lf 117110136283283) (lf 3457387) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 6375989323) (lf 61030211084331)) (node (node (lf 837756402579759250) (lf 15301910628) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 52232641470487) (lf 1941737)) (node (node (lf 12013838499) (lf 983057) (lf 12013838499) (lf 12013838499)) (lf 105015844126878) (lf 105180088500219139439820828) (lf 3522835)))) (node (node (node (node (lf 1597575) (lf 3457315) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 102265856147496) (lf 99517145063587) (lf 99517145063587)) (lf 5033746499) (lf 69825364418639)) (node (node (lf 139273) (lf 3342675) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 15301804132) (lf 129205167055019) (lf 129205167055019)) (lf 58829979639883) (lf 1892455)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 1712335) (lf 1062978719843958954)) (node (node (lf 12684861589) (lf 12482723847) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 9076770979996205891734) (lf 25233924152))) (node (node (node (lf 188423) (lf 3260715) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 125356405981236) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 6913040483)) (node (node (lf 3422773267) (lf 3277149) (lf 3422773267) (lf 3422773267)) (lf 12684992683) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 10330428900450345582600) (lf 3441023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 99517816152213) (lf 14295916691) (lf 130307900350637)) (node (node (lf 10805829783) (lf 983047) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 12765570287405265141786) (lf 3219847))) (node (node (node (lf 368645) (lf 3522871) (lf 368645) (lf 368645)) (node (lf 89462576903014139050622984) (lf 117661971955796) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 15504007331)) (node (node (lf 29139004497941) (lf 3539301) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 15906480331) (lf 15638257893)) (node (node (lf 10404224882845128286226) (lf 12080685108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396149973103820838) (lf 117112149942421) (lf 16040943791)) (node (node (lf 10805829785) (lf 14362001425) (lf 10805829785) (lf 10805829785)) (lf 12685058205) (lf 68725987057755) (lf 3178765))) (node (node (node (lf 647175) (lf 3227973) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 14362329174) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14564335815) (lf 13134550210374361710628)) (node (node (lf 117110136348821) (lf 3162479) (lf 117110136348821) (lf 117110136348821)) (lf 11879686313) (lf 7449862223) (lf 61030076801067)) (node (node (lf 2214830107) (lf 15704563818) (lf 2214830107) (lf 2214830107)) (lf 11511308765289616048152) (lf 1540282755446358038) (lf 1071986469257216176)) (node (node (lf 15235080355) (lf 1032209) (lf 15235080355) (lf 15235080355)) (lf 1564849) (lf 121510666338460) (lf 3277077))))) (node (node (node (node (node (lf 286727) (lf 3490073) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 116558433779736) (lf 29139809902627) (lf 29139809902627)) (lf 1548465) (lf 53332690034767)) (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 14630715482) (lf 58827831861283) (lf 58827831861283)) (lf 14027366537) (lf 130307497681093)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 13893198023) (lf 13355938164155175485482)) (node (node (lf 4093911069) (lf 1032197) (lf 4093911069) (lf 4093911069)) (lf 101716906541208) (lf 135804653084887) (lf 2023651))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 125355600674856) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 122610177982670)) (node (node (lf 1319057) (lf 3490133) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 15436054630) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 963857191810515078) (lf 3219847) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661834789) (lf 5704933443) (lf 59930565189677)) (node (node (lf 2214846491) (lf 14362402902) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 14564384921) (lf 208915598770236))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 12080627764) (lf 96218610196643) (lf 96218610196643)) (lf 14295802051) (lf 6913024067)) (node (node (lf 12013707411) (lf 3408225) (lf 12013707411) (lf 12013707411)) (lf 15906349229) (lf 6241755211) (lf 9076843046387410583718)) (node (node (lf 119307817394327) (lf 1105925) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571348) (lf 14698569875) (lf 69826438324327)) (node (node (lf 14966579355) (lf 1106046) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 122610245066907) (lf 3326211))) (node (node (node (lf 1417361) (lf 3440955) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 128657088397396) (lf 97318121824421) (lf 97318121824421)) (lf 14430036163) (lf 59930430972003)) (node (node (lf 83418980732527781374738436) (lf 3539303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 15906611405) (lf 15638257833)) (node (node (lf 102814874558611) (lf 14362001413) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 8117540287063797563540) (lf 1076488969238724782)) (node (node (lf 2885984291) (lf 1187936) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 53332555767885) (lf 3326221)))) (node (node (node (node (lf 548899) (lf 3277083) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 125354526933016) (lf 55528357437477) (lf 55528357437477)) (lf 1450145) (lf 53332690001951)) (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 15435874400) (lf 102816082665643) (lf 102816082665643)) (lf 972891882010476680) (lf 130307497435301)) (node (node (lf 47830836387863) (lf 3473779) (lf 47830836387863) (lf 47830836387863)) (lf 417827) (lf 16040714439) (lf 131407411962027)) (node (node (lf 10805813403) (lf 1187975) (lf 10805813403) (lf 10805813403)) (lf 33539064487979) (lf 135804653068487) (lf 1859763))) (node (node (node (lf 565253) (lf 3408169) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 11275305000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14161600707) (lf 53332690051105)) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 15704506474) (lf 7315234859) (lf 7315234859)) (lf 129207314784459) (lf 13208364209916567142438)) (node (node (lf 18143619768329) (lf 3441021) (lf 18143619768329) (lf 18143619768329)) (lf 33538661720085) (lf 5839151123) (lf 68726792429613)) (node (node (lf 2080595991) (lf 1106016) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 52233044189259) (lf 210015244632158))) (node (node (node (lf 9740061023700435124228) (lf 3506485) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783718705347707014) (lf 12483035194) (lf 783718705347707014) (lf 783718705347707014)) (lf 125908377182403) (lf 106993846205060452603936802)) (node (node (lf 14161207443) (lf 3260771) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 7315529805) (lf 66527500755045)) (node (node (lf 6789122479188201341064) (lf 1089553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228325427) (lf 46734814781461) (lf 69826438324271)) (node (node (lf 8191210140627843104918) (lf 11275477032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658900734477227884572) (lf 999920078253867162) (lf 3482023))) (node (node (node (lf 1679533) (lf 3309885) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 119861129461846) (lf 128105521160359) (lf 128105521160359)) (lf 15503909063) (lf 55531981545509)) (node (node (lf 117108257235091) (lf 3359083) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 6376005711) (lf 1908905)) (node (node (lf 120407194820755) (lf 786437) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 990910679573102740) (lf 16040927409)) (node (node (lf 87650737709102135901454371) (lf 15436226662) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11732696719070832476190) (lf 68725987057693) (lf 3260687)))) (node (node (node (node (lf 1597573) (lf 3359011) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 10201563160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 52232909938719)) (node (node (lf 1695919) (lf 3162451) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 1032288) (lf 129205167038635) (lf 129205167038635)) (lf 1044953874766004360) (lf 1044961022799544484)) (node (node (lf 84023517438318590189256710) (lf 3375481) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550840499) (lf 1513254010252525584) (lf 1071986469458690218)) (node (node (lf 10805813397) (lf 11275395112) (lf 10805813397) (lf 10805813397)) (lf 34638576115739) (lf 9076798002144061571270) (lf 16577773782))) (node (node (node (lf 1613957) (lf 3162411) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 1585320401457250336)) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 129207314768067) (lf 131407143526599)) (node (node (lf 10330428900450345598996) (lf 3359103) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363446580124630417428) (lf 14430150867) (lf 15906726093)) (node (node (lf 6375596055) (lf 15436144742) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 12765570287955625000986) (lf 3162371))) (node (node (node (lf 368657) (lf 3424567) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 12483231802) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 15369789603)) (node (node (lf 46730922074131) (lf 3424613) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 14027432139) (lf 1621353597059760168)) (node (node (lf 7969822190145161576584) (lf 11274616837) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228276247) (lf 12544200348022960848916) (lf 13503584176538449985582)) (node (node (lf 10625473221738958618640) (lf 12483436602) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665325) (lf 1810525) (lf 3178761))) (node (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 128657222615126) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14027382981) (lf 59930162274341)) (node (node (lf 99516339658901) (lf 3178861) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 7449731147) (lf 59930565173323)) (node (node (lf 981871590655615122) (lf 15435874309) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 47834326425623) (lf 1941713)) (node (node (lf 15235063971) (lf 1187960) (lf 15235063971) (lf 15235063971)) (lf 1564861) (lf 121510733455565) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3522851) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 116559507521576) (lf 125905424130211) (lf 125905424130211)) (lf 5570617411) (lf 69825364418591)) (node (node (lf 270353) (lf 3375445) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 15301836900) (lf 129205167022243) (lf 129205167022243)) (lf 58829979607107) (lf 57731273482279)) (node (node (lf 118208171532435) (lf 3473785) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 1712333) (lf 1071985919098699946)) (node (node (lf 14832345237) (lf 12483354682) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 9076798002144061472918) (lf 206716307046456))) (node (node (node (lf 319495) (lf 3309867) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 126455917625396) (lf 6912548903) (lf 6912548903)) (lf 55531042086981) (lf 7181475939)) (node (node (lf 5570256915) (lf 3342685) (lf 5570256915) (lf 5570256915)) (lf 15906218155) (lf 1053962173398212802) (lf 135805189808295)) (node (node (lf 88520954929301) (lf 3473791) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447573) (lf 14698602707) (lf 15906676941)) (node (node (lf 12819112095) (lf 1106040) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 122610379350227) (lf 3227907))) (node (node (node (lf 368669) (lf 3211577) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582308) (lf 119860995244116) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687948871) (lf 15772442819)) (node (node (lf 46731190542357) (lf 3359079) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 14027432133) (lf 15638257893)) (node (node (lf 10404368998033204142098) (lf 12482723845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973103820822) (lf 121510599237781) (lf 16040911055)) (node (node (lf 10805813401) (lf 14362484822) (lf 10805813401) (lf 10805813401)) (lf 1564735) (lf 53332555816989) (lf 3195149))) (node (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 14630518874) (lf 1400875) (lf 1400875)) (lf 14027382921) (lf 13134568224772871192612)) (node (node (lf 6641530511650192507012) (lf 3211631) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450157) (lf 14027448523) (lf 13355938164705535475786)) (node (node (lf 1946378261) (lf 983045) (lf 1946378261) (lf 1946378261)) (lf 12416622761) (lf 1540278906820018198) (lf 811091)) (node (node (lf 12013887651) (lf 1187966) (lf 12013887651) (lf 12013887651)) (lf 1564833) (lf 121510666272924) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p2457789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d725dbc4550d212ed6560884a97672b044514bb18c7a1aa25d7c63d0d592eb630687b297572e2c4174ba98ca22e9e23786c090571b34367882a974b1ebc5d1c39311892e861748098973f1f344644aed95da24da5cec6110c6e13c627887ae973721ac1e74b99925a21225c5c92d11a900060008b8a972f04f45cac921172723344034b8b97160dcc4bf4b8b805600a409e88070fa224845c54b4196821ec25c8c7470d612e3e3e6891a901324944044b8d8f6613f43d84b8b8f3a25fa5c4c08502be1fac405c927101500060888000894b129421a4b878c0e1eca5c2c57b09f61eba5c0c02f00562e025c1c45700e12e06291855496e71f3c4194b358c4612d42ea482d88961592198c5e90ab100060008967066204c45c089770f2a25fc1ef81d102b6041c4a6894706ae2dcc4ab882d166a1f5436686d5126e25cc328846f0d821d143b0875f0132261c0e786030f5d2e06098833112fe2d6c4ab835716e725fc016802b16e60f7c0e8837f130e0f944af83d116ff0c042084b7d8f522dee48c8b79925a24aa5bbc393108d0006000897e96eb14dc2ce4b6d8f962382000c967066204c40d7810700012d9630487b296ab180c2cd40018002255c5aa879512ee2d6e3698b3496ab00044ab882d0faa24dc59a86cd0da61b544bb89730ca211bc360874516c92cd6016802916332cc4130483d96b620ca416c94d128e00bc016802b005220b444f82610d9a1b4c36a897712e619442378b330d82258c3b0875f0aaa149404c852112d618942d0400180b6000441e879512ee261c59a830d02ba202c3de87eb1297252c4a2879d122e1f5449b87b30f6213f458c483d805e00ac59a83030f021e0c182830d12b6257c41e897706fe0f445aa89630aaa2db44504b55928e009c1a28347043a03d40128471166520f61bf83d1107a25cc1148344907b1b3c41e4b3586ba2cae5aa8852866304441984b198ea60212428c7d310a10cc61988967166a04c4083835906b625fc4ab8b190f2a2cac4bb4b198d9a255c11b894d128e2cac4bb846f0d8e2ccc364863b0f1a258c3a2875f0ec2168404c89870c0618943da896b127a2c643e6890c96571b3411b802d00561b3c4b9830116562dce4ad8b71866e2dbe4248b6d8f962dae48c879c91b324644968849066d0cc659a8131035e041c1ac835b066225fa453c7d1114d229646c89071149213e45388cd109d2d7e49688a08663259c4ab8237005a00ac198879512ee1f044b983010dd61e7c48c87cb10920cdc4ad8b2b86fe08a413a4607922e0e4e49c89368663259c4ab8237005a00ac198895f07262cac4bb879f0f8224644b987cb10920cdc4ad837f07a2181a1c9c23716bd0cc64b38957046e00b4015833107262cac4bb879f122e24643ea87cb10c621241cc8337077a256c1bf87c11057181c4b947c18c7a20f2303c947004e08a41a2878f06360c6434b844900490e4e37789568663259c4ab823700ba252c001894505a60e4c198895b06fe181c04287eb0fda1ef43e0883910560a2c1228645107a25cc11486eb16d30c0413a4b678d522d665908916907b00bc016867d0f8b2c143cf4607965a0b4c11b805d00b6252c0018001126e2cac4bb8b590f7220440ec860702be203c3e2883d05161d245b2c7b1130d181e30387b3130d2d8e2ee87a896c30c0413d4b5f965625dc017802d0f3e24643e588d50dda25cc5aec63d0cf92d6602e805b00060004404883702be2d641454b5b920e247a5acc7490c8a237c48486a908b62ccc58c8962966b044459a4b57926e2d563ea8b53922e1e7259fc91510552cd659a8967046e25fc3698b3f12ed2cd60888b3496a30e645a7c7d510c52d361838b4b805a00ac19b4b4988de2cca598cb3110652d1e22d8b32968b115424b4b35820e04c411b823f12ee259c595c795005e00b40158b3508de246459987cb12c6228446a85550efe19f45954b4388be15ec27e86a89683247449e4b3f8d9a1e5436a89730ca22cf623786c696771fb459cc91511092cde3228784966b1e7c4bf4b338a6e168c2ce4b318f9e2cbe48f879e965b1f5448b879e965725cc32886df0d8d0cc6016802b06622ca63cf8b0396062122593c0850fd21ee442082f0964b240441e4b23860e0f0c1994b219272237a58fc63d0cf52c7622b856106960f7458dc3db00e12c662928784962f22244928878962b1a5c34984e50e8201c2589c29f0e3d2c463af8098961f1d6438f4b0d8c7e1c8c37f48ef927223ba585c16b02e605c4585802505260a6403884a701312c2e0b58171095612c4038828f01312c2625b829f00492c1e2be811114192c1646a8b03925a246242cc8591603241c4724aff8482090c563cac700212bf6069855295f7034c19b4af982e6173a57bc3f307692bd63e788d895e704441af4af1847e0d72577c8ab15db1f5444f4ad98022084c56c4aeb863a0c7c0124ae98e2e1c7c16384dd00e12b9e3f58ae580c61ef43ef4ae38f6e0042570c65f096e1c7256fc71f15bb197c330802495b7004456cc0630f6e24943ee4ad786ba2b5648b8ad39272214a568c7e9124a2242567c7c911292b3618b83d107692b2e1f287b0959311bc2cb4ac7810a1eec49387ea958b1fac0424ac38f4a2b063e6892e957f10ac2138714957b15042a18024957709243634ab9843a0d2255bc0fb0ad5) (q (ReplayFast.packedGroup 6 0x321c65789fb13fe180c2eb879d0152029c48b89190faa1f2c49b892b0f661ea4658c3df077a1042657c0a7014a0d9c1b6837313a6272c2d280fb02b132b65b887a899571e94654cb710f5d31ce05580a518e5329e5cf8798994b0c141994c6788b6319a651c0f5069532861088b1e993f245c3ea88df15813276108867c993708a413e4c998e8a1eba64bc7210cf1325659d80849927038419b4c918c7a2b025b6c23f0f0a1aac5b6890a991f0d74646c93d10af247442b4c8b927a238e48e88e29913038460b879e990f01a40328600990b022c043862c9907019c4a881f50459320645888cd10b531fe18289098faa24243c24c7d915a24b44854c7b8d5a08fc4e74c79886210ac2484b9f973e246a4a5c94b18b931de22d848e98c7148c0708c6318b931d61c289ce98e71b3424b4c7190c6245a637c52318c12f5e4588bd70f3d318e631889e98cb319419a4c6d8e8a1df2635c5230aa131a60fb879298cf1d143544c6590c6211a631c7d511563186088857c98bf0d5c2be4c5d8a46154a62dc1d30c6d31665f7867a98af2c1433d4c5586e61e72628c4bb0b99313625d85d4989302a405286cd0daa09f44e74c478e8e1aa261cc60d0f5d03a607489f6986f0c341af4c2d8e8a2b0611f86aa8f732b0446b40e981d21f2c48c87b891431b3c3cc47d18e8e1aaa3dcc205015202943dc89cf0f321b3413e83670f391ee636a87b786e21e7a074c9f30c7e2354485892b185a273c10889d313ee1b544508c4d01d20ef419f83d113f6275c3918c390cf21eac2908c4684b3175c2b640e9985a273c626821113a603a41c089ca81d327dc6248c2d139e1b5462683670f3e24843e88807122e1f5445588531142152410889d30412242c10289f30c7e262c4a68c5506960c0c61b852d0a5e04441b0801118a209643db813b0f7206140744c5593ee312461689cf0daa31341b3879f12421f4440389170faa22ac42980d302223142629c52d15c531461b3813904b2279c1b087830afa18344ff4c4d914227dc6248571185a273c36a821113a6081462889cb06f61e7c48b89210faa1f444298807189a0d141a6830301a604441b08259027131361de892b1899314605380a5010e263c07d8349029e0c6c0934c4d93e631144fd48a1989230b44e7821113a6242c45089f313ce18fc4ed8523186e15c410285ab189a154c0698c4f87020d22626c5e913f5312649589f31892276c4fd872313ce312e2f487a49893168c4ef4c478bae10dc2b64c458e461e9a621c23f0d593106293852915b530fe18c831b004930f631f8725087e19e261dc98b129a026c06b80df15b530e61868784986f0c0c3c24c2d93ee30b44f78205015202943728277046e09f44f989ff06ce1e7448b87d510a630ac08383670f3a245c3ea89370dca242c31f866500d225441bf838513a6272c18281110f0a277c29087950b4611bc61a85a108b2180c21587af0e8a1b02615c36718551eee49387ba986b02ac05286e708de1242573cae7010930ae1b08305185503a63fb80e898670c141af4c2d840a27cc31f8c2d13ee1e6448b87d511be27fc3a380a9014a1aac11b86ef04ed30c6383870109921282617c0dd066930b636789f698570dfc4e94c2984ee1d1411b86aa984f0ecc4eb4c258dce1b02611c7dd00c530861bc879c983f1d9c3be4ac39586246a60ec523183703842a94c1992321e62571c7b915c5305e49088a70aa5305649787cd8f9a304e48d879c966b14fc59a4c118f621ecc27e8613181f02143aa87f11182240a444c9251111303621384d908b1302e29c85ce98131ea44948c078faa24dc5654c05819a0482601c761049a1b0a5f1c47317c530063ca8bff804611c436086c70ec2093a5fec4e308b12fee328869697f318245434bf78b3611f42d04bf588da1b025bac5a516e92c463b08b1097e7113c0124bf188921a5a5f7cb050f312fb610e8beb848e09e25f4c1f106892f9e49e8be5971e1e625f1c75f0d812f86390869097bf18143194bdd87ca2eb25edc97b0e4625ca5eccb5f12312f5e3e8892097ab2e044b34bd38bd21ecc5e8c7a516e30e4c4944b5b8faa24dc5d64aef923a22ba4a5caef0af5218e49c88aa906720cc4bb400182220002419cb5d12e520ae11486eb0d251f3e3298792800300044bf83790f7b00b4015830516e113c632987350d250cc627784f08003259c4c18001130d0176017802b0661016e18b83d106890006014802b12fe0dcc3ce89210fa2201c09e810d12b600043e7878b0f2a25dc02d835b07ca2d6c4af895707a20dfc1a2882b04521f044b9405b8f3a24643e5892b122e1f5449b886300ba016c00187b10f66252c3a987470fd21fac3dc87bd10d620e44b7828b0c5e1ea41e6830d07411f3e4b78029005625fc1b9879d12421f44403813d03a2247c3e7883312321f2c45089170faa24dc083802d17a21ecc3d783df06b60f943a2895f07a22dfc4ab8b5b04c22f4c4bb86cd0daa1b04328897296ff0dfc5bf4bd396b611bc4bb4bd1805e00ac301862f0c1215644b58963179f14fc2d1859a979b230c3e4c0850f921fca5e5c3c307352f263c78716978f05cc2ea4bc5914224b44634bc38ea21eba5e0c305066d2efe30187b2906b1cfc03847d38fa620d25dec7350ef920c648e883097770e4c4694bb9976a1ea25aec02f005a) (ReplayFast.packedGroup 6 0x29b431e81071346276c4b28719140e0dcc3cd8921119a201c18086ef1a9a07440de840903c204ec0908c0500d6065c025801f068e08cc13e4d4d8dde0c043cd891b123a24f448f890711ca24644968849125635042088745077a0f4435587b1146a08dc1aa8cfd8666081413a4cfb837a102467e48df863e33ea38cca6314da18f434e8a5d134625942d3805102360c04377827d04f6081411b81f1004a095423382e305d6124c24a8437181a10ac3bb867d0e32234c53389390e8e237c3554d4b88ce165a6a4c1bb031e07826a3c1d10c6d35165ac87989a8714ac52f4d4193b6259420883bd07aa0f4c53587a700e21c8469fc51f0ef934f628e84909a77059c1da4d3988a61a4269bc3bb0766064c5744d3586ce0db451a8d3387a2104241ac7411069220649288809a6319ec3408641088134be18683e5073534b6328846d0d8d33fe49788c90bde33fc3d44d2b87da187c3d94d2985ce0a8a693c79d1a4b2c0c1994d238d9e1e6c5ac86ac9a430d241a2819d0201347e01b86969a3b1e343488693006e087c55e4d1b92161e1268cc21f0d252e860238ba09a2f011c174824e9a2b07242d04d138c7a18fc5514d11924a1fa2687c427097531f63c28c7d0af5330e01980370ad91f764ff87dd13cd23f63718cee8fbb27ec4fb89ef13d60ec42b8809b00ca253403485d70c1a180466187991232246c496891d1256232449e87a90f4a18c43198c39175a061c15c87230e5a0cc416e80630eaa1f7449288fc998727ec4fb80a7014a021c4c786cd19de1e94497891d12361e741b38373139616a46614ceb8dc6125a671c307066533362a888a50cf9330e0ab81590186049a659c9f3193b1c8c3d24c778156029463b4c3f92a2263c61f4c118eb21b025dec0ab01521d645de48a3923a228a46bc91d11ad0ec61d889f6900b24744024add8c7a1b4464e43b18762277a564c5a31591157e60a87a4876327ec032806915ba0ec430089ff0f3a279c2eb89191236245c496891d127224ac49e88530f4a30442af89d698231c8434e898b015602a404d83e5061a2b2c1ae874505b61df460886dd0e4627aa2afc7210f2a333429f808900ce25444c7855f13d61c8c67789f30eda19646714bf387be330a2afc951131e194436e87930d22113c57543b195ba27fc4fd8ccd0a7e1f2c0328951131e01a42eb89ef0abe0f7c1f289d713ce1804675879b1232247c48d892d120e247449588e511921e943d48721077a2fcc68789eb1a2232cc31d86450f260ec44f94d118112019c4a8898f0e8a1d1c4f9865319c5343e15c83bd07ca275c1f583ed07be262c04d894d0c7a1cb465987510f5a02143f589270fbe018c67fc1870c6532ce05480a708221aac354823f08b6273c2d0838519fd2fce3908ccd13de02a405380a50112019c4a8898f0f0e1e2c1da83b30b8a05cc5f989eb0c7a1c8c4f98715053e1d143b682550d5608fc4e78b7f046609da5f9c9ef13fe02244a8898f011632cc3b3876d053e2fcc3484cb3815602a43be87150dd627cc4e78c7b8c8a1d1c5604add80ca01a465786008abf2b7408389fb00ca01a468786010f0e27bc4ff8ccd0a7e1f2c05580a90bae33ac3cd8919123e246c4968907123a24ac472893d0f4a1ea43d88721077a1d143a3877d13e61c5438b85c51a22157c2cc845b0dde32cc63d4d11896e1e2c4a8898f01a22c2401289d703e632f41a589d29a1f333429f87cb00ca01a42cd85a30c012b764f78d0f13fe27ec666853f0112019c0328951131e01a42eb8601195e33ac3cd89191236245c496891d127224ac49e88530f4a1ea43d8836306be1c841de87450e8e08fc181830513e6273c4e9837f19c60d1c07a8adc9a1f1e2c3c389ff13f633340328951131e01a42eb8601195e1e7448c891b122e24b448e8939125624f442987a50f521ec41b1835f0e420ef43a28747047e0c1418689f3139e274c4eb87150e2e0dfc5848d0d81ea0d1a42ec87710b9338e3c987150e2e12dc0ff8ce299d71b3c4f585a319d5342e38983ba9a1308a41394d0781c21562682c7450e2d340e4a8898f187e1e4a680c385082133fe043898f19fb04846028cfb81960ed2564c795159133e605580a5131e022c24a8497088e11d267bc6070f5d33d65f387ae99e727bc3a389f299e3322c3d74cef815602a439087230efa1d644f94ced96f61e6a675c6cd168933a618b87ce99cf1cd438a4ce58452274a5a2c0ab014a2d12671caeb054133860ac89ca99bf1e6466ecbd90aa1336e3748bb699b3194411486e10d2d335e31f867a99ab1fb40424cd395861e625b3cb670f3133465bd8798915f24f448e88af18c1333e36e8690999b019403485fe999714ac3028c60999302143f78901102a075a5d1cba30c65331e1f2830d0f6632341af4b2d965a214a662cb2b06bd232e46688ca959314dc56443b187622baa661c10706bd0ec63c884b715c20ec42ea4cc18a56318265fc3bd0f5132f61e187a899771e3c1da4cb98d9a1e6265bc23f06c132ce37186e913de18f44f547cb8f96321249bc63d18851f2e3e589f68fab0c5c1da47cb8116021c31585c30b8227ec4ff8c870c06175c6578cb307f6100c3ce808900ce245c48c87d50f9624dc49587af0f661e943a283e50e42275c1da83b70f1e0c7438a82a2996b02ac05286cd0daa125c22a89ea9967))) (q (ReplayFast.packedGroup 6 0x1c5426c86909aaf355c48c4d8183760ed26bfc1c7076935f639b873900e135ee14b83b29af3062c3d44d119a2202126bbc4a90e2935d615f82a29ae717b43d18063056e0cca6b8c5ef1aa30f2c3d44cbb8f4e1e941e583c90bda018a5d4c2dd05b60d7259dc3ed157b184c3d948e581ba0f2c19a48d583160cd2455c78306c1214e04c8aeb10a60ed23f2c06311821f92429c16d0049201e2ee8a5e8fe7353451a47ed96f222b23ddc10706c11c666aa841104f60c746a4825505c60eda207c41f0d510d6e3dd80108097012c1bf8a35060a29a41c28a0706ce1e6c48b893910a622ac3f68a630dda0d6c088836106be29b420782370e8a23543f9435b8fda298c376804b06ce29a43cd891b123a24f4201840b1346276c4b28a5d16760d6c3c387890f160ed41d98a6d0f5e180c5308d5b14be05ac58588350b9a1a44229860086b7012c5348385140e0dfc51a840b08060d9c3cd8919125a246c48e893d0fda298c3768a5d167624844668807122e24e4429891f120e2394485830504ae27644b189a10e3229945368a611ab61ebc3d88a5f0c2618441f5853f010a2af43f4835b124a1f5c027813901aa2bfc32386a9083e1e1255ec3610d5e041c22d87af0c06168238cc6ed1346259423786510e321b1c11b8abc96772cec3ca8a65110a29b259dc74514da22145d48a64910b1d144d189db12ca1d1c53386530e6a1c5c14b877d053a147c28e80710132058c6a883b48fdb012c1b38a6906fe28d43cd8917127222ac4298305070a281c3f6888502220d841af8cbb11ab08dc2b8878714da1e5c3738d68910b1fb4025836714d20dfc51a879b1236247449e891f120e239418289d9134229743ca8a6514da18f444286ab048629843d786130c22021459d8d74910b1fb4536879514ca012c1b38a6906fe28d43cd8919125a242c49588d50806102c18286ef14d635cc53047ed80960d9c534837f146a1e6c48b89391156214c1828385140e1bbc3f6811106c20d7c4428cbb881e29b2442c23702221d1453687f38f5a160422d86a70fe51fb6377804b06ce29a41bf8a350f36245c49c88531236247449e8919125a242c49588d50806102c1828385134627644d08a5d14da29ac5308d710f621ebc6ad83eb07da180c3088a5f010a14fc3f68915110a35d4532846f0b42041c46f8361024208dc0b88cbb0d8d35d648f890711ca2464496890b0c7a1aa43c2841f08c135c64ec89630e8a35cc532846f0d8218ec32c878514ce1c8c6b84d738e8a268c4ec89631342276c4b2863d0ea21d4c3a3878514ce35c4390872d0e5e1df428f851d17920a7414b809900e206940bd8ae697932f241d94d718f4e1e9433c83cb079217b420c8d6f80c611043f0887d922a21f26b6c3bd01a60cd243dc893124e21ea6b4c7450f5a35a26b5c0c5032204126b4c58108b61b126b3c1f304653596028814e80970c0402541fb83f607e41d94d6385460eca6afc5dd0f4933f62eb86328fe71b24532404b80961bbc3f983bd07a2102451a830514d234d43cc8919122e24b449c884910a60ccc67e8205046e09f41b08051159f044450347f3809627644d0841103a229a43cc891b123a232449e8a6d14d6298461c860d173a34ac5d682dd0c6e18cc04285ed0fe62b3c28b4d5d95d611a43604d57925a24ac3d34cfb85760eca207ca6914c2183467a404b9346259452e804b14ca11bc37387950e32103c3288d4d0d8e1b0451a8a69046e1d14182836d157b1e6c48b893910a60d8408385a11aae29b2207c301081d1c663ca878d15762af2207ca6314ba012c53286e71346276c4b2840f140e1c6453483730f3629ac48c892d125607041de8409188a35043ac8a6683831b9c23784111aaa1e543c787910d8e2f8c2d0824b0382026238cc96513b6268c52e804b14ca103c50386e714d20dcc3cd8a6b123224b44958cfb1a8210443ac83bd188a299a207c7950dce11bc2d3805104fa09ec24a81f104962af42ce8597023a140c04c404b94ba012c20787188d2b090432486aa881f0c043768d4d146a0c14534836d0f3624644968849081e246c48e893d1192247c48388e51256268c4ec89a113b625945368a611aba0ef41ea840907a633f419988351a8201c411b82050e8a114c355863b0d29103e2d3805102aa055c069840f066e081413e47198e32298c0258a5d14d21bbc53683011abd35863a387ae9abf281c5308a6b06e61e6c48d891d127a232448c892d1256268c4ec89a113b625946ae83bd07aa10241e987a9188a01c46a085d70bba299c3a28a5f1aae14fc25785cc9abb355420887910f162bac0e88467173a168430187af0f6618dc319875307da1334568c51715a202126adc60919e9356614f83b29aaf180c67a45998f1216626aac3b51a92104238cca63009629742d3805102ae1a744d1840f081229a4377827b04fa08dc0f88255040a0b8c38c836d146a354e18b83b28e3318f43cd8d231232116c496849311aa10dc33e404b94ba1c643768a691a9a28d418281071aa6281c1b5879b1232245c490892d127223344248853100e0d8411b8cfd060209ec208804b03a204ea6a9cd4d146a1bb42d3805114d20db43cd83051232245c49689391092214c1b0823704f609e4207820515f605626a8caeb1a9f11243484cfd877a101c67e4d4d8452016a38cca6314d2) (q (ReplayFast.packedGroup 6 0x20740f747f5903207ba3f8c81b03dd1fbe40f81ee8fcf205c0f740c18fea0302042c7f101091f8e3f7808480c71f9c03147e18fc2018a3e3c7e300c500463e380108f871f0c00847bf8f7e0042589c66116252c7601b8b1c980300746004bff803a2ffa57fc03f15fd30363ce8a92980b0de46444c038c7a348a5fec6531b052e463228b9097c71b7c6964bbd8da232825d3c65d18051ef61b687bc822f00f408b42f181420bc2587c659161d075e04f81d683b3027c0ec40e78056039a10ac02d042908660168218842f00b410b4245807e0912230c04108c1118e0208462888700bc2214441805e1102026c0290099145e0518516809f00a402740e5805603925a4c2bb1acd2d061bf8d4c966f1b745de4b11806e2ff2585c04518092c263ca8b4888eb012423a40ff806603fa080c03302010416019810480a7010c02941e1814e0782090c045024104960228124824701140914253808e094a127c047049d049e0228126846b00d411a4251808e094212ac04704a9116601b8458846700d4119422f806a08ba118c035046108b601a822c95d7029c6a4491b806635aa424c4d91a1d121e01b8c0c8097012c1fd8486894b2d0460944879092121c532879514ba012c5368a690f161e243c389a313b60fc41f9809907be25941fb8a61175a24f448e891b0f3a0db41b98a35140e016c1a380ed043a089407b802500e211a422284a491e301440ab4487809629b453489a313b60fc41f9809914c2121c1ef87b10e8a1d1c4788a6695bf12d438e490b925a242c59b4487927a247448d8adf14c6121c3ce4adf914229a2478c3df134625945d687b314ba1824478492b96ae2eb2424c04b14c2212437289db13460fcc58883fb14d20ffc1fb83fd07e202645fa804b0dca276c4d183f3162225943c786590cba196c012804b14da268c4ed83f107e602641ef851d0efa35d41dc8173018a032c52f83471aca182451a8a070f6623d63038c209093012c53689a313b60fc41f9809907be299453488f514c6121c5308a690a3a2d5c42448f5809629a45328a6d1346276c1f883f301320f7c4b286cf14c21e6448d891d127a1ec45d687b30e8a1d1c52e860914ce23c652f84b5166a0ebc0b98ade90931ec45d687b30e8a1d1c52e86030c12299c2358a5f0a1f12d4289440d86d62bca0e0c90711e9040e6ab879c8097143c206804b0d9a276c4b28103077a0f5420483d3080e29ac0388a691a6a0704531865108a61da434846d784d612420e0ca690eb2299c60a8c448207143c34e840d0206012c534875914da29ac5308a6703820d9c3ce891b123a24f43d887af07d6184436b41c194d2276c4d1850f081a2c441808103082207740de8a0703820dcc42448df87d61ec23f5c05102b1143e532840d00961b344ed896514d21b3c3b48a63090e143c1de83d107aa0f4c51a8071060a114c34d82051a4d143e532804b14d21b3c531840d0ed21b344d189db12ca143c3c387ea8a1f040c0258a6914da29943678a63090e212420687690d9a268c4ed89651a3a1fac3c786570ca619541d9802505ce237c3b385110a1e16823f5c6910d261fac229822700e1214e3ca8be290971e545d3484994c229a452e87f396ae30e2206c30108191fae34886930892087c5758d3b0049121e1b3836d0fe51036534804b0d9a103420184091a6a121a3f4c91d1095121e6a08a68881b29b4534848714d6298434e810300961b344d189db12ca10341c2837f140e28d4610891b123a24f43d887af18720fac3088a5d0dae1e5453386590fd510366ae83b3076a10443f4840d031e092c124877d1afa35d23f5c6c30496214a3efc7950f25121e5368a690206012c4d189d912c626844ed896514ca1b3c5318a6b14c2121c1b3837f146a0c143ce8919123624b448e892b109224f46b887b10f5e2cec1f586110c12021452f87eb124e1f7c65d8d730e421ea41e480630e52299c3298bc90e2a2c24585831f0769121e0258a650d9e298c6a68a3506da104408186cd1346276c4b28d8114ce1914478877d0a3e361c24382270f1e01c40ef8d5491e3276c4b28721106a063c1db827f0f3a1c0448c8719925a23c2243c4110efa361c113807103be1c6424386909b0f09f4243869a9b031cd43298bc90e2a1df414e829709fe147c04c81db00e135763c7878b1ab9040e02586cd060229a40818403081234d453487451a8330546a048859ae21d3404287eb124e1f7c65d872b0e52018a081ca6114d629a453683010e8a012c36689a313b625940818a670e8e1d3c3a68a650dae10343be87e903f6092c6ba83b30f1e1e2c42947e984f601446aa878f0f161b0a206c3010a3a103236bc25713b2258c4d0836706fe28d43ce8919123624b448e892b127a2cec04287eb0fd2249c49287df11d232ec39186d6881b1044206878f076a35540dd80510132092c13d440d881a092c362847f04f5103642980990f163602081ca6b14d22984180874500961b344d189db12ca22145328d870e4235f46c48367070a0dfc206879d123224b449587a50bae177452f816b076a068c18f81029b13196420881df031e35541db878b053a214a6c3c6590efa2f2428f851d052e0a74038809910a6058c3c583b4910b29b4534830100961b34367888514c5214e36186c103f611b423488529b0b114c34d4d838e76) (ReplayFast.packedGroup 6 0x38344328b5f040e00b418387c310ca2d7c1068207042200b418385e71be637b43f28ac511661d3c3a982d7103a106c1cc832f0aa91f0e70c87c30a4e1544710c41b11651f0e3e187bf101e33540af82d70741387e6888ac5184637cc21f85589c3b1e7448c8b991c1a245c1c98b5f0f5e1ec4309861107ce386e6888cd5158a308c6f984390f7e386629480db1bed10e629384390aa136ae1af8ba91b56045a70bc811102634446f98e15866218c2709c5270c96225a708c661052a1c5a707c5230af9383618383c101c60cd26ffc01d0032011a603ca2f1562183430183770f3a245c5698307180e1eb46ff4e0b866a05fc1cd4dff94f628bc558837714d60d7411f8dfe980f28bc5588377180e1e72704c70109921c1a700c6510e6a3802703c7350d313816329873d0d31380e3288e018dba1a4a6ffcac9154d378e108863d177a1d4c6f14dbf8c7e1d3c6df4b2984221b545948ce29bfb08443404b8985ae2e226fdc509109137e644885169bef305c3ce4df58c8e19245634df38bd6179c5724df186ee374e1838dd29bdf0cdc2a7c77f0a9e19f26f6c207041a31021c6c5d90a4a0c1c1ba80e11836227c454887710a216dc1c683349bd7149c2948ae29bd319446f3c6dd1095379629987be9bc719f456284d315c937864f689b515cd301e60389169bbf192c6eec5311165376e0eb86389bb308f411d8ac699ef33dc3cd4dd795922c244258511039618aa6eac6970d220b141164dd3877e08341994dd19112308a6d7c523127a25044518aef1b5e225a6e7ca1b14862ffc49e8b8f06e21e726e6c0e11b9717642a94dc987ca0d7a457c8af17fd371e3228747116624ec3d74dc58dba1b026e1c79d122e37061c98bfe9b7f19ec562872515c936f61f483e715cd36ee1bb879c96b72d6c48b4db98ff61f826dbc4fb181d36d64818754992b13ec64a84629b67028c04f86369b630c1445949e393c6007400c801b119936be465857b084218c26d6c443002221fa210c42109da154c2a880db099636b26cecd9d02b936b6221887911022b8c32484629b57200466a4da997fe22cc49d481583ae1f1c40a4da7808213cc2318011110d36962f38da3887e15426d0c63d1165367e40881d69b3b202c5624d9b8c662e742f38ae69b332e3c6cbc79d1b2b0dc41b68a1a9b27364c6ca8a7f0c2a29c26cac6090c1a29ba6c9ca9714fa18145454d91861a0d726c7c2910e35363654985dd150d362e281850d0929362669184310b39361e14f8d36890b1214244877c9b0703f41ee83469b0304442c04d7386e60dc45004d6b884e174a6b3ca970bba2a2a6aec08b010e18aa6abcaa10daa28c26aac83500e2115c34c4d4d849a1b2a6a4c29f1afa1c5a6a0cd7d0e2934ee37486909a6b025c2848d2d8e3e25541504d278dc61b02691c049008a167268fc1cb0249347628684748fa319143e84cbb9976346e55787231541343e0e3817499772abc6098aa09943344c644c7230cf1304e31f8678980300d468f4bff87ca1eca49bcaa1146224dc5544b49812618b24e3c03500660d22314c66106321e4a313c629012a189a4e1c091011a18b24dfc76d0eea1c524ddc53b0cbe1e4a4dbc65b0d8126ce18c879303ee0d124d7c347069a0c6411749a78222282a4a3c947134e1e924d5c56b033e15924bec31b0a7a1e4a3e5c7cb0bee25f24d3c7a7078628ec2ee8a38934723342ee891492db007c18d896c933f01b40ba499b806a00cc1a649978092011c36549938c7a08fc4c7c8b30d5a26362bb836092a307cc4a8498584222c8a4bec5c10bf22554038496d81ea25a61a48347058608ba4a3c9470f49259625b843492ab1c5415f871e92a30aec1164947949e17745264939841e2c7a496c65b1801249e32d8bfe8f831b3c3e0402592d20092492c965124924764c2891c922b25c448a49139302244a488c9891221243e4be890e921b2574486490792aa241a480c979120123b64ba88ec91a3256446848cf92c2233a466c96d119923064a888c09173253c45c40438062010a01cc949007121d60138874813300d45a440538062014a026c09d0099013e04e804e809b00ec026404f8076013a00ec01d0131006e00d80988033006404c4025934e0092492c9a3004924764e18024922b26bc0124913937e0092488c9c70049243e4dd8024921b266c012490793260092480c9b7004923b64d9802491a3265c01248cf933e0092466c9ab004923064c7802491732634012408f811e0092046c08d004901260248024808f011c01240438086009201cc039004921d64a38024812302440124045808a0092031c87500c5004643a8010810b2304042488d91822232327c9010c9d1f8e48087e28f8f24043e347c392021f0a40bc915102d1efe48a87be916b24544764825922a2092400c91510011fee48a87fa8fb724543ed488b924e222a41cc9271071208e49388228ff3249c3fc481b924a206a438c92510e120de4928836912f247444b47f1923a1fc2459c92d1a351fd649687f4916324b445a4865925a21923f3c9390fcd21de49c88b28fdf21dc3f740c190ee0302434c87710d1227646688b89137233445841ef920e07ba3c2c9130f0922664888784912f24343c2481f921e1e12327c8cf0c9d2076468864e8a6b226c29a481b912e14d240cc89d0a69205e44c853483df)))) (q (q (ReplayFast.packedGroup 6 0x1ec5cc87c3066d2016051809f013a18e409e880511913a0e1f386110c262ac470ec0e106ea0c1c6108df1123224845af8b9917262d3419b820701ae00f401d81389c1b29ac70689f51c3a36ca706cab10f660f9c1f483771be238346dd891912422e644658b4d108327044204e818146027c4fa86391c3b2e7c6dd42d186ee38741684e0d86ee1e745818e0c9be30ddc6f84e7f878a1e9c15783989cfb1d4434a4e7b87d20f9c5624e798e5e24e26e4c30d1b91394e1bd879c9c671ecc1f383e90f521e943188e15078a133c5734ddf8dd21a4a6edc9d30032007400d890c9b3f0b6c6c84b299c2a34447328811099e376a403c5e9100d16c653f83c315262ca454685b1125e24a45c783930f361ec43d986cd0da61d147198d9f1b2516c61e18307197a1e7448c891710ca0e4c1cd85b10f65367e4258a8e917b29fc1e1838915262ca45468d9f117a214449a8923128e1e6c39086cd0da62a3c3288bb6917b0f0c5498b29151a29fc6cf8ce3040a22f44978b8f0f361b343698a8f08aa2fea45ec3c319c6081c1028307066a374c5498b29151a29fc1f383e913ca25bc4d68389128e32f439084d50bca2b943f28ac5107e23e430c8e79117a394c6ef87309cf3246449d879b0f5e1b347198692917b219445e4d9f94c2178465e892f171e30325b7cdb31c2a18cc68881851b3d239647280d516dd395e29b856a96df182470a8631158a2b941ad84c30a6216d23e6ca87182a27844d4896b16de1f3472b4e738bba182465e8b710f652fe62f48cbd125e24a45c783930f3a2fe43d941af835e02dc0af4e5d982a32f272dc4550ad5388e0da81ab0275382e0dc860b15892d4631e86d10cf922fe60a8cbd0bae2dbc1e18a6d16522a841838e5a917b02c405a839f11660b5473148bb952627944b783070786193c45d8929169e0e4c1cd81b30f6522ee18383c3197a1e9c26a8b510f9a17d44338183073517d62fa87c71179193e60a83c3165227944b78307197a1e9c3e688670c9e062c423cb6f0669193e26a8307078617d445d88bf117a20240318dd3055e1cac4238851073e248c0af879b0016003405f86d30c9e24225c4c01b11a12c961838919122e2e64432839319c60e643d882b71c45205e00d8912834f0c1c1e18e0a801316b418383c3034e24bc49487e9171e2d3c1c98b4b19c6374c19a839b07322eb43d887b3040e02c416b861302be203440787fb164a039c14586fd112e205c0048b89184227d20d3c5ad060e0f0c65e87a70bae17b45a88e5d034e39cc727c7bd12fd069e3d9893d127625043f4886511962d2c1cd8ae51c9e224c04081a71cef145c31b4e739cda39cc73ac79d1379382e6b8892f12521fa45a78e0a91cb35c45da88e4971318443098307078639cc49789290fd22d3c1c9833507360e643d880d5171139ce3088613060e0f0c65e87a70bda2d4457287e5158a23e473987b1127a24ec3f488651c9e0e6a739c30707861d3c16b83990e62219c3f4898496a30c1c5a84e719b72039a737c9d912c616b453483770f3a39b618383c31232245c5bc8b9910ca0e4c65e8d7107361ecc2f686131c9d39ae057852f0af939965728e65158939a63a38aa49ccf034c2b44e658c22385419885ed102a18da731c6f9051500060158029000204e2730c4550d35397e29c8e589cbb0c1c1e189f513b22ca429c89e90f3a24645cc8e5b866a034c72cc4550ad9395e49e8867197a17b46b883e707d20c1c1e18ce31ba6393c1038ae50fca0e7c562883f0c220a2c44287ae9cab11542b24e5399c6374c728c20715b5393e1838dd3066a1f1c058880f02bd3936005800f0a6937c65b78df09c9706ac3194b519ba60abc5a888469c93289418383c315260ddc5948a8d181a246448b8b7910ca0e4c3d383990f621c8437a827f0e8a38cc38b8a909c831bf41454d978c22184c2f48cbd125e2e3c7208d97145939062d685e9197a24bc3f488a3060e0f0c02e8e4106ee26f44fa8ac51016391c0af80e30672154c1038e2e9c8f14a406d85529c8317a465e892f1146017449988cb12520e4c5c787e9060e0f0c3ce8ce31c1a374c19a89bd13ea081c06d8e40970b18745c24e4589f615ea721c377060e0f0c48c891716f22e644328cbd0f4e37c46718e0d066a135410380db0a9a308c3f087bf1212202441b864b02be0a2c1cf4e41887238563088e148873344421c8ac49c7f18fc52040d99a222b146f98e2f1bee154421f843d184603641ad4e3d8dc6212a71dce2f19bd38e62d3859b020e30da06bcd11158a37cc06b8e2f1bed035e06f80d70873308c21c835a9c6f190c320835a9c6b18347074e338ca2194c5478e318e8e2a42717c5270a520d6a716c1f9054138ae42a893b06be1ecc714c10716a938763ce89191732374c70689211196245c1c982070f8638741f483e70f5a210270dc0e301b6308c3f08ae30fb608ec02682609c2f148c53e4d9b8b4e11bc2ce48419c2e075c6cd42d1860e1e7448c8b99066e038406d8dd31c1a2d2c48b8393123e2dcc43287b10f66184c30882d11c36344456287d71082202c0af83a103d60134178825c85a30b4416b82db04ba0e840af880d0fb60132713c09d01420992712c2d105b6097a711c2d715cd207645985550836207270dc79d12322d7c70d47c38f3a245c1c987b30c22184c3d889191732) (q (ReplayFast.packedGroup 6 0xd9c4ac499b9dce2624181894f1292009c48c891712422e3c5bc839315a6232c3d487a51dba0ef415c89750e5a385476986131de225841e18c0712ba2b946de8ac513361ec41b38ba89de326247738b8f122e0e4c49088cb12322de43d287a905723b744ba872d1da6184c70a8ad3002e005400989130606253c4a48027062e24341b68d711ddf2b94776cac51dd70fac5d487b09da738543d787b3129e252401387ad05ba33fc76986329dd30a7438b4ee78f22005c00a80130bae17a466189249dcb2de433587a49dc71d6471e466b96be22cc33585509dc30cdc33b85589dbf145c0ea86389dbb1e3c01b8017002a004c01a86990e421e9448e4edb802e0054009879d12253b4e0d58ae6980300c401a8ed292b3005c00a801312261e3c01880350d9a30044ba86d512b1315e36a821118ae1e6a76cc1cd038e0eda4acced312b13b5e36086c70ec2093a76ac6410c862b8a769c30104f9319629180e118ca3182768c43f1d9f10f456d4ecd921224a266bc5090ba51cf61098cd68e771cf439d80709d9708fc323836102261efa764c0fb068d3b1e036806b0e853b1622e845f158d37362928dcc9d87109423a4ec18c16360275fc19507713af61da82bd077507ae16981eb051135d63ea83b905ca35d275dc2290d253ae631d878d1d1a19e275bc8d70fd23ad633d8eb38f020cca758c4c50881207e40f86789d5f279c00d801912293ab63218309112d2b661058ad8982319646084eab87921cbc3d34ea98c860c244594ea780822b9474e4ea595a624241af835d0c8e04240868afe9d470e0402d4ea18386048274fc65b0cba243a74ec4f903722b1274dc35f05b20d825c1c5690ad606845c14b1b9b062c6a74cc051092534b63c78d2c9d2f1b543cd4e9588a22b52749c01b003a0112748c61917853a3e3ac86c29d1b10dc2b24e8b88ae333a744c5250b6d3a1e06180fe9ccf08447334e8585e2097a733ce67066d3a060708c2116072c0c19a42ab83ce0aac1454e6f88c615fa736c1e9042d398e291857d1cbb31c43ce486781c204e237ac867127a1bd2724c647112d1bd61cc86f50f61390e49488770b6921a643489349c73229c44c4e1d8c7e225a706c523143d37ce6f98ac4979b2f343104df39c6e24226f8c43701a6155240fcaf5103d379e01d803f136208441304dd39c4e08444f44dcf808200f42bf4d978fae0132166c26504c20b341784d6780c62252603c5ef094b0f1c3d440d7980e22fc5238a3b07ca373c30186130c22183451b8a4313a226644ad8a3b143612946cb8919122e2d7c5bc886515a60e4c3d88d95061a36445d48d671cfe08fc11c8a03147e035c5648a34894b286c36a86d3147a28fc6ca86511bce1d142524d99856e1e9a6cbc7991485359e3d98bad0c06182451b8a390a7e38e43ca8a3f181b08fc6c84c07917e29125fcc64904761aaa5a3c38d0ad922fe0048b4714622acc1bb8e5d152e0ddc4208a6d1ace14e445f4bb58fb61f825cac43716df14942a84b4780122ad2592c45515ab14dc2d1856491cb16942b448d5859e098a0f6c1ed1cc522f65da8cbc91772ed419a47cd8a6e14e46c9464f8a5a15ea317c5230af5069e43b88c480f718bc2e6400980f6069c5168369001116c639a869080132a4c1e1830700120f945348bf90bd232f44948b4f07260e6c1cc87b10f9a1eca004c9f5137a25fc5498a2d07860c1c0048a871b1a18247398cbd07d20f9c497892912661fa443b839311962c8c19a8dd3040e23945b741a780f6069c4d6896f13ca28941bb85b10b5a193c5308c0d1c920fa41f38e428b6322f42d8464f8a920ddc2d688bb07d2193a3e6c2d71b2d069e6ca8b5700f61f344ca8957139a0f943d98b8d0c261e740d383c312322de465e87a70bda2c923e6c07b10821f341f28e731cde297a420c5e91cb91f3603d8bff0c1200243e6879d12d62784736400987ca069c2a483e500112076555863f153920165a386a880f701ec49e8b8f145e36ec558407b952a01ec5ff47c3838e0342317c1c70ba50f0631b84cd0c650e360c880c501fd0dd61ba879c80f701ec2a48c0685a30f94369823f0f362b546c8407d860e0f0203dca9500f60b445178e0d14d61ecc1c68805150e17ac2f3807c86eb24844658db285a31824544407b8f8601ec51782d114d617ac2f38ab100fb03841ba87b307ce0fa43d78307184237c448c892116be2e644658b4d066e36cc10882071c3a1f9403e8bc30e9a37b440e42d185a229aa1e0c3c111a90b462f58ab10f660f9c1f483771be236ec48c89211732232c5a68db3108101ee2eb83070c06183403d8a2d143e288429f85cf02b626544ab89cd0c22184c1f287b105a2366443342d187420e6c15682d71be62b1203dc2d114d60dd431780e100f602744fa813d172a36ea03dc5ad00f50b4653585ad13f20b423e1cbff060e184c308860d0f8627344ab8995145a287c6ca879d07ca2b2c70c8919122e2d7c5cc8ad31b5636445d480e118362b1419b81e51c5d1f0e3e18a6b1d0216b4168cab1060e36ec48b8ad307ca0b4401e803f06c90b461bb8dbb12322e645a682d0900b1ecc1f383e9100a2ac2741c207066d20161ba80e1100a308470e8921119638523e1c7c314d530be18383c1185d1f0e1ba85ad01c2201403dce83156203841ba86110c260c1c6108e1d1232) (ReplayFast.packedGroup 6 0x279c316842902163a3445089211196245c1c9891917162e3c367863d1316026c4a686790cfa0adc4fd8c3919fe1cb430e87531ed3018c5728895158a06b473b44298112021c045806913b6148c2bd8c77086e1164243855108521764087c5cd13c5042e450891710c60e4c367898b01360224043894d0116148429e85390a762c6c2be88c113c6043c08581e31dde356c16e8ec49ecf18344c5809b129a228448c891712422e3c5bc8393119633fc3d28c390c3a2eb4397872d0ea6392c5734f6593a63d8e07d85689ec319f43c083369d87125476184969ebf10dc63b4d338152029c699498d8f0626327aeca5b18f629527adc02102013d6614f871c9ea30d241a2819d1ea13d5e18b83451eab0f5c1ec80709ea70c6432b8349068a1a4c34b819d09ca3d4616380709b6f0b743068e350a4606d46db857a88c718343d7857b09f6118a7a7c5dd0c1216e215ec78b076a0eec0d082bd00e107a615b832b00c6308c45988fb0cda07a4398864b15c53d3644e89409e97195c34c4f4989ce06840384de58a6237927a3c3171d913d160c781769e8722c42da8e890f6613dc0d880b102fe0b743f18cd5158a203c3df8e3702ba0c4c4594d9d8b7a16d40d881831b393d062b6868f06953cfe372824b0d853cf618d86590f160c644cb83171a5a10b436086cb0dca093a79dc02f005a1a0279cc981061e1efa79bc06311f61cc266bc53919ae302a79ac9cb0036007400c8906981b29d46068a4a9a430d240648d208c9f10543274b1b8112021c04585210a7215ec30289e28027004c58d4e9380263a4a39dc0130e752e0e0098b829bff004c6ff4d55802635526a4c0131a91361e0098d86811f004c04749c38026270a6a0c0131a811f2e00987ca811b004c046404580260112048c0130121011e00980469a47004c6914049802601224cbc013132d36260098d88906b004c41a4d37802634da6bec0131af934860098d20962b004c58a4071802601c2574c01315d13cce0d08195076d3cc65bc88b30f4a35c420c85ed0bd235ba797c6150f5d3cb62d480fe9e5716a40a84f2989b212e2793c19302e93c9615d82a09a4b0db41828d250f3534261bf8d089e470c5c1fa4f218f2a1b2a78fc60d0c612b6621f843d15b13c76009804700921b3436789011e3319643ac86c49e2b18f478a8f131e2e3c6278dc57f09f215f2789cb1f12723c4a78ccdd9158a097c1598ae49e2f08f471286aa9e2b083c789c20915b53c461058309066d04de088813696472f642aa48bd917a2c8a787c6590eca3ba2786c52b0c0a15ea785c61b0f653c261e580dd0675187630e8bc29e0f1dec2084ef18a563bc2782c7470f613c0e28a84909de318542be4eef8c2a1eca72bc52b0c0a15f2728c5e918d5381e291857e9b7317342888714835b06ac0d687b293130c2c4594981862214a445944ef8c7213bc28b49798bc21ea24bacdb901c9257629285e10aa525662d28e5685a72e346d5403789f21aa201ac20d1ca100ce32087be806310f43df40278f662e345e640138026260200bc8bb0f4d004e1698959006600d4009895d07a20d2a00ac76105c61b0a009c2d31312005c00a801300622344013803712e919ae3a68d10806f00dc01a866b12f2253e36e8bfa8cd70db4335879b123e2c0401b8017002a004c01a823f0fa2243c3298e068cd700dc01a86cd0da63bc2013c017002a004c013891c818313dc2de402784221b541b683050712253c013879b1232245c4918b8b16f22e641c98ad31d560cdc19983cb12e2308c3f0880910fa271c33580e101aa0574060877f0cfa2ca620c8440938f0fb41af81b70f6525c63968dfd129313443d2466b84221b544e3836d0f3624645bc8eab004e0c145cc83330796253c3d2872d0fc21fec48b8393066e24844658ad3129225c433580e7015e3a6c594466b9716153c33549c786da084418286d50f3624645cc833307960cdc5bc8eab1242232c48b8ad307262e2c4a78949004e1e8c62b8dfd0c8619042688ae3015e3a6c732897081830c144a4802711663aa43208ae3021203540604031938e00c47774c0187da04341af49a38f3a31c42bf456786c208dc6b440318bae0db41828037006600c400b8015002600d418086ef180209dc1c28237120e1e7448b8ad306c204440128971134617a429f89250b46159a777c9c7131225c41b68305129e2524013879d1232245c4908b7907262b4c46587a90f4a35c459d8e1507921c8478189750e5a3bba781c037006a1bac34d4f01830e3bfe28b86389dfb14e42b64efb8c121ecc2db83df02b60ed2661c3cf0f8e21b2169c2d3138f005c00a8013123925860aa81dd024d0b4e4b08017002a004c4b882d3121a26044e38cc285a726244b083e5061a25644a789490066005c00a8027002600d41a4834b12260d9c1de879d1232245c5bc886507262b4c3d48c071cfe0e6459d8b8d06ba17b461182d31a2132e648c8cb89df3105c2504cc3982a330a725c60f1c953bde08a857c998725c400b80150026210465e89250bae268c29c8cc29deb2b4c1b04ef38f8e21b41e64ef197f625e2773c909122d271e4ac836706da271c4ae4edd87a20eca55ec3e91579133626584cd18d53b6e0c6818918b93b4e12582f505dd266e1e1810292b3005c00a8013123a25c400b80150026244c4cd8edb0f32))) (q (ReplayFast.packedGroup 6 0x22c03481e90ca6195432b84bb118217344f1868713be1ae44e5897513b603bc72c49758a56195432b88c1015a194c4f989f70ca227bc04d894d0bc230ec3ce8df712322d7c5bc890b18d625e43d284d31db60ca43958974987702a4052808904aa0dc41b689cf1a12274a35cc1e913ee02a405286b906ce0de41bd89d3139e30a611487098dda09f235cc0870112022c3c6858500d207a43298655097617344f1868713be14ac4fb865113de195c46089f30f3a1a1448c89db121611542b680f5060a376a343c0870112022c3c6858500d207a43298655097617344f185a713961a1c34285a313b51a1e1b989f68d0b14942f089f70ca227bc3c7863b015602a43ce8df71232247c06980e116be2de458089d30aa225e43d284d3077a0ae4390834b0d0a08a43be89cf0e8a1b4c5fc86a9082a30ea0f4c58513ee02240438067011627ac34386b90cb2198432f89ef11822284056891916be2de45cc870906ce35746ed8233185235e44ed8e1b03d2277c2d389cb01c225744f18d1d13ae0c1c1e1833483d327dc450891916f23aac5cc8b5f1d0603840f44e1b8be21d9e39687a483d327dc450891916be2e645bc8eab1d06038c291891f16e6262c04d894d03d210f456c87671c36273a0f4c0e3171618ec4c5809b129a19e40f4867c9d07148c4c5809b129a3c4462e85550be617c47674d79811602240438d5d1bb6019c35c8661046630a44fb89eb0cb227bc45089190cbe23042c2878d0ada031460589e30b46277c31d852b1b6130a64f589f70d7219644f788a1123e2c0448c8b8b0d0e18ec05580a9014a10dc33c867d09121c8410889cf18521df26aec6b90d0e33ce32f8661118227ac4fb865913de228448c8b5f19e61c243c7806706fe08bc201834a9a3b1e3457c476793ee228448f8b010c7602ac05480a518b21c8468e470993d627dc32c89ef1142247c580891916be2e2c32f866111821e3c31d80ab01520294384876719e60d241028c590cfa1c8421b8d1d8dde1244633877c99e716143c68089010e022c06980c501ea173c4ed895d13c51d9e2c2878f0f1a0224043808b12da25a44ed80d3018a2574741470993d627dc32c89ef1142247c5808b7312322e645c589230cbe198446080ad0de218ec044808700ce022c6ed82330e121cb43978767139e0ddc4c282110cfa3c5c61a8c1f082a310a60fc94d01361f844c58c1f04761efa61acb9916f20f2c6bc833a983f262c04d894d0fc2308c3df883706120a343f7476781520294044825504e51c264fb865913de228448f8b0112322de45c5865f0cc2230405685850f1a18ec4c580a9014a026c0448087129a022c3d28c590cf22ef4109820b086e13444e78273046e1ab420a8ae3184617cc2f289db13c615b406285ce8d731a1c4f589f70c7627cc074872318b11a1e4f589f7015602a405280670d9a1b3c36a89ef139e19747bb877d0d7209ec13b837f046516164fb863b010e022c03486870b0a27ac384865913e603a43918c590daa273c31685a31ede30d2384c9f713fe16144f586030f1e1e344f788a1122e0e4c3d787b30e8e0f7c4f986610cbe23046ae8bff1eda275a2c2c9f713fe180c05580a90112022c32886530e121d9c3d7893d171e1e6436685850ef91c26328865319e51a1e34380ab01520224045870913d619443748585183d1c264f3868713e627dc03380690cca1c8c3a186b70e123ae44ed87990bd22b0a384cbef13ed1ade4fb80ab0152029436686cf0efa125435b89ee8d0f27fc32f8661118227dc08589df0c061e343c380ab0152279c6ae86870aca15a406280c30ba62ccc384870d08f61df2343c65913de194c4f5865f0cc2230405689f70d9e18ec4c580ab014a026c4a6806913b63dbc3cc85e9091e125c48c891f122e24845c7845b0dde2e2c5af8b010726232c67f86a90d5a273c5e187b30c661d4c11d8e79035610e22c2c0ab014a195437486870922125c2c28d1c9eef019c03486590ca21d0a676cced0f49359e6b385169eeb224c28b4f73826a18ca7b8c8631e193dbe21584589edb05cc68585d29ecb05cc2e94f2b99161ec2067c1fb049d033606780cd0f2533862b88ce106ce029c0528089010e022c29185e91bee034c0a88107024e15f472b80cf0196180c741c5cf13c5338605380a5010e33825a2c6df168931de1848e8298eb07ec5a0824e97c310dc34846c9886e2f843d244298f0e1b22085c10b13de1b8c63b842913d615c405580a500d2125424b845b084a1164795879d1232245c5cc88630af616043c1810718ea36044e54c75814e02940448087011605440ab80d301f6376c19b821118e93cae05380a5010e0d9c1b989cb19c3055c0ac80c3024d31de08589ef0156029c05286df168a125424b89db08b610dc2918c77115a226c5af89210aaa1e74069836706e6338263bc523085215ea085c0ab014a10a463b891710c6042c79589db0a4615ec22d86e90929042e4f5810b0bae279c7b389fa9e571a742b886e919f131de2b887990abb1a7405580a501161b3476144298c1a279a085c9e70c1a27ac4f388a1122e218c48c8b5f171615c404580870c5a1b3c08589cb08523d9405380a50a422c6c2be8c77020e15747954f658c7a3a3433e8f650d3a15c47b5c211139e1bbc67c410b93d6228448b886312322d7c2b880870116) (q (ReplayFast.packedGroup 6 0x53a648c5a9184e245c56989191732022c04480870b1e376c4fb810b13be0ec429b8caf060a32441c28e67139d324605480a7014a055c0ac81071a1232c41af4c2781160224043858f1bb627dc61089cb0f321d0e2c789f70cca019c36686d5139e0e146bc8c488b1f27dc05380a51e9e276c2c789190f3a0d9c1b989cb01f61a162d481588b1f3d3c4ed80870112022c4fd89e70d0a17744f1853916f227dc332810f015602a405380a500ce01a42c789f30e8631141de8c270d9a1b5436789cf13de0dfc13d8b7f0efa1aec7918792984f27ec4f987230c7e3d3c4ed80870112022c4f386850bba278c29c85d7171627dc62c867901d23a322c7cf4f13b6021c044808b13f6279c34285dd13c614e45bc89f7021e02ac05480a50b1e1b3436a86cf139e27bc1bf827b19de1d643d3884b077a3cf44ef8793068e042c35f85610921163e4fb8799123e245c58083930b1e1d1464887b11596273c1ef89d706fe34ca2c7c9e713ee3d3c4ed8799122e0e4c0438089011627ec34285dd13c614e42eb88b116f22e2c08780a9014e019476787210f4e0ef4613871f0ba6173468e8603190a00843d9817507be0c5c20887930702161c2c785651eda10dc33c4c2796f2279c4fb89fb0e421e9c1de8f4f13b61e6448b83931676021c044808b0d0a17744f185390bde17b45c5810f096e1c2c61f87931ed60f7c1f28c269ed7279c4c5809b129a1ec45d68b8d13be1e544f78b1f0ea60ad45734ecf821e1c5438b8ecf1ed61ecc5ff83df159a275a342c8b116f227dc4fd89e7021e1e943d48c9d0e421cb439783bd13e63dec48f891712422c041c98ad311963854342836707f60dfc4e786d51efa275c5668c91062e0ecc76787149efb279c59d898b013625346038acb061a308c5d48d108d0b3d3c4ed89fb13ce02a40538089010e0194045841107be3c8c5d687b3068e0ec430186090f9a03d434289e302ea173a7bdc9f70f3222847bd4f4f93f627dc4f385e91e9e24f449d8b8f16f21e6445087a51ef71b3467789ee9e9f27dc4f389fb0bd201a403285490c02043c05480a71ef60f4418b868508222dfc1b389cf0f3a1b5448c891f16f222c458087a5193a1c844f983b3159a3b3c38a8c918e8a1d6464889ee9d9f056c4f38089010e022c24c8f4f1d9e278a342c9f713ce043c044808701160f7c3d88bad0f661d144ef86030c12278c29f85cf075e3df408787a5193a1c843424f7b93f6279c4fb89d7157a17a408780a9014e02240438acb17ba2ffc1fa874513be18447bd836708220ef43d48f7d925e2e3c4508e3d13dd3dee1f2830d13ce17a44fb898b013625343ce8919122e2de44328ad30f4a301c73f8ba90e5a2b9a791c089010e3c8a7b6c0870c7a27bc3ca8f6d16161672206c30508193de601080fe9eef32b43d84f6d821e1e4a3f6c60d0a4617a42bd87ed0f493dae4f38089010e022c301860913c63b3c2e74f6789aa133c31c4f5f8c7e31626bccd7904653b3e25b8d1c9d7318f43554e838a72278a72ecbe70f613966391863f188a19ec722c3bd040a0d1270dc5dd193935e605480a504fa07c413d4d5d84fa09ec0f882329a3b021c0328d1d003e0a7c0ba4d1d8112019c460817305413426069833501f6274a679c173181533ae3d98ce1836a15f2659c52319bd321e2f987a898e7029c052806502b2055c0618104987716d43d284990e421c525f2cee508852e1627e8e4495f3218c1c98b8492eb151c57c491b84460d2a3eec7530f611ae649e893b11462de436485508d6f2ecc4ae4687896e1732342c71713e5198e0e986328b0b1e64582867c8abb02ac05284550921043e4fd810f0b0a157464345858d3a19443ee455d821e0ec42b8808b13ce27bc2ae89eb0caa11d405580a508aa1ba4248455d93ee043c1d885d71ece27fa0f4c1730771043e0f489f70aba276c33189eb021e1b3c4f78f770d6d043e4fb8bef0f1a07a42ae89db0aca161433189eb085610dc08787870c760224043808b0cfa19e439189f30cb2198446080c301ea166c7b58dda8cc71e3472a455d821e034c0f4858513ee1e343c38089010e022c03486630ca2194c32a865713de230425d80c30b9a166c4f1855d0d0a2572331c1e913ce17a42a4810f01a627dc0348f6f18e6198c2a9868596be3062331c9f7021e16140f489e70bd201a42a48f6f13d631cc5f2892f0f1a0224043808b0a4a1e944f187230b9e27cc679891a821f07a44f389f70f1e1e3431d80690ad2276c2f486871396043c1b3837906f6274c4e7834706920ef4102822913d63dbc63987a919e624bc4f988d708631c8c33d410f8d0e272c2c281e913ce1e342b489db0bd227dc0448087011601a435c89df0a461e746fb891901c22d7c5bc89d30aa225d421886630ca61a1425d810e8cc707a42188437015602946398cf319d6198a218c43701560294218848e8d7327dc5b587870b0a07a43c685970862166c34389cb13ce15a44ed85e90112021c0458b5f16f225d446080cb0b9e278c29286850f4a154460d89eb0e4619c44e98cf313e51a1e2c280a703d2279c3c6856913b617a44fb8787014a05640a88367020e1a1c3ce891916f21ae44ef8597086223044bac6570cc232cc4f546b993ee1e7448c8b5f0a46268c7af8c6a8d0f07a44f389f70236277c72e8ce083d316143c68089010e) (ReplayFast.packedGroup 6 0x8fc3be874513f61aac2f4877f0aa1162601989eb021e16222c1c10f015602942c143b18ae20ec40198b2513d522fe1f28d908b1322fc1118c9a8b07125c24885890b06119c6814be180d21c8401989eb021e1a445f0845513b5339601986e913d532d601989eb021e1a5c6f8834897c300cc4f589e7021e01a42f4872117c231aa658c31d0f25326e5f98692990b18242ee863098a300cc4f5810f17e61a4207fc01f01fd2fce390806913f52d160108174966f0dc44e74b1b820e38d24ebc5e90abd01a603489db13ce17a40448087011627dc4eb8ddb06da157a4ebc06913b6279c2f4803313d602a405287a5125e2e3c3ce879906ce0dc43668c9b139d005e1e180168e1303841b583348d0b0dac64940c7889e15b2034c9f713ce0224043806501162cdc6ed80691396308458d8919122e2de41c98d5f13c61a1407f838d018e1e9c4f983bd13ae33cc1da860307be1ecc4ff468580d200cc4f5808b0112021c59b8ddb13962c6c4f38c2112322de46af8e5f13c5153e3088bc280d301a41c2803313d6153c0348709043e230407780a7014a1a12384c069070a01a401989eb015202943844b37806627ac22a803313d601a4114810f166d153e034803313d6043c0328021089e14ec2a78571076215942b685a5168a03fa2a7c03313d6113c034810f0a9e2d161148b378dda1a5a2a7c03313d6113c29d854f0ada159401080651e59153e01989eb089e153c034810f0dda1a5c67c85a91396339458dcb37163624ba59bc5d70f492c6e5c78c2093e70f0c3d3455d86da376a2a7c069006627ac37089e70112021c0458b4508aa157423789f70b52336422d89df1396376c610891710c627fc3068d8080d300cc4f589e70112021c0458069139e153c36689f313de27dc65a855d08de2cdc2d4845b08d2277c4e584bb1ca6246448b8b7910c61e9458d85d70bba278c64285cc93e71b4c4fb454f939e279c04d894d13ee153c4f7823f06e21e6c48c891f122e2de45b98b0115a62fcc35686af0f4e1e943c089d30bda17bc1b0835d15ca06d44f989fe97e7279c1b8879b122e0e4c48f8b7312322de411f898b013625344ff87a516761e9c2f685ef13a62b944f987af0f620fac74e49f39316026c3a987511589274e15a82b104bd153e2a789fe924f1b74361454f93ee273c1b8879b12322de43d287a7010e022404589e70bba278c1de8bf30bde17b42eb89f7139e0dc43cd891707262cec431891f16e624645bc803313d6043c4c5809b129a1b7459b89f3124e1d143a7874d13a62b144e58ae5056a0ac412f8e3d0a9e08dc4ef8d691759249e01989eb166e1b744f3808b00d230e43d789df0c061e544938c5093a7279c01989eb131602ac054809b129a1d143a788850efa274c07d8cb107021a3c1a64d09931a3182019c03313fd33be0f9822e99a316a42b44cb193ce175c2f48bf313b603ec2b64c91853e1c5a624ccd10f4d30ae00f8104984f0e0c2d480fb0fd5307e5c58b991d692fce4f38089010e022c2f485dd1d06276a47ec45f1d8122fe2a1854111811d0e01184588b1f0c141b040e98dca09ea019c66501520294044808700ce022c4fb858f1bb6309c48c891717322b4c01986cd0daa1b3c3a189cf13de272c1b9830501d20ccc64983bd13b6153c1af836107be0f9411b89d704ee08cc04c831d0765153e08381111612277a074c0330e86272c4fb86cf13de1b544e786cd184e245c569810f015602a40528205189209dc11b8c2b0222277c425846f0eb203a424a4033984e24645cc808b0112021c2c78ddb13ee026c4a6854f13960de45f989cf042200cc3bf878318ae1614199833719260ae4269841901ba35ba019c8bf13de022c04480870b1e376c5f989cf13ee153c4e5837913f600cc3c088fd18ad00ce4a6809b13ee022c04480870b1e376c4f3854f13960de4613891916f227ec7558d7117162fcc4e789710fc23aa41088b9913160cdc45980d5006522fe4fd88bf184e24645c5808b0112021c2c78ddb17e6273c5de821116a2134c31e854f1396279c49088cb123e2c045bc898b013625346b88eab1d5222cc611806306162b8c44a84150d521d446f1851703a6184c31b48bf984e24645c5808b0112021c2c78ddb17e6273c5de821113ee2d44269891f16e62c042a789cb06f218f478b88bf1732248c3c1841906660cdc15c80dd01aa307c39189fa97e7153c4e589e7184e245c4318393021e2fcc3088bc30f5e27bc3a284fb0dca360442589de97e727dc0458089010e163c6ed89e70a9e272c613891916f227ec7558d71122e2b4c1c9809b129a32443968ae517e532be3a987b105b23ae25f9c3791316026c5f94c9193ce35c41bc898b013625343d285ed15ca2fce1828c011dd9153e0458089010e163c6ed8c91195e0c144ed8129184e2484465891715a60e4c48c8b99171627dc4f3898b013625341b68b3b17e60e144e78211066e038c06d854f116638dc3ff8813022e075c74d8b9d15892fce4fb808b0112021c2c78ddb06da0c14613891715a624645cc80a9014e02945f982050422273c139823706ba0d841ef8107082235b40a74caf93b6309c48b88630726279c3068e0f175a0d5c29189e70c1a309c48b8863072624644c5809b175a1ebc459863d0c7e36da5f9c3050152029c0528d25066e0ef4069841117e6))))) (q (q (q (ReplayFast.packedGroup 6 0xd745d488b30d4a29d460786c30c7e1b745394f85959629f27c0c79d15730d9c29b853d0a7600943c8836d06e60dc451b8a09144203ec55c429b8536006a7a3cf47123222c448b83930a6e3e041de853914de2de453d87a90bba29c27c0c5371f0229f27c1c3f100353e0629b853914de29ec53887910a42177477d4f7f87aa0f4c03840a58dbe029224dc49b15cd3d1e3ce853706da28dc1b3837314120f447a34c0f8f622e346074df1875e37c27bec367069236527bdc75b0eba00627b6cf6d0cbe19844684f6d8e2a1c74173875b17113dae7ac8a270da62a627acc6cf0daa28a27a4ca9f0daa28ba019c0331e910af601982bc9ea300cc7a84f5780663d5a7a9c0331ea51cee019873a970700cc5c14d55806635526a4c0331a91361e0198d869a8300cc6a0401b8066006a00cc03300310076019801c906b00cc41a4d37806634da6bec0331af92c760198b1c962b00cc58a40538066014a038c03300e12ba60198ae89eab0ae47794ee78a463b9c3ce4f4f8a4e14a457f4ad78da608fc56b879a9e7f1b3c1098b1f05720cca79ec6e30ebe11b42144f3995123bbc55a4f2d8066021c00c801d003601242144f258c7a1b3c33c4f23806617e42fb8070886318fc2184eed858608ca40bc033003a205a767c03304523aec34b84e51ea13b163c083609d6b08fc5474eb18f0e1e246f64ea180663d52009c03300263b224d7c2c7058a0d32409c0f7070226ba0c2c5230aa618cc73581850256075c07287f910253a7e3cc891710c638d449088cb072624645bc8b5f171e183429185e918721e9466f85530c6633fc3d987a909a604ac16e82b91cc93a762f48c9c9d27165c2d085a702412e26019801d17113a36745859b0a6e150c0804e8b818604826bfc1cd1afd2e6e1b4823f0da218f4108867d11a623745908ad30fa6214475c86ad06ba0d8478b825f06660cdc27d81b5056206246888b9a9d071e2c3c786c7136e0bac1274e818042007c22c806f046539e62c287990efe18f471b8641122e220c1c9886308c5399e6458eb89cbf1c7438a82e7054138b6019801b003200744674dff8e2a1c6c3308df185ca0a826f6c03308aa395434886971356139c16280708f871e3c3c681cb0f853786283842d0971376601184b305452cf63738b3c9b6f0c7c18e890c987f070c61f4da78bc21e926cdc18915c936260b583b89af31b3c51f4d6d88d6165a6a6c6ef1b1534d63a38a40966f1bbc59b4d33847e090410a4d1d823e0232681c5e90c1a148c49e893b1282228c5778b79119631ac62e857b0f4a1ea478f843f0312117c3978d6699f324ec5654ce587ca0c341b240bd817a0572664c24904f11ed61f288b312761ed2654cca9193932d616183b299430e4c43b87b30f5e16d416e84f7181d322631f8c8899370c345194c8389b612ea639c52318cb3b343d24c5794a2084450e4c518baa17340ca8174988f01ac3004c3f819605d2614c03300323a4a403c80714c2178453f4bf5890e17542e6819509c618025f9c0330036007400c891c97c311d45ecc493092a137c22c4ba180a209f259bc05104f52c9617580878066021a4c9c6d1132510863bf842096370de47404009864600224f3c30513cd23063788ca08e7b1c9c39e46c58f0e23022fec033032201c2214c4290d8917ee2fd806d0bf92b663c08f3893ff00b456c49fb80823b124fbc02d1bd927be01f8dd893d70ddc62b49e786d631924efc09f1991276e4bb8de0939f1cfc74549398da224e24e5c41d1b4d262e2888d34929b191462348c18f1a36223ddc6d11cf1182e3b08f3e8b2b1e546cd45898cba35322aec6611eb10c9620b8eb083db0abc0f6415185c638b2087c1f31e49042e0658ea08157196474f40a98926140424b40a78066006c00c801d120102965fa808a813711b4693408b8066006400e801b132d02260198ba0810f006c6ff40698bd2019e5be87a080cb29ac55a8e3514f500ce4fb803313d601944e786ed00ce276c5f9858880cf01944e789fb13ce00cc4f586ed01160224043810b1bb602a405380a500d217a439080671232245c5af8b9915a6026c18280ab13960e1413e827b040a08dc19b80d30f763592055c08b0112021c0858ddb006627ac0708c930ab2081421b869a8137022c044808702161572033c0690e42279c2f48549006627ac376808b0112021c0858ddb131602ac054894d0f3a0d9c1bc89cb18e6169c4ef85230efa1d144ff8c390c1a24f46d788a3064a154a032cce513f6279c03487210b12276c2f4808b0112021c0858ddb06ee095c01989eb021e02ac05380a500ce01943498691190608b421b801f020a182c48c8b5f01362f842a880e113be14844e585a7092a05442ca87928c17022c0448087021636ec6ed4589806627ac0878bb68b07182c2bd409b97322d7c0458089010e042c6ed89e71316026c4a685550ab21e0c2f385eb1bda0cda085c9f702162cdc0858367006627ac05480a51851042e01989eb0dd2042a1d8c30d06c1042e4fb803313d60ec44ef89ff0216314422a844913b6160c2d58c3f0a4623041c0879d04462f6465a458393ee276c4ef89e7014e0294085879d0b56245c1c080ed10c62c6c0a743b1806627ac4f3810f015602a41d889db0b0610dc2248c3f0b121e4c3ca89ef0f3a246448f8b5f16022fcc75d89cf0da6) (q (ReplayFast.packedGroup 6 0x294c7ae8a1ca02b296c18690149adb1ba46b64c0d981a2882818cf8d0695402600089529f8f40245258c6114092d365a6895e9adb0e941ef86cd1ada14e48188fc702e640dc2e68603086e400281bc849084e024262bcc57146534d669a8a3ea06b0db452350019fea1ecc49e88d7171e4002819caad0e8e2a9a818cd6d1f8e071480f8539201940be11882c89adb0e946b683df086e1b348158487086e1b344ba85cd0a8a2474489890f11da1b8c3cc9011960a2302764d01120421ecc49e8b8f0f363b226b6cd6d090e403c1fa502d8a8a151c048499f803a00644cf8458a057180c7fa87b3127a24ec5c78b790f3240a65348a9d15562ac474e8a929adb121c1d290290ba635b42e6501f818a129a6b6c09309161224814809708f60f7c21b86cd0dc61bbc6898ff707f60ffc1fb862d205616743c5901f1fe6035c6b68a32a057032c08584a702b140a62a28547011d408665d8ab4a03f344c1ef84370d9a0fec1a28205203e161480d5013840a16127c1c22105910e968109013074a408c7c1502789123d8a812c93d171e4012810c3a52026408c810801aa04707340e28c0aa043408404990130a72007c2448569094e3f1a810c661202d404e3749012a03b0a641015013a0260e94243901d039a3e0a80fcaa1155e3f7c559501d8ba205c47c1501b944e2a6454d8f05191631ea809c6e92025406606b900514ad405e17682e50e2d40565188ab3148e0ddc5188aa915ae2aca809c3a500461164243900f00da007c0ba85d10ba614fc3164ff79fee2aca808c8d315ea0e4c48f87b30f362aca807c1cd038a17426b6c00914b228745288d6d14a9335e1108070894f06440ba43a5894e14e41d28095003e335c0ba8191201b12242b44bcb860e2f2a591cb230f31402e32286aa9d6b3ad451250099496148c5245003891211ec2cb4feb8f322aaa253c6e9094d3f867f08a62894f0e9404a801f00461164036817508b201bc036848707be10dc36686e30ba2174c30185110f1a14847ea90030a250e9604b831d074a335c1d784a70cae1a3437586dd1fd5401e689867d118229041088a2aa0073f947fb44a7894e14242ae86cd086e3fd430183df0f6624f446b8b8f200540166ca879aa0071b3421b855d20031e64764caab153a32245584c6987023b22253c3a519ae0e9c0b583af0a721b342e684a70a0e12d424486e30dde31a26b6c72313d531a6038831d086e35b418e82ff0f2e31a41644ff795562a745528ab11e0a2eec4604ff595662ad43cc8b05197535b66898097012a007c1ef8d6d0b3215a43c3812104a603ec1018ff3040a3fd45558a9d154a19f45dd8f049feb344c6ca879b1232245c5c583930cfa3fa43d84e699cd22aaa7f4ca9b0e8e2a621d2c6e90749144e5598ab514da3fa454b43a5863a008c21b86cd08b2121c036806f0aba1b8c3778ff70f1a144c2e383a5046a07cc1e883b8874b180c18e8389012e007c1ef83a51fe23fd21d2c31d074a3faa7fdcffb148d144e01184870eda144a7f9cff315693fde2ae85d30b9a0e9c30186231fed3ffe5598ffd8b0a2a827fdcab314622a847fcc2110b093fde18e8389003e0f7c7fa879718d23fc27facd1317363fcc3d9893d11ae2e3c3cc8aab11822a727f9cab314622a8468d89eb148d3fc61a58ea302012e6e54f89c113f22a9c5178a45060a2e6a7f7cab514f6183454a4fe39fc629ca7f6ca8f0c1a29d27f5c2530405344e6898a9b0c8a2a627f4c5e919bd3f9e53c860d15253f965f387b29fc718345464fe18bd22a327efc63f0b093f761828ad68a27173429c845909be11ec2894fdb95723952752c7950b3937d6752890907d637d27ecc72d17a70ae457347cb852e3f5c038816b166a0a7414f87870a7e1c542ea85d30e42180c31287cb057a3e8c00e801917e60f7c4928bd312293f5e14b878700da3f5603884af1a81362618b87170e6e35f47508d889fa71b3c75c8fd196b21e6a343c5450d0d3f3e1f083e315893f36114837f06993f2e11e874b0d553f2611d8e849f47006c7d140e9860203a2684c8ad10aa34227e3c53919ae21242e948478ada034c4234fc5888a124426b84349f8701c47c6859e999308746644fc189c63e3218ac31512113efe3c783489f7b194436086cb0dc2093a7ddc5a51ec53ee6112834c92b303ec4ac4fb7823616827dac46f1f25029632880a49f67194436f8dec9f630f0c4f9886907353ebe404815c9adb168c6b64fad85ea09ca7d5c47100913ea659286c69f4f1974365875f0ec2006a7d2c4710d953e8e00c801d12213e863af876118513e7e41287e09f3b12dc72f4f9b88e211cc00c80489e5b007400c801b00491ace796808b0d661e342d04f998fae013a7cbc65d0cb601127cacb791abd3e4e37384289f23088c1a44f8f84563d4434c49af935e1df25d2cba50c69279e6318c9313ce17a42f585e70426330a335c74f0cd5167e07b83468b3316642cf477b8ef61dd41644f8d87ba0f6c0384f8b8a4a17646fb4f879f0e173a7c4c53918163e1e2e6816b095e01c27c2c78d0a7614f422a8025043f087c34b4cf18e8e33c43e84f81843a0d127a3c2230d312ae655c853714fa3d1c52583e50a6e3d1c5258f81122e3e1411b8ad31b213e167c0891715a60e4c48c853714fa3d1c52589dd134a1e24290878d1f0a1d1418683e5138e) (ReplayFast.packedGroup 6 0x34b408790308543004c21b86cd054201ec25784870dde12243718c0d0ede1c4464d856901fa03d47c680711f060232606c013054201ec3718489095e1bbc24384370d9a15a464d80fd01ea303264dc0d714ae294450e8c571466294c1bb8ec885431bbc1504bbb87860e7a4cfcfff1b82295c54e867d17762ffa150c0130d9a0a843a2875d1ef61d6c00d8fa311a2244c4cf902d0c060dc467b42a180261b8c23d8489054211448168569164212d480c8c9b0e2e1e1c31690638b3a030c6914c9b8ad22c8425a901919360a4400c8fa3014e38b4468891301ae3d8c6b982d0a0c30f9456b50198cc20a6c38b42a188b2121c036806f0b9a174c38a871b1a1e032c3c386610542167404b862c9d933b243cd4ff78cc20a5438e416582ca05bc606cc0d00e13d7e11f8fd29d932c145a84c9b80e20a84079808e9643173459085d2981b3844046481f860a326a009c4370d9a004c29c853f0a8e2c4422c84870912122c37186ef00da30343019063103d30362e88175187e06ec7fa8f5f181a0e040ab4b21838e407a40fcd131542296c5598a7d156a408468d8aa914620c34469823f06e2207c5908ad3191326343564af594ae2a745558ab10e462ffc5dd8c1292c33b243cd905712322e2c644401392c2180c21b86cd0912122c37186ef15ea419c2288ff51fee418480c879b01f60d9c009896d02aa0c640225067886e180c57a8b1108b2121c7fa806d0ba63fdc8308d0f187e1e6c062836702a92bd657a8ff720c235cc3cd506599e22a92831cff70f32418648c891717160e4c8308c890f65415e1f28a5899130f9464449618dc61bbc2458489086e1b345fa90570bae158c5978ff720c63d7c606838102b225b44b04c0d9fee344c60650638d9a10dc2eb8b2f08a211ec24490030b321e2c083906306ce35cc0098d94a0c71e6c48f891716022b4c6e48f5c965f2a845578ab520421ee464e4af59566408450c8af506e62cba606cd730f32246448f891716020e4c5698f5d061a0f945ff8dc9116615d4606506194b22a9c556905f8e8e2b2a644cc8914a1417618683e51a5e2b2c6e489c71cfe2e341e38ba9007a2b9a644cc8914a93fde52b83e51fed416e1088a44a0b300640ba50578b9a40b404a8848a0ab235c5c788c11fd5413e54e8a6314e63f84659504b94ce01a45484fdf84223f7a1d1c3a315bf0c5c82542e185ca0b8416443a595be11241d250498f2a165a56fc3a5088e2b7a815c36d1479405e14b871c95bf0e942a28bf5074a10ac21b81cd15be405c55f875b00392b7e1ef86cd20550e9637783a487ef2a8c7ee8a2a874b412422a83a520923c8c2b1853909120fdc27183df086e1b3423d86e307e20fcc1e982ff15be0c5c1d3904f040a0aec110879707721e4c0b9863b20a723b42c2891295bf0e245cd9053052e2b7c81750539a263fdc7f9900520362464828cb8b200d413e79183d3062e0e9c63482bb0772170c826c10b0b31412e18e8230874f0c5c1d35049874a0eb63748b1087470eb41d182c8a08f295c65e8a42a08b0dc456b504181ae296a813ca6b0a4629ea80ac78b06320c6c69150139a6a2b2a7e6ca6b196629ea73cc19f03420d2a6b6c09520812d6e525811114091c367c68fcc87ef1ba41fb83a5204e404c1fb83a5086e12242458d6d0ac6111c3864adf852a006c3308ade8e1b14e41ef86cd0dc61bbc3cb8e790eba0fd40e285d50e1a411406b90152032292c5ad8a4e9cf33c8c29c83df1c220fec1ff8159208e0234056896d01ae40544af899d14a2292c5278a5718ae39e2823c3f5202e410c04781250f1e1714068504592fa18a4046501387ee0e948099027839a170482183f4a02714fc1fb847b0912165c2cc87870392400680b83f49cbb3e341a343f787ee180c1ef84370d9a40021fbce5d0a720fdc81383f49ebf035c52a8a5114b2295c62b87231ebd0fde1d28e5d1e4610dc17283f70dc6344a1fbc6cd1fea0f7c37186ef1fee406c1fb90130ef5410604b83f4a077007400d8019121e23b43918bef1825409e04a81c510921752811c8db15ea229c48f900f8f3229a46358a789cbb0f7c21b86cd20560e946b6cb110a8a121c01085d5032a07140ba498b8ede0b221d2c6e90749241e30387b0874f3a841a543a5a01e408c4c583a7120e40ec1d283df0d9a111c8208910920f0fc44c543a7a01e408c29c898b1ada0e9421b868712ea3e24605808f11da024414b83a71cba1c5c31d86ef102e2344822877b15ea08c448f90271ca6241a72ec911011e02441ef86cd0e8a397440b50458d9a19f4102877aa01f262c6b683a507be121c8078f65208a411c1d78511003a180c366903e875f1c5438d878d075e174a823c2ed157e023a822c5cd0ba21e341d7871c93171ba44c54f6f838a02342a385ce93173dbc1d28d6d1316408c1fa502d8a72173c80f900c9edf0e946b6898b204614e404b82ed202e2afc3c3808f091211ec2b4901f0186302c599862c9bff0dcc5074dc18f32161448b8a511b822a824c5c487201e410c4cf902d0b9a262c2888f6f00de37fa4cfc487133e00742e984590f1a01bc72f504385da363c6ff50418c063f94489503f92263f94488503d92ea40dc2e6503b803214247b2c5471ec9328e7c6831b19451bd67828a53060e0f0c37a89f2a0732ab45538c7b145d3ec61838fb09ebb))) (q (ReplayFast.packedGroup 6 0x170c2df86030bae0e9421b86cd0a2618947938b2f0912122c37186ef12c2175c1c482bd0faa16740908b9b02b20d9c6878aab154a2a743a38ca89a1f401467b891920a23fa2289c0691a162bd410086030bae10dc36685131a1e112481b90230dc623048258fea9edb3dfc1db4f27889208026dcc7b9086135665be879895eb080421580690b8210dc3668abf05421d1457a8d0b0c06175c28987af127a228c5c7900e9a1f3f345584d0b888e080603483a50026138c10086e908b1080627185c3057a12242df8f231a163af418f82009a170c7414983ba95eb188c312801c8ac70c5c3c943a9a0de2a420fecf7f0ac601c20c7c0d714b101a603484270a8a17341d2806903fa109c21583a9089215142e980211a1e063c03d8f27086e25863018f070d9a0d9c7fa896115e9262e51a8211143d236e088858e83fb01a4213842b0752151403d85d30dc605ac0fe84451efd172612882ee83fb0e9421b86cd089207f47fa8317076609fc2248d13086e1b342e48ab115562a9454e88c10e461d1c46988ef0e01172618b83b3088a180c21b86cd00e20a3c00e8623088e412c3cc41fd8dde07f22c9c5e9195507f62248d130c06008c21b86cd04623fcc222844700e21dec147801d0c4607f22b1c28f1ffd0ea62a2807b1b720a8400e42019a46270a034c6ef0b260e9400980690402158c37488db075a1b341d445638aba172420143a9877a0ea42b18f6512262434468900711d9158e3c785c91a150ea62b184d90ac6172430183a907760a5c1ea80708b2701a400983a50d061bbc2c94683863a35622c9c6e9040201a400983ad074a10dc36685930c761e3c1d983b51afe1c4c0b98f6d122624347fc88ec8b271ba423d8489040201a446d8013075a0e9436686030b26172424383b50ad21e2c18f90631385164e7b2807b0e2a3db4489890d12221d1482d43a9863e0ea448989111b2a41c438b45638ba60eac38e4403863a158a100c6ef040201a400988db1f0e0a5c1d283d307662f2456f898a8403004c03488db1f0e0a5c34187170d1a262c034801311b60f4c7c341fb94521d1c51540698dde1ba41d6801311b6164c6fd85d302d601ec30186e308060c7468983a5086e1b347f9848b00d20ecc0fd89510526080480e80710c4611440fed06b206e412c7f890550f3224bc5558a931d3a29a2034cdfb0ba60eac1de8d131fe605ac03d8603063a007c21b83d3046a01c4228810503fa1e1c101823700d2419481641fd877a180c3c981fd1efa188c00d82f905de1d143d7893b16f240a481287ae9efb344c835903720963fc43cc906d1555164e0098403063a236c1d2907505260f4c1d9458795a6163a201c6e311b6004c1d686cd207a180c6fd8f6512262434480890f06da24443a38cf680d30ef4301831d0f2e3df42c385930812100c0ab907700d233da83bca4714da28641828b1aa0eb17342e784d902d601c282dc37719ed40b65558a9b148228ac803c2111a493f7e28685110d95093618e865d203a093400d4ca39226243447688d11fbe243a46dc5390dd2121c3c689bf0dd21b8c29c83ad0dde14fc29084370d9a344c81b906b1fe2401c46988db1212229c8168ca3064e41b27f8d05b145d33ee38c87008ac70a7c1dd43ad80260e9418b83ad1fe2138c2b18f231d4233ec1d34ff189123fc2839c31707a231a2838c74519ed404622b83a69fe3004c1d68539074a1b342b480fd01ea3fc436e8317086e1144750807107661f541498297051e05c4489891d012240ea7f8c3ad0a7215a407a80fd00260e9421b86cd08aa114418b8ea100e20ecc1498297122623b448e8901121e404445043ad875a3fc22c3c53f0b0e1732837c5e914cd41b646087b9188941ae81b867d0b0a408c534904f956217a45495037a09e2a7a7f8c6e908b201bc0368013074a40dc7b286ef1fe20c5c11781f31db9407680e801a9fe30c5c1e88ff0a06f0c5c26c84871d421a341d987d5074e05cc2fe8297052640da5a4c0971691406e1f2901aa0d3267c5325067932e29ea4cfc99f154d161e2c38792a0c327bc356505d82223722829cc7b19162b2a7bdca551ef628aa825c919122e2d7c1c987af205a1d1c5538a7514ca3944547502d955a29dc5488e5114cd01a68168747154e29940348a8ea05b412c5564401869210041a540cb81960112801ca59149e17a452445139c2e144a7f3cfe71565385e70b8a6c9b7312d46dc4fff85e60b227bdc30d06e24182764ca4f0c1a292a6e0d05d149d363e0d8815e9a5b0e7c1cd82d50515328e51b8a351ca228ea5a5cb4b12b509b61368410993736cc4f2499794e217a452e40138dd2004a2c4c08b0b12265a606c11313f52c0e581879a962329f45368c6f1431030e0618044933f17a4547496d86fe0d22150c71505ce1c72148cacb14a104965ff8a52823f08941a240138026047c3c68539090e26fa08fc013086e1b3415084e31622158c79186ef0dc6326c092876d19360594708808d063603444b68ca3023e0d9c10282bb0e2e18ec4cf8fff1fda3f9c2c28a510b0a0b4451341258dc62c4479182ff0dde004c3b684e31f1a2c447918563086e1b347088c0d096a17042e282910e2e0b2431d87870f1e08148018c69024a034482942919f1a0a4415d80191f46029c7169031069a244c468830306ce4182606cd8f0e36) (q (ReplayFast.packedGroup 6 0x252458083931196312c657872f158a34442bc8ae51273224476f40d98d9a1e6447c837101b115e630886130bd2344473287a90567224478040d98d9a247c48c8b8b16e615e44fc8a6b152a036449c820f056608fc12f45799242232c82a891917161eec4a486cd123e2c0411e863d13122d7449088cb16f215e453086110c262b146888ae5112217bc28b87a9030e18e22bcc91917161eec366891f160208f431e898916ba245c569839316be16b406c8ad7171a15e21fbc65f12c9036648f8b01047a18f44c4891917162d745af860d0c22184c06c83f719a94156051809f13b227942f48638847b08f43a98eb89c77135433c4d9b852e01c2012c2971c222b84012494996f22e2c39689491e492626020803f0d59220e31e8919171623dc3dd8b5d123e2c045bc82110f6e19f45728c230fc210f44418cb91bd626243df4ad78c7a24645c588f7122e0e4c48f8b01195e2d745bc8b5f0f5a06e475c86a9007e13e456b4c9f93a20ddc6e94ad795ae2f3247cc6e9075a2a6451386cd0f32245c1c98a9f14c626c44f4897312322d7c5bc88f90efe325c5468fe10c22184c62587a90aa2154c56282b909a6366a64bc75311bd23e648f8b0112322de453189b113d225cc37886cd151a3f8430686110c26312c3d482b9193e1d4c0428cd5158a23e459c87311972134c71d4c8789a61e923dbc3cb190d0fde59c8cb8875b1ba41fb8a9b14560eb43db89170726325c55647b794561b343db4c9795461ebc3a98bc312f626e44f8891912422e3c5c58b7911961eec5488cff1ed21d9e2f6876680271b3421b8c97002533be15d8ceea05b383c1ab8ee69a17312c2f48cff1c66342a1d6c3f715461ba454d8d130d9a1e6448c891707262ab451586cd075a0dc43018a910c1a29dc48f8b01145640b451586cd0b46414648b8ad3123e2c0411f86ad06c6116c0838598a05b1b34742c7ad15810eb61b88b8b14ce247c5808caf16e61eec5af897b137227c42d683ad171a2a4430980d9010a082411d88451d092b5e30f8ac5200a2b9206cc61301b115e656b823f061e15e21d6ca6717161eec5bc8b5f12f626e44f887ad075a40b4802c5f31db61ea265cc00f0476118435648f7887e1cb433c45798d5a0d8c2bc81b720090eb6533897b137227c43d686a9205a3a9c21f85f107590fde1fb86e90d9a23dc5148a9920a232e45538977136a27b41918b8b16f210c44608c9d188a083c268818d17ce1f1c43687af0f661d346de83cca0a32a6436685ad0f3224645538977136a27b45c58b790e3210c44608c9d188a0ad4268818d00c6308c4478cf5161a19ac3098a8e99eb13d477c48f78d9a1d1c47b905120aa33d26e8c7af12761c645bc893d11ae32a421888c1188a2c3426882b5031a13cc6e88ef8a0ab27344ab8a2f0f32246448f891717162de458083930862230464e8c45129a32bc78282b509a20634753505186e24142704ce09083a1184250888b110539665c58b791cb141463a38f5e9e2b13e42b98d45883e118247bc6e9144e1b346a28c7a80bf0ddc68888f70e66017c79f830b1e291bd60f5870687ef1ba41fb8aa7153e28bc8198a4506ee3d7a1fbc6e90d9a1bd41fb4e77912a39da3f3c3770bd235c470c87e50fc220fc3df828d0fcd40b63cd89170726247c580891916be33dc3548bf90f6213e40dc900581b22f321fbca2b14820ddc3cd891f160224645c58a9b1a2627ac3978aa312f626e44f8902d07ee0f2c56083ed1bc71d446f14f7d9a8a253237ad0050dea24645c58f7d145228fc54c8fc3842210c27bed005123e2c0448c871916f23654689874719ee3df4301904b188a1c8c7f583bd0e021e447e1504b9582289a7f5c71916f232747f58b0ca07f041c09d503d88ce01227c7c06f1f1d40ee529874714a940de07a8efca053070449f4ab78b522ada811c6470d512ade29c8ab689031684240859aa03b0db451a50078a7203f48034d0584fe34127bdc3c3060e0e62765c6491d95235611e88d49ecb0dc450e46f5a00a246448f8917171e2de458083931eba1bd45208a3f18f6286a37acf650dea2a8a7b2d05f1ef51bd61f286f492033dfc80e86031eca1c2c25b8f6d077207a41ef831d12013d967b285d30f2215141dc83b5053e0f7c81f501d9f0e17443c8870b07710afe1e982bf0765403e7918c0a83d30c7c0f44bd197a21ec2803cf230ad93ffe23384349ff315142e785cd02d612ac0384feb8bae12642e64fdd82e625d475e83b50baa3c8c0d08fcd89b618027e1c27f07653df61ef90250f613c9e1c08fc2902f006440b4ee98eba3ba265accb50459343e25a875b0e29342e7aa87a899670f243d44ca39d7a3c8a103c2070fcf0c2411d87e6988f12c400e4bf580de311a5cdc60d12292bd63ea83b905ca0a8a486caf913b524064868901122623441b88fdc95bb2a944a68aaa92c3151400e81710ba90806371801280d32a945168a9d15ba290a009c0130dd201a427184590a8a08045fa45bf847e287a1d6caab1966299a1d2c6450d5907f602480450b31004e223845500d23c8c2fc84e3074a10dc3668013075a1bbc7bf823103fa0ed41d981730526328a0fec38915be0c7418f81fd01222e6c046903b122508c67bf82970d0608c4289c2ff1efe0b22245c23f1455080603484e31a1618040d0819b033e2bd410084250042) (ReplayFast.packedGroup 6 0x205a1d6c75b0a3a11ac28742b38aba05cc48942318e5a23dc02fc7b91895009637486cd075a017c25382b3144e009439087391afa2a7c7918afb147a0ddc3cd891916f227cc4808a50804b080437482b3144e017c1d686cd17de28f406b837714a21e6c48b839307461ba436682b3144e2fbc51e83770f36245c1c983ad00be035c5288201094e180c01287450f620f7c1188c2d9e463e225f7c2b30dd20eb402f8201094e1b343cc891707262fbc3d983df11f22ffc5284bef894e3e3429c86031fc6168c56a856b1e4603d417f8b5d03fa2ef614a8f8296bb197c25b8ffe85671dd4159490182d6240257dcf230a72401c07e900c85670acc37483ad00be129c366820115f628a45ae80d7147e294c1bb879b122e0e4c1d14b5d84021b3455b8a1106f61e6c48b83930f660f7c47c812495f71b3437483ad00be129c159820115f628bc5128b5d01ae287481283a38f5e1ecc3a283df07452d764e6899512ae228448c891f122e24845c78cff12922c041c988cb195e2f0c7b482a9200e01c257dc6cd0dd20eb402f84a7056608045de879901ae129c48c891f122e2e645b98393193e1ebc3d9874507be2bec1d1818f123e2c0411e863d131224645c58b5d17dd0e8e2538f7f0af20e8c11886830f1e0c7c56a8f890e2a12dc4e14afb9476293c10883771efe15e41d1830315f63bf25dec6cd0f3218f43668919123e245c5c58b0107262d744c4823d0f660f7c47c9057122e0e4c3d9892111962ef464d8bef92322e2c3dd8949122e0e4c5e1892111962e3c67f8f68977b0f7c47c8b9b97fe293a159c3ad00be129c29c860305663fb42d18b9b0e723c8c80785fd0ad12e6e36686e9075a017c25382b314521e6448b8ad3072624645bc8fed0b462a3c3098611154e25dc4da89ed0a7208045cd8a5301ae301c55b89ab0aca284403885d706f60aa43d2872d13b636f46cf87b097370804253876d0049129e39b84af0a3e11442fb84e885670eb402f86030d9a0acc39c8f23201e17f45f7863d00263bf2159c2010dd20eb402f86cd05661e645178a250c1a28842d186130c2227344ca89570a72246448f891716f225245808393195e2b1466a8b39094e28746038ae513560aa403844a7872618f401287451d721ec43548f1506aa2422159c6cd17ce1b343cc82010c7a1ba41d6805f0d9a247c58084a71d0a18f448f8b01131224645c58b5d16e62de43d882b301ae063c64f8a33149e1eec6b886131bc50ace3d88745123e2c0411e863d131224645c58b5d1242232c48b8ad30c062adc0b285d71e460aa45cd82b30146027c31c89e497372adc3018fef142e168c1bd905085672e344328b7912921ea41598a0d06f62e6a159c613158a34441598ae49737293c1e38ae5158a06cc6e044a7985a00967bf8603004a0e8c7c482ff052e384481743a39efe3c8c06c823105fe0e8a0b2cc0b0d0e40dc77e8165094d00963018ea1062e03643438cf31f122b547088b9b004903667918297177a1c6a02fc6e901b2017c54c8aa714ca25dc4da89ed0d9a1e64547899f1232245c4908b8f16f20e4c4658cff18961ebc3d98e150e5a1cbc16e8f68971300645c44bbd8b8a0ee256bc6330c6206b468888910a2e10fc267867880bf036437486cd00be25cc4f489b114c62a7c5468fe10f32246448b8921171e33fc5bc83931196312c3d487af178618c415c8753099e3da202fc0d90d9a017c4ab8995139a287c5178a250f32246448f891712422e3c67f8b7912922c041c988cb189632bc5e1872f1ed1017e06c86cd00be329c64d405f81b21b3402f89a114d6258c53087991232247c48b8921171e2e2c4a48b010726232c67f87bb047a2f0c7b44ad1980e36f202fc37100bd220e6fc863680bf18f406c83ad0d9a1e6c67b8919123e245c49087450ea21d4c5c58b010726218c465801313121ecc816805f15ae01b403784c10e6e12bc28f8fd509d21e3c2eb85c311062a543198631035a2b42441c91707261ecc1ef863d123e2c044c4891917162d7449088cb16f22e3c3dd88830f52342c1de83b5149e0f1c6de4ad7922e0e4c3d983df12322e2c3668ad714f6188c3128bf31c4a29140c78bbd1efe0a743908bc880bf1b3437480d90f36245c1c987b307be18f448c8b8b002633dc3a283ad00be01b403784c10e6e12bc28f8fd509d21e343c786610cbe175c2ea822f19fa24747ee905699fb18f43cd891710c624645c58b5d123e2c044c48cf70ea20e4c3d9902d1242232c5bc8b8f11061ea468583bd14762454062834a80bf1b3437480d90c7a1e6c48b886312322e2c5ae891f1602262467b87530ea20e4c3d9902d07be24844658b7317320eb43788ad7152a29ec29f8e25148a063c7f88bbd16a21c84269843d0462017c7c381ab19f938961ef88f920ad2b5e48b83930f660f7c31e891f1602262448c8b8b16ba24844658b79171e25243dd88831a1628ec47c8a4f1b7a12962f984a491f33a8418b8579876a0ecc0b58d9a81b323e436680d913da26d44bb8a2914ca2a9c3cc8919123e245c4908b5f16f22dcc1c988cb151e267c62586110c261ea4396872f0af225941b882cf9c4a1ec416782d904bd259610486770ab2337c0c48c408af326d44f68d110566276a06cc8f90d9a03644ab8995139a287c5178a250c22184c3cc85e91232247c48b892116f2)))) (q (q (ReplayFast.packedGroup 6 0x5963778025043614e42a481c514b62ad43748aa1155218f455986cd1462035c1ce8711143222841bd89191716004c3dd8efd01fa0e3c2538f8d02c90e3e54b8ab516f2301c38c8ab3130e27f468d8aaf1fea040c3d285ed0fc221f419284410e0a10641c788b282cb35f40b247118b523d8a1cec6e9004a035c5188539156a2a84554863d15661b342eb85f91e460bfc1ed87991232247c48b8b8b16f22c045698013193a1e9455b8aaf0e422864287837b062a2ef4488431594622a8407a856b0b460c344c98a7c843700940e28a5b156a1ba455986cd14da2a5c2f4821a86270dcc50c421b8f3224645bc87a90dde07a654b8a6d0d9a2acc3cc891916f2301c5508aa90c7a2e2c47b898713fa0f1461188810f4a247c5808b5f122e271451889651ffa10f40f4823b06262fe45d78ee509f6148c23041e99bd60c5457141c5804a1ba45508aa90c7a1c440f4821b12ea07143438f7f122208f639b839c84371bbc7f941e9804a2ad43748ab30d9a175c6858a6d1e4617dc67e83d30e720a5c11e81e90a261dbc488821b15be0ee2685c5d7004a1c441c48ab50dd22aa45598a97206a1f9e55086cd15661e6448c8b79193a18f45c588f7123e2c045b98917148e27144c389fd1d561bbc5188ffb042210f478b87e68e230e240128ab50dd22a84554863d1566261c4fe86cd06460c5c1e8871120e628645e381c51a362abc3778a31152e0dec4508103123231645c58b79056a408464e84d10bde3bca5e3caa90c7a1b342eb85f91e46228448c891f17162de45808013193a2abc6208d7d052e1dbc1dc471187a20c8c1c48025156a1ba45508aa90c7a2acc4c389fd0d9a29b438881c51a362abc60c8b8b16f223dc33d8c9d188a0ad42f98ef28e2300945368ab515662fd438883710dde28c2388c6ef0dd2009455986cd15522a843cc8919171628c43dd85d716f23274557863d11ee0c8c3d48389130e27f4779817b1afa08f42eb817b031201c46fb84db073a1484388477b852608843bd476f8b8a05cc7fb89108e232f1c48841658a7217342578c0b0d0e08040b2876f0e223bf481b85fd1f0624420e2c9750d0e244414f831d0d060ee40e2816b1afa244a67ecd1b19a533ce4898fa312220a740f44cb9863a0ee2172c2e50769329e1c68efc993f00747574c8b97162e646f788b286570cac5914c678146027c31c4c5b8cfa134c3994c418a7212dc287816b0bf2174a5f7cf7f0af12d761058d2c966b0cac2aa4ad1937e2b42012c6ef00491cf639e87b91d552bee2ac855101c6310206cc73901b12b761eb8225062e0d124dfc72f078a1e9a4aaceab1845244e3308d0f1226006a48ac0230cbe3e72489c75d2031143e32f84b7086a319c6a043ad949e32f451d43a38cbe12dc4aa439d895e1572159c9250bd2245211ec65f096e343c774896081b30f5c17e8297044a0b22012c775004901a60d58634804b08040128a2d0dd22a7455286cd0b5a2ac4034823d01b22aac3668fe715aa175c64e892f11c631ea11ecaa515561d1c4fa897f1ba21ebc6458adc81b329a43748a9d156228b4366897f137a27d45528aab0e4618f463d88e117162de44c088c111ee327421e85f31e2501a601280d900d2035c52b40698dd2009406c8a2d153a290c11e82b30a922ac41008aa50c7a27d44bf86cd15260e8c49e893b11ae2de403487bb1ae225c4031887f0882106418288968567129c100860301ae3f9c52b83ad1efe143c3418912847b009406c8a4315621ba41008a9d154a18f451689f5137a25fc3668a6905662a4c06b85e90462017c52b8afb137e228c57788e3047a0e744898a790a46340c71a857b1c8e3ab43d981b513f5244e29f8b5d122614fc0b9831f1fba2cd41dd8625053a006256bc661063a361a4dfc8c9125e24f46b88bc30f5e018c5728753112a2b1428b83af835a18d2159c2010c06035c7f38a570a7e2d741d6850f0566244c1cec55d0d0612bc7bf42b3863e3f7206cc02515621ba41008a9d154a18f451689f5137a25fc36682b3156e285454980d914ae0e741d78a7917fe24f449d894111ae238c5bc88cb0f7608f460388f90ece12060318ae5112a120247cc75108be1aa2240cac50a2e316a1d7c4a71f1a14e42d18b5d15aa15ac79180f505fe2ef4489439d8a72180c7f385a316ba2b5480a856b1e4603d40fe8661052a088470882030eba094a06cc4a7062e3a8447c850f096a1d6c06c83ae8567009455886e904022a745528a2d0d9a29a41598a57073a18f424087511786240649e88e315811206549805f0c7a08c42f489f512fe240449d894116f2232c6038063112a1202480c63d152608c42f489f5137a25fc3d787b30ea62b44497893311ae232c56b44819526145c318439d804a2a943748a9d145a2ac4534863d1526017c10082b314ae1b3411889f5137a25fc3018fe70c1a1844309853f07ca0e7403684af0baa30fc2408787137d0e7631e839d0ea63cac11e439d958a335459c839c80bf1eec397805e873b20e43788ae502f6301c1e38601125e24a42e788e3169e056c65c828b07390ace18b83d112022bec47c8acd076612bc1598171053a197c687801c95f72a4c5348ab113ea25fc1ef850f0f6612d43ad8d030aba0ebc38d8a7917ea37c459a49018c063f9c29f8b5d075a143c47c8acd095e0aca287c3f107e6) (q (ReplayFast.packedGroup 6 0x1454636508d920a1d5a845c0fb06992c164508b051e49422617e827d058a1df2843c3831d9d421654f8a4513d628ba0b7c16f1905420e17d841104d20b22840c65b0cba0232680c1dd1a0141fe5558a9d0e462ac283ec24b08510f5e18b83a707ae0aec1dc507b8032007402150798ca637b2684c92f16f22bbc6848d808ecb1d9438f50778126023418f8ebc974f2e9c00d4cad995a1eba838c50d0a221b0275ecebd0775103653e8a47081a2862837c2970e721c5a836c6bd0ef93dbe5238aaf154218fc7b750298dfe40a43d8506b808e01243635065803a006c806505b8cb619748064c47812e02542a28c470b9941661828a3c9f533ea42c44e8388d23a0a82aca6314e62a847f1862ea0a31b1c59286c0a06f142c28386c0a05f1914380502d8f662dc43d350258f161e1c14e8d36857b1e2415e85ce9ff325d414c828f1ff2023a811c653052e1cec38e502185421a4480dc4dd00e11c261828708a03303141a55015a03629424bdc97b137227c4573500f92e626c44f48ae6a01b012402285a0a00f29141828a450d0a285a658c65719610b9617283b89ffb1c8c5204ffb8f521e9c56f87231fc13fde17b827a9feb08cc13c4ff380c621fc2214c838baa320c2e7442b892610ac5ec4fdd844e1a4a647cc8f0f6122ee45d87a89c7338e460d4fd59e2a2e424f3c3050a4631844568b9913cd2bb62f4860d0f662bb462e40319146225c2a88311061e00c27e5c3250cfd362618887be847b0c5c330829f1f9636243ad801b02e20ee411e8ea09297148c4a54fcb8eba0a746c44d398e7e34e27e0c653062e088c0cc4fad80d608ac58a4f9d9d4201c40b58af49f23147c2484f57862e3a847ab8347045603dc03842018d3208043494ebd9d7a0a8a7c4c45d20451f5e3eb8c23009a08341324f878bd63e160ea86329f071ecc3d783df0e8a2b5a7b7ca6d152e385c55a8d1b0bd239461828c64981b04546064da9861a36a2364c5e916be2de43648e508b63194c2d84cbf96be2de44598cbf15f931f6296845d18f93da617d822717413d8e07185eb0aa53d0e2928f42862b00b418a4ca38efe328a442c74f11091ace3ca86b290270f744094f2b8dda3caa719cdb31c653d0e0158f42890336cc24049e786d6279a6dfc74d1b7d263e369898e884301042104d319e7634c2593c0a1164d2bd618b8af48d6730a4359481380d6204a7a9c6cf195d35d618b8d748a2701bc2894f45839a3dba798c6451f953cae29b8f849d07008c7414017860e005a0b2c79102c90e762fc839c843714dc10d42078c92081a5ddc3071775249e32889269e531b3c3cf4b3d8f2a2cf263bc37718ed35263308d4899eb131467a4f1386323e426ecc0971bb13be62628ef8939f19444e74db7862e36da781c1bb1e893c062138f2880670b1c0194edf860e17a47668cbc97430e145d04eaf8c1a3582756c0b11a593a1622d8f02959f2b3c52e4e5d9c6a08a413c4e3b850e30c2629c52f18a538d61118f529c5b1d1c485893b0f6109e613e827905ee0952150c7410d210406150810f0e3903160628191020138966e48a3095fb0c0c3c18afd068d384606b8a529c1b38e42a84e0b87be10326f8c2e904a90a461488aa096fb00645be4def83e2011a6f1ce0d1441374674e87b91825370649787a69b7b0f945244d9f94fa1d1c53b4d879a6a291a6b7cfe915410da61b48a429a9704441b7836098e717a46394d0f84561a62685c19300e133f62688e3a99e72fd42e74cd185762b82651c6470c920d6c4fd8e0b0af506fe0df81c902ad31361bf821d069931061bf8e5c98670bec2084bc7949216fc6c84bbd9bb60f0c716477b87ae1dea4c7c91715a6247c580891906e208fc186898e96fb006c00e88ec8b87170c65143598d5a0d644844adf87522ab255bd059003a31321d6c6310759270e035900693271e2c1a343f78a8a0fda4b2c11b00890e7607c839c8fcf179c2ac476f85c607e412a45c791c61f42287c5a90ac9129e3c18552873b14e4668438f844a01c218acb790f4e0c9c798421b8b4e256410d84472029086e4ac87111f8231a2101c2471f5907a604c8272838b0db46194199853e080a0c2c19703320d1a0b2c78b1a964052009c6ef0025009605a80e68027009455a81650dd22a84554863d15661b34518818514b6035c0e285490a720e743888a1911420dec48c891f122e2e2c5808ad300261eec18a8ad51dfa0e3c07e84a71afa143c7c6807113860bfc5de41c5952e296c55986cd14da17a43cc81e916f90616374802514622ad40b2860315422aa431e8ab3130e27f43668a97030a15240e28a471fe608441bb89eb094e1e6c390872d0e5e3dfc48c891f122e08045c58b0110c619f4620821b14fa193c61a8d6e8437188c3128cf2838b2a5c1c4860315422aa431e898713fa1b34191831707a241cc6bf8a1911420dec5e38919123e2e3c5c58b791602004c3dd903715aa18b42848511038a346c67f81030f4a17b477941c598822c4c48841858712059430186e9004a2a84554863d15661b3453685e90f3224644908b8b16f2232c0098c9d0c662abc0c28a4706ee1f9a0c2c7991242232c48b886315a6247c580891916be0c5c1e88d7f030a171c0b581731afa143c4898910830b0c5c1e88d7f0646180c3ea83df07e20dc411f8fa306c6188c0d4818514f9) (ReplayFast.packedGroup 6 0x34c6b2858b04ce074426f8bed00a243242d485a705ea0b2c1758b49071e147c3be842f085a1c8439b84e70b9a00c46c98e85100e1e944978933171e232c31990aa8d77080c0698119070a10246b2458b82320e146b2834d080a2e82215c301166d080e13c85a70b520e14028820308b643241808b37046e10ac53c8a750b1629ca215c42b14d22ac45498fe70bd2252a215c42b14c629942c5c6cf08cb22845ac8bae8857148c21584652156148c232858b115a2d7c2a990690bd21b3c54f458ba0aa18bc450860d1551119648c891716be218c2a990550d9e41a2215c7991232247c48b8b5f1602218c2a99055175e41a2101c4df08ca080c04b842a89bf04641c280f703be3592232c09308571bbc18082f5870a42b2101c38500a2080c076801917da0bd4377827b164a147c86642038dde01441c28203071f0e14028908f00e20e1402883010a3e2cdc2488445008d09e608c838500a2055421588f101da07741c784650406162c13c84df04f2119408c88f103ba01441c2815501f61b9c8598ff7003a2f6226fc6ef1d86124c26f908f00e109e6377811911e201441c2815501da10ac1c7846503ba080c2c5804908d23b0c13c82250b1b147c038458b8b32119c0fe4465823201441c2815501da1bbc1c280510602147413d8ba1092a07c42328046871f01446a6811911e20774028838502aa03b43168203207a01441c2811911e20774101862d02aa03b4215838f0b15080e10e82030035162e02883850232055407680fb0d8a011c59e86ef1cba2f621c7c62d004615043628ea50c56004c13c8fc5071d121623384650c5911d611282fb0dde2e82215c38501ee077c3f541198dde04620a1c127218e154a093c5250a4629ba08cc11902860e140288127012a04740ee8e5d184e10ac0118be08857050c1c2812703ba1fac08c8051039209e41a18b7e824f04640a1838500a210ac7dc8475185211ac093801f04aa2d8223ac1431f72162c08c838500a20bd45d0827b043a11d408d84670b1a1644806442b8232050c1c2805101f603b407b813f090a030c215849308ce049a242c023043a38d45f5801b024e11ac5ec442b818611147c6807105f6431208cc143070a01443738cc91fee0464614846d1f72125424980fb01da030c28284490856212c09341198dce0e140288cc9028604640e481dd011a1fac23480f7092a124c26f81479f1a30cc0384143870a014435d86e71992050c04a81471f1a12147c8414380a20e1435d86e71fee050c2d385a91852433c3738ff7185211b438681270042116469e50cf8d761b9c02884850a313fde1258ff69f23046404684691f21051e0a186bb0dce162c1c280511992051c1a690c1185204640e4808d1f2e104423482670d8d14662368519092112160a186bb0dce0e140288cc9088a139402290bf06023e84242470d8e1a114c66c50cd8922432e272877c9d0b2a9c54f8ab114d629ec54a8a89114217643028e84a1931bb472e46bb828e0e1402883010dde2cdc5d081f1218a3e341c280510dde147c35d821d09221394180877d04f60bac12a50c7900e176454450c5a182095413d50c1812e024c17a827b011210427dcc38500a21fac24a849303be137c5f6cf8d1f7201c235dc38500a21aec08d846b08ce04740228bed18511aee1c28051060209ec5d081f108eb095404b809308e9162e1c2805116c20e143c58349043a264c62087870f12014413390c50fd6162c12586bb0d7e3f1486090bf010e146424884e5090943161c290c38812264a23ac4750042049a2c5c38500a2053c3f5858b0f2d00c65348aa514f200c454950c1870a01440228def1aca101413d50bf823207746b24f0d86f20c2c06a8336999f19446674e859232245c4908b5f10c6232c6358f0d0c6210dc7424adb8166062456d50bd8a4a2a2a795cf2b20f1334652b8017148524566688914a17719443ef50b9846e10a285bce170c1e29f285ac3ed022a0712859c6510dc20e0c767878b20a142c61158692a15f057c6964ebb8dc23aea641c22716293146394872b0fc1243e00e80190036243a100c787040105d600c8c8318a200640ba84ba9b8b19446e25065803241920fcc1f9049d42b659b8ba103e2095278dc36d1e353a4e3f08c230f7e3a4c0898e9aa1572a3c4508a8ca15319744b450a785760a8a78dc3051dcd381e020803d1c0e2692749cd1115c6044c78d4c19916630622c1c02108ce3a4a018cab11556191429185e913ea26f44bf8a9d20fe3a74639892f06220c3c57780310c1e33544fd8582a14b0c347724ef7962a089c038460f8c1e3bda6e7c1f7046513b62f485231232245c4908b8f16be218c4658cff18ba18bc7078dcf0c6218cc27690a4981b148c48c89171166218c324862f181a383a852c1a90256277a851c88108c141f6373907ca14304ec4e44ab79ed61e6a0b7c16f156d3a662d48e98a13f1b8c0094dd393a2374c4e6509d85f609da84dca9f17622a9a46dca7b142e29141bc88da843f1bb410f509986da0dcc5014ca78292123a150c6df0ca20a82478c38511e105d603684ab011a05d2287c5390a1e329a7a5c2231e952c5e1928b171df1425e26884cb0c614256556863f153d424e2348434a12341bc6164e0584563812653c539194e173a63ec64718f9363e6c7839ea11f0bf4112827c98db))) (q (q (ReplayFast.packedGroup 6 0x7400c801b193e3e8c6b288170f3a245c1c98273119e233402180870de21ec43d783df0c061834796853f20ca1e2c3ca83b300260a8c15d909c85a73e8c00d801d00320124043874505a6243c3a38f93014d0b4e64f88171f461e7448b8ad3060a2ea400e80190036359413988cf12322de44668c011732012445c804310ea00e404382d307be0c046a680a700262fcc3a8827704f635c46888205124a0ccc1e48c23098225242bc8b7d0f1e1cd45db42d38e8a205c3ce891715a62bcc796853f06be04241ae8c010726007400d8019117221d401c87b3171a180c3599065014e1e1c6fa8f4f21222492139c8170f3a245c569830518020e4c48c88651732007400d8019117200e45658dc907ca2ffc6178bdd1b221d145d48b8d0c063cb456286b3101620e405381af1e0a09041d08d2f055a0a2a0a7cddb102e1e7418280190036007448c8b99008630a40438f3505a60e141de8333066a08140698273080a053a169c01b003a006448e8f35193e205c7d1879d122e2b4c1c989191bb6006c00e8019009222e401c8c2905a60f7c3d88bad0f662e343a28f2d0c06184c2cc86b3060a0d746d585a5014e1a944c0892485a73e8c64f88170f3a245c5698393123221945cc8ddb003a006c00c88b900720c144e382fb119e2ef464c8acb07ca2f7419a80b105a50bee1908f35070a007400d80190086021c1d987cb05460bec15d82729933007400d8019119e2ef469747cb8de2006c00e801906423cd41c28ddb1aca23347d18043076615e414b84c1095e1f2c32980ab00263fd23e5c297193e205c3ce89170726007400d80191d0a14e461687930c0618b464c87ca9d0b0c143ce891707262b4c4e3891916f235c449088cb117221d401c89250566275c3d4872107921c54732874511bd0c8600c801b003a376c6b288cd193e205c7d1879d122e2b4c1c9891916f222e443a80390f1e1e44181878b06422fcc6b88e9f138e0fac74290651e5a183461c84ed0e8a22144929091121d3a7e3c58791003a006c00c8bad0f663cb4301900c9d0b3cd449088cb122e0e4c64f801b003a006402480391852180c31687af0f662dd416e82b31d01359664f88171f461e7448b8ad30726007400d8019007216b43048b650c561ebc16e8305138e359448e86091242232c48b839312322de42ee8d711d0338546e0c9df0c65359640b879d122e218c48c8b5f0036007400c80491852373466589251e5a168c2cc4d4d8dca3c6213dc01d00360064021808704f609dc1b3837f070a08146ed8f35060a324a6a1c60317fd2fae4518dcc91a31e743cc86cd06ce007400d80190086021c5f580a70da62d844684beb86ce007400d80190086021c1b88bea9a471d1421446c58036007400c804918523cb455c86bd0d8a3a940fe85651a46029c30184570f163e8c5ff8d61119e243c7bf8cf70f661d141ef906f0bfa0ed269ec6df0851346e00e801900361e5c3a28049010e10a436e8b7c99cf3cb448b839319931ebc64ac60d193d309e296864b11652fb63ca80a707a20ecc3c3801d00321d143a3890f17da3f5c2bc4bed959a0f440bb8f0300da06445bf84b9074e339c6774be59e5a30e43a2860d1676006400d801d117221d401c8049010e1e5c34e84290d9a1e6474f8917124a218c6348f3518c236042968c9497c3006400d801d117221d401c907b010e24941598be10f662cec1f58be50f3a22841b38371014e2fae07488d097cb24644908b8f16f2232c67f8c4b0f5238547ec4be1803a006c00c893d12762e3c5bc87991d3a3c744874bdf94da17a455a4045823a046c5d3804496b31e54360878d1f6e416a592c7950b22072c8284adda0e241440e58ea4934f3d0c3d7494b80a6125a403c5951c7a04747d047eb8f060de419a470d8f161e2407e8f408d7b2ae42b441bf8a76113c2b680330d3105be1bf8adc81672de45af852512f21e942a882b90312134c61187c700c61ff443f88fb01660394194816f037e22ca059c00d01662f920b7cb5f0aa2134c723816f15c51aee75b8dc08b1701ac2ff44258cb6109476b447594e2148c530412788ea049c52e44df9a362ad225dca8115121c8c542447d934e29ba23ac1271a8510d63d287a9099206047aa411f823e01c2217c2370b1d0eb62ef8f84871f10542304233900e2a2454a85d914d506fe76a864b0e6105be75483090e62050e32688b281d710b481b84ba819301441c28ff702320c040748ba10492021c0ee838f01d601ac16282bb0586089c84181bf03920fcc2d485a7029e034c08280c91d02050c35e847d2111050e0108601103e07341ef84910a2a1dc40a18d27182218ec7b7816f1b261ecc49e893b1282225c5bc88cb024e08cc535414387be1e1c38b8f451ede364c3d9893d127625044518b79119608cc5358143152908ce40383ac81d7014408c8301070a03a45d08249071e01c411980eb1bde11a422484910eee333a075c38501d642fa1c7c06d00de147c1198453106a41b42484119870a014408c84df00621b9c7fb8cc908ea01c418080e9174209e404381dd029e03b41c784691bdd09e628f85190ebe432a101c78f0f2210d2018c3850406034c018831b0d760d1a018c6ef0061099e5358a7b151217645ef4031870a080c06980510b1608740188b60808f18f462c4031808e09e408c83850406) (ReplayFast.packedGroup 6 0x71456281130aea22cc71b8d1a8157205c46889170726010c05380ab0f621ecc3a286030d66325479640ab82ea376c1e8801d1b6e205c5f988d1122e0e4c02180a707d609cc5f9881711a2245c1c980ab0e8a1ebc30183df02ea010c05387590e8a006400d801d0086029c0a7804904f61b8c76b427b921e205c46889190086029c00e801b00321e34328827b1fd623b2055c0191bb6006c00e83df02ea0f446db8389102e2fcc468891916f22e2c02180a7009222e443a808708521b34159808b1f7a18ec055865911da0ecc1518c45193a0aa40c68cfd1de50ace02180a7003a376c1f5817507a236dc40b8bf311a2245c1c982738f2a2f9464f4175803a006c00c88cf07ca007400c801b119e205c468891715a60e4c02180a7029e2e2402488b900721ec43d987450c061acc79686150c3e233413985890f1205d43788371061a2ea460742738086029c00e801b0f1a19640ba41fd866e0ccc0c482b9198506de84b85508087007400c801b00862472086c371047e22fa021c10d0036007400c8043124a205c0a78b890da63e8c3cc891715a60e4c48f8b0112322d7c45c8875007207f413987b3171a1d4c1b8823f208a0d8c202878106220c3c56c8359036e10544fd87c90aa2230c2f083d883fb3e8c40b814f17121b4c3cc8917072607f43d787530036007400c8043124a22e443a83710566398c1ab8c0c8567205c7d1814f17121b4c3cc8917072607f45e1801d0036006411f8371021a2ce4021892515a6247c58085730d5a0acc29384608567205c0a78b890da61e6448c801b003a0064492823f123e2c043568b5f10ea00e44598ad9082a0acc2a84573924a21d401c877f0f02192432383610f7e02bc1598df683fb043400d801d0032010c4928817029e2e243698fa30f32245c5698393123e2c0448c8b5f117221d401c87ad03722fe40fe8371047e1014560832109f21e0432387c906c21efc46180af12ba37dc1ecc5e90c4107f61f58fa2821b205c0a78b890da61e6448b8393123e2c040868fa3029e2e2440b86d3003a006c00c88b9007208fc1f583ed09f23352086cfa3003a006c00c88b9007209cc3d98b8d0ea633543098c9e8087205c0a78b890da63e8c3cc891715a60e4c48f8b01003a006c00c88b910ea00e41b8823f09f2010c3c08305061a0c441878ac11bb6233c3a990731e6a07f43df8cd507da04341b141fd803a006400d8043061a233c1828ddb102e053c5c4823f0da63e8c3cc891f16021e043568ac10606245c1c98049185211747968b330b462fb40fe820787be2efa021c817029e2e243698fa30f32247c5808917072608fc27c837100862b4c48c801d0036006445c8875007222cc82289c70c7a192432383eb16fa081c66a83d90f7d13e65e1875109f21aba1eccf2d029e2e2440b86d30f323e8c00e8019003641141f288cf07be245c569823f06e20d841c980491852042479a8b750b4a1e2c36281fd0b8618aa103c9c71d96187466a4043902e053c5c486d30f32245c569891f16021dfc1038043083e310a103c783029e2e2440b80bb06e232da021c0430f161e1c40b8fa3029e2e243698799123e2c0448b839307b2243c3c18ad30d3a007400d8019117221d401c85730f5e2f0c3d987450ea60f7c3cb8371138e2ffc66a88cf0f7e34dc5f6827f040e376a2b9c817029e2e243698fa30f32247c58084058f061dfc3698ac10f5a4112021c77f102e053c5c486d31f461e6448b8393123e2c0400e801b003222e443a84051e5a1874297852d0086187c2b990608087205c7d1814f17121b4c3cc89170726327c59d801d0036006434e84051e5a14ac4668013102e3e8c43a88b9029e2e243698799123e2c043bf891707261874297852d0f5e1d4c1ec890f0a422b4c48c8b8b007233544f787bf008616a479a837b1911010e0248043092641e421b88ed04122d42202c01b003a00640248c2916650f667d1814f1712205c1d5c6d318f50c8648b8ad3047e0dc448f8b010da61aac3c0836106ba06d432386af17f22dcc088811313f62b8c6cb88d485f71cd466d42d38dc21944363427b803a006c00c8ddb1b6e3af40bb806b07b2358a139c817120e23420a7c817003a006c00c8c9f1f46053c5f988d11232245c5cc839305f6233c1e88b4111da09cc301860d0c120b4c79688cd0f6214fc8328feb0f2a09ec4874273803a006c00c814f05f6233c5a088ed064636dc1e88273193e205c7d18bf311a2245c1c9837f0f662f841ef8d8303c22dfa169c01d003600640a78c9f1f461d141bf8043010e18343048f2d119a3ed416942fb902e327c7d18019003a006c0a788d1122e0e4c1bf8043010e2b2c1f28bff17ba1d145b286031e5a233435982d380262d82139c119029f205c6ed836d1bb6327c40b8fa3003a006c00c88b910ea00e43ce8919122e2de45cc839315a635944668305029e300413988cf05a60f4c7bf83bd17e6130419987090f4e35c44928721056e308c17d890f110a1ec43d783eb0c22344217dcf230a7212bc61685d30c060eac3d787450e350b4e00e80190036327c7d18ddb1aca053c13988cf119a012404382d305f6243c6a688171f461e7448b839312322e643d8827b9f461ebc1ef80131f46327c00e801b0032180c3068f2d0a7e41943c583b3052e0c04616827b12490bee6ed814f05a6)) (q (ReplayFast.packedGroup 6 0x39ce314808c9ce307c41164e6b8caa023272ec20b1c523aa272bc393167521ee0c4832d1ea9145e221887b0a2d037e2f980df1bed321e3ce891916f217c46438cdc9c8725247a98ae69c7f184c0d686328cc7184c33140b396be02cc4ae4e318616036c19b4e298efe1e0c6454b759c6e19ec33c820b16e9387632d865d018521a64f988691ef52b6e2d18dec8c3b00ac56d442580461092053c6d3014d160e2a085828a7b05b483b453b8a86418a082c7590c3902ae29c80aa81eb14ec082408d81ea02320b3c167011905860b0808c82db05b404640ef81de0232076c0ed011905ce0b9808c820b14f404640ad815a0232010c021020905de010817682470084091401f803e05da090c01f024134de1bf8d368c2f185c08a8e0e9bdf0c7c3e74ddd8efe2b02177c29d05dd0336066812292fb25f44dd808c9bb72f7c54b416982d202326e0ce3501e20d1a6dec52315f133762918cdd0f390c7e18e831e9b6f1dfc3d2854b0cf113b648b84ed072600726cbc187031a18ca6b2c08f1d752b662ee8ad89ac717b43d24d4d80fe02043aa4d398c1a227c5af88a307262be44638cff1a5600746e0411b82363e5a5dccbb9066534de1ee84109a1b2a3c7188a9699eb1e3c6868cf49a431b142144d1b8a3a125268ac78f06370c6418d4cf58cb6197404649b788e226da151c3b905ca0a8a174c2e904a5339e1f28e72893b18246b0431b86363eac76b449b893a126a664cd6f2095330e5118525143d32e66de8a6c81a3034404647c38f86420265bce3f1479327e22d90b883ff065479983b503fe0a8a64cd0bd14d932561da82e50a8d223627a8289107e2234042861b19e932263748d389903101c3be4c4394561c8c5134c2f889e1a62616ce1d14552f8618c8be0985328dc3068a4697e704441b78c61190237225f7cf4d0b6d2fb618c831b011903c6078808c97cb150c2b14be1862e0c6c72f842701190c7e18f808c977f14340e580188d6b008c00f8def0d6a1a4a5dec75b0eba00625c4c54321752df672187a496eb0d6c21d8ae496d30c5c1dc4b618f1a1c5c285871c8a87150c2a0808c867f1e34750833f16a315a4271856a95b3182465540f381e602324bacf7f07691a1618286848d0f1a1c4ba808c8d6f1adc6d341e18ca22fec34984e51ea106160c281e0924b0a7c65c491d8ea60f9c3d849118bba390c6af490f8c8e3772483c53d0a7602343c688ed88aa087a46ac447091923467528b252091233e34986910456115c03848cd8ca21b7c45c48c3858a08ba45cd07120a102463708090915f1e4469048759f5611cc00c83d107e605b43ea48599e7625ca40bc78b06891f2e1f983b28a8f0fcc00c45458a8e1514046458988de1682280c1cd1a2913766ff879c81231944767408f8122047c27284e709ba0dfc04784ff849208743728b6889bb03d429e856c811f1374046c08d011d1376048811f09ca137432d853b2125047e1bf8d831f1a047a048c6e50f160c6c18c878f20d611a43b486c0811f0244047801888f32acc50a8a8714ae29e430a852b115d0e7648c891716f20e4c3d28f3914f509de3d28ab4813330546af4017952e2acc04c87211afa1ce427f87890f161e5400b89190f3a0dcc81a81191431005e55a8b791abe2a2c00b8bdf0f49005e53e86e506021c44791839d14320dcc088879d122e2b4c13b8447002e31042b48a4708f2163c11b8d4c802f034c07e80f3033a291c2068911002e0f7c3418a5a84ef3bf44e180d3148e103400b83df04ed13fe37287590cb21b0422d8621046e2acc04d858881331b9418087590cb22acc3be8099046e13fc360845b0a0216260648e3d143229f41b981110f3a268c48b87831de913fe04c823706021d64372877d0e221964559878b0f2a1c5453e84ff019228641b981110f3a245c569886306c60d842c483df061a2a2c13bcbef14b5026618087590dca1df432c8d4d0e2e11fc23b80e904ee16c41bf80988e231d6432c87370efa135c38a46c58ec21d7c00c46b394363654352c23f1805188632c8e8e8c3b19646a045c3a0fa00622c4ca7d1cae2a5a2bac30d149515ce07e807087b30c3c18887bf093e36721acce291b9109ee0f8824e829f149463240ab9e461c42053cc7b10b20432043c20b00163c4419981891ce101261ad8e2f082a1552021c38300a21bb411490871c6a39745fd878b063611248354039807a00fc2c7401d8f5e0b743d9401b8dda2eda00ccfa3102e2fcc46889191716053c5c480ab0072243c04382b316fa09ec02180a70ca2006c00e801900921b747d442b38daa3f0a13dc043014e1e5467340878072243c055881717e6234448c8b8b0086029c0a78b890036007400c8049010e1d1421486cd0dba3f0c47642738e560f243d341758be2022e39487a48073010c053865900721d640454039902e234448b83930072010c053879519923cb201cc043014e19640a78b89102e02ac1bb8bf311a2245c4318ad312322e645bc8b8b0036007400c8049117221d401c80870e8a10a42c48f210d9a3cb485a8305175205d413989711d56084461a833715ca308c3f08e6b158a1fec76a84fb1916360407342738e8a010c05386590036007400c80490b12021c7908d1a82eb205c468891715a6053c5c48377060a2ea479690b51232007400d8019117221d401c87ad09fa) (ReplayFast.packedGroup 6 0x27826d9cf3513b22de41e1853913fa1ea42eb856906da27943ce8921119636cc2d1860d13b93ce65b189e49e6b2de465e8f2d8bd22792736c36d066919b63368e6c9c4310647104f218bca019a059ca6d156a17844fe8987138a02ca69dc4491a753c664dd808c9e0705cc1dc4c839e4617e46414effa06a2aca253c329094d311e5fa8c4695ef05c457b4efd8f22246c2a14eb384720d822c4c7950b113ab608483609d33169c247849708de004a090cac91612072c09044e181ea168c4ac8ad50ad626ac029808d00e2119c2704e839e2625926bfcb790f6d18b66bf81ce80f701ec31685cc9cd71b7c0094e0981de15aa6d3c0230cc2142a6cbc2c3033a01c23dcc72d0f7223da5b8cb711b4d359e18f87929aa33a0c5f644e189c2123a49cc0fb127132fe65f88e0867f0c5c330833f011a0d2a285c7170e3a142c25c4cb3811a0d1a5edc65b0cba02323dcc7b90f492e0e3ac871696b319946ab86cf002e2aa259bc3c91b323aca49cc1bf04562e0c2b58347089e2fb20dfc349037e0d3247cc0e700163ab20dfc78f037e2fb246ac6571cd523362ee8cb28f7b1e542ca85a7023a233482447418cba1e4a151c6970d36195c32a88350e820f540b382a281ff3de407f853a8deb17943f04605925e24f459d88848afb177429589110df63192205c5e101650e4637a8b90849f119c46a41a98d5a0b6c35440cfa0fe00c679a824f019e344c26f839108161b3c54d89b113d235bc0d48919123e245c490871916020e4c465854f1ac23c14304861300623bf42be82d905aa2e4470487068afb3e1479c8d110bde24e2018cf3509be093c20586cf153606a448b83931ac2184c2a78ad312322de40678f6b1f0a00c4781902b20b235c47758f1c8353033c127840b0d9e3dac0d4879c8977119c2238e9888171e6426f8f35049e033c6898919123e245c4908b8f16020e4c46589890a9e102c54d89e91ac21f44782894d0c260b643e488871e2a0d561aa88b288173cd426f824f0a9e2de45ed8f850e461cbc4f8840b035a390c2f781870f51102e7a9854f0816184c7218d110bde224477f440b99fe102a1c8c4df1e6a093c0678d1317b63e1478c83910f32247c48b8921171e2c041c988cb19fe23e400e8c391b663ce47f481ad0e5e102e6b386368723137c78c8f35049e033c7b586cf153635bc6b087f3127a2e3c0d4c4dd006240aa05cc6050bba246448b892116f2218c46587a9057222c4295857d1b2e18cc63388b30b6e06a405c8c2307223eba1fec5e51aa1093e7a680cfa0fe3cd41fe84df0e8a033c04a86e3166e06947c28919122e093c5bc839309762b2c3d787b11f2e18441ef83eb1f263ce46b88f0287fb3cd426f80cf16b212ec20585d70bd23c8429c87bd1f2e0ff4796862515911ef604983f302e23e4c2e78f031ea21ef4796440b96b212ec06786e308161e7448c891716f20e4c3d48f91077a0fcc0b88f93076a3c0c3c5831f0f7a26dc796440b819e0254371840a96b3033c04a86e3049e2cde3ce840b98860dcc0648efc849f18242ee891712422e3c1c988cb19fe38547b740cf8dc63e1439086c5019e12ec26f8fa11f2e2cdc00c84eb049e3cb43de8f030a3a3cf43be8f65081609ec02d424f966e006427586c50dc63cd426f80cf09763e142398853085219741278f650a2a140c6428b5911923bf45c78c54966f1b1439086e31e6a137c06784bb05f21df428a8c8511922e3c3ce836718860dcc1258b371df93e863718f35019e12ec362860917fe25044658dc31e6a1c8462183010efa14546424f919f2e0c341f28f350d3a1e7448c891716f22b4c7758f90819f1c8437180cf1f2e0ff479684df07ca3cd4362869d08de38f4214865d046e3e84621824f1b220b2c42a885716f224f47c84fa18d8a0c0483e877d1e83147400c43fd89be3c643de8dc31e06310c1b981191df9033e39086e30d8a033c1f880190a3a0ff2067c7210dc61b140678f030f7a3cb43ca89b71f420c7c1da8f7f0a3e32023dec36d09be3cd47c28f190fe61ef43ce8919122e24845c78b7907262b4c4318e57119633fc00e80391b663ce444284fb153636043978e64819f1c8437186c5062e0f4456683b302d63e847d180971e7a14747a080ce9f47006431682f9051e3fe43be84e100e13e863628795136e05cc32e8853174d3e4e0b88acc9edf3e1459d8f6e9f232e343d98f850c263ce402a8c071f263e427cbca551f271c8c5284f919372303a7c2c72d0e522a6a7b7c01d1e710226362808908510ff61fe877c9ecb0c04390877d0d9a3cd42ee86090f32245c4908b8f0726232c67f801d0c6606b479c4f518c4a188c00c4f4d95321c8c5514f45a0ba32366468bdc82870c3c0a1411b8f2a2aec7528597023a046c45c4abb8f2a1e3455d8542808b11c4239879500893d0e362877c9e830c043be4f359e6a2a3279ccf1d15361cbc4bd4f1d8e561c8c8074f198ae2183479c4c439e3a3c646214f399fc63cd63918a9099d7187c6754f2d94ee1c8c5394f2194ce1c8c5314f1d945e3c661b8907e9e073ff451e4efd94261c8c5074ef585fe01c25e1c6091b85070e5e181c3003d2f0e06581c302ed00de5e18751006d07660d681d89d9f1e645bd87b69d97082c33e4ec386da0c144e34e9f851a07ba747ca5706da0dcc7b28a3302322812742c9071bd9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17342e7816b02e21e1c05089cd0fa627a41009021044e41d23e9c499080201dc03a807300b2015402b8f2912321c640f689f9161a25ea1bac40106e91a3e200879c8a9718344fe440188020db44e8440186360dcc4e4431b814204644e6413d9242232c63340a193ea01cc03a805700ee015402c813d13b61b4c050809d06e208fc5988262857b041c850413d857a274402b807700b201d402a8073080225ec4fa813d201e25544fc413d857a27444fa813d0f1e095c36e831b03ea3754224831f13aa00244fe431b857a274409e8bfb13f2112418f89d51b7636cc48c42bd93ea0c6c1c089f90fa60c6c200813d057a0c0c02b807700b201d402a807312f620f43cd820512322e2c5bc8b971c06403c78e868f0c7e19e462288b3077a152c406834c972f1e6c48c8b79171601dc03a807300b2015402b87210f4e0ef41a680fb01ee276441a900f0c7e36dc60c431b8636272246ec4470ac90c6e4fa87d3027a0af412b879b12422e4c371878b0f1e027404f831b027627723e9c13d04ae1b346a842bd86e227d209ec13d13f107863cc85d90a4a305a09ec05700b201cc03a807700aa078480789f50daa04f4102840112f610c446e87d306e2389a0f0c13d0ca20814050809d03c232244fa8b970f2a27f44ee83710f3a247c48b8b730726097411b8d3d0e8a1b143d787b115963cbc30183df13aa27840b882bc972f095c09e81e10dbe194458acd270d8e1d8413d41e188de27744fa89fd06e22fe464d8b9f0f3904f602b807700b201d402a8073080225ec09e89d113ea27e44aa81e113d125561bb82110daa0acc5d58e2683c327d409e89d106ee27e436e8e0317f61c8422a89d90f3a24645bc8f2d0f4904f64fa805700b201cc03a807700aa04f480786d5080227e44aa897b0df20ef41a280d3172d04f64aa80d3013a027c32886dd03c20d9c3ce892117262c5409e80f713912e5e04e809f06ce0e043ce8b97139125564fc8c4f13920dec200834b077a040c3908e03019d1be63cc8b7b18891a3e02b807700b201d402a8073201e033c36a8cec8803028404e86e30d1e25544fa8bcb0f161e544fe89dd06e220f43cd8205123e245c4908b7310c62e4c3ac8263046e10a422d84010df227643178bf98c1a2792200d03108021c425e5c6e312aa27d432c80a1013a1e6448f8b730eb21b0c11b837104c525564fa86e30d1e196412b809d013e1b544f487351aa23224215866d1e4e27744e4837b1ca624845c9813b822204ea41ec9550f351a3e347883d1c0227a241ec9d104ae19944fa86d506ee2e0c41e8dd297070ddc74b468f8cb2095c4a8868f046a0b145c14b638e6a39b2347c25712a21b8c2d8868f1cd9255641e8e2691f3111c2b5480d81f6276237cc09f01a603ec09b89c88deb2ad4819909a8cdb194c85845b397da047a277cbf904762ebc27d84608857196477143e989de18ca0f6c4b503da3ba400c439f86fe016a0f6c65f0cc205cc3c78713095e01f67bf83b880f73c8c03d40078646035c03e8257000a07b40168db310ca2de41e18307152e2d8c4f987a9056e13543e3866d101e22cc03f80070016079c6c7407d800a2acc5cc8b7907860c8c3d4903500f901fe5bc83c30f5207b44328f7b1796079c2d9800680f30e142154005800a07b44328b7907861ea403c83e51ef6079c37c8b7913e60f0c3d484d503da0adc0168db30fc226f4183866d1e72001c45940798bde2a4a002cb9916f20f0c3d4800506da01f2002cb7913e60f0c3d484d503da0adc0168db310ca0c1c3e387e10fca203c412883f0012095c33688b3000a1bd4003800b03ce0e641cf83e902bd001e0f68b7913e60adc1e187a909aa36cc01687e5107e1f8441287c7101e21941838217188a34b405f815f00fe06c47b74005800a01e400389ad042e2d8c62290ae8df30c8c12b80d68deb07b45bc89f3056e0f0c3d484d5005a36cc79c86f4855f032c2d041ed97320c1c1e183390056338c6d9886516f227cc3d484d5031607b433282af101a1f1c79b880f0ffa25541bc88b30df20e641cf81b1016223e40af49559b662de41e187a913e613545cc8307067200ac0f686650316203479b82af10ca2acc45983e50df23dea406cb990786338c1b68b79060e219473f83e515650abe5cc830707860ce45bc87a9031627cc6718db310ca153405a8955055e39fc1cf81b10b66057c40687fb1ec9255605a854d0316135401587c70ffa3d920f6cb99060e0f0c19c8b790f52062c0158ce303da153405a89551ecb0dac073495596f20f0c3d489f309aa36cc43283070fee1ff440487c71d560abc73f8aa1073e0fa42d9815e83db2e6418383c306722de43d4818b13e613540158ce31b6622cc0f6837901aa26f454e8ed512a907b61838b7913e6033c3788b9907860ce4671832303da3cd68158a9c91f325e407341ed96f20f0c3d4818b13e613540158db310ca0c1c7558ea90f8e1f9440787fd107e23e469685e116f21edc1e187a913e62194183854d01b622cc0af81b11ef62f2c79a81ec9e732de41e187a90bca27cc26a8db310ca0c1c79c8f649edf0aac7bd4f658cda22ca563c9bd12fe2b1a7a6c455120e15b279cc5b31bca079c5dd466d856e3e7c3364cc786d6331a79ac07f02bd39b632c8b829b6727d45cc83c3060e36cc0698e6c9b670f0c5bc8db31e72) (q (ReplayFast.packedGroup 6 0xe44ca891710c61004703403d95a600f44e2803f19ca267401c899503da2d0409e41ed807226544e289bd007e00f4672836d057900ee01c8995137a0c6c3ce403983da1b344de86d51362132412b89a1007226443ce81db136a1944644803b007a245c49088631726381c09c82610f2a11bc6f480d313321b1c3b08d5104f640c201cc1db136a095c0f686cd137a1b544d884651332132401c81db136a26f40f686d51362194436689a110aa216c5bc889b1c0e11bc6f489c9135a14143ca86b50d8d14164d0872118962702232c6511aa21192264c371137911966448fad1e4d07b64de837103d9101e5f38b6483db26f40f6879e84c300ec01e886683db00ec01f891f16e609844908b93122e2b4c4e2803d19ca163c1b08999060608144ce83d1007600f41a58ea303d91006373846f0b4e046a124c37306da0dc41248990808300f402085810c1a271218dc36d0232266215ec99d16822662124c999023226520edc31b137a00fc02081db08ca26c20edc9bd0636076c4cc803f00760dd44ca86e90492081411582bd080211242298bed00e237041b38b188803271418d89bd008216c47be89b8857b076c4cc831b137a01047c684070e7e147c644877d0c761d145b3424983b6266415e81db13320c6c200844917da0d141b3824888031a5c34d878f0cae195441a80f106950dd61bf883d0dd608a415e431b83b626644de86cd0da61b3c4ca89b104520dfc41e82bd9f1a1cfc6c24249937a00fc01e879b123e245c5808ad31d8a2622100c5a31cb507b606981391321076e4de836d1cea245c5698038827b00e44cc40a380aa17746af87a90b6a16dc15c84c903023cda050c6570caa382204fc6df0ca21e54237884b0d8e12345fd81f10a0a150c468409d861e362203fc05510c6383c08983931b7a1ecc00e83571be501de5248a5912f2293203acc29147501ce14f829702da058c256807080b317c46d1404f80aa00a45da804e80af0154014803b15cd01564fa89e500fe02844e6805700b201cc03a807700aa028c807813d0d9e27b41248401013a027c2a589dd0a861e54237879d06ea24843018b930b2e16842d382bc827b01fc05089cd046e100402b805900e601d403b80550f36247c58081db12f627f43e889ed0492092c48b8ad303da0e4c09e83df06ba0d8c3d98305020e180c4e889e90a861e5443a85a0827b02844e6807f046e100402b805900e601d403b80550f36247c58081db12f627f43e889ed0492092c48b8ad303da04f41ae8303060a3af44e883d116fe0c6c575413d88021e6c48b8ad303da08044fc807f0142273411b840100ae0164039807500ee0154051900f0f36247c58081db12f627f43e889ed0492092c48c891715a607b41c9871916f2327409e87450ebe1b143d78b0d0a7a180c24c85af12c2278209ec05700b201cc03a807700aa028c8078c9d0bae02844e686e500fe092412585fd13c227942a5813d13ba27644db8f5102e6302a2fec05700b201cc03a807700aa028c8078e1b13c907b603f8237080218b20edc4010f36245c569807f046e18b402b805900e601d403b80550146403c200807f046e076c4ed8fd30e8a1dbc3cd891715a602844e681ed07be37c41ae8d49060a0f544e88b69032231320f6c9f900ae0164039807500ee0154051900f080201fc11b81db13b63f4c3a28ad704aa024c04b876f0f3624645bc85fd077a3dfc1ea83d115d2019c39b89d10f1a175c38d81ed060a3c044f0884712f227622fec05700b201cc03a807700aa028c807840100fe08dc0ed89db1fa61d1431e876f0f3624645bc8b8b076e0ecc5e4878f0f220c0c18f87210e6e35f439c871f1166109c2fe8f331b6e15b44ec41db88021e6c48b8ad30d1e01fc11b840103b618b64ea88bf13f9076e05089cd0dca0c043888c110eb2196403f8249049641bc7bf807113ca152c4ee89b71f360c7c0b383f303b6347431649e993ba152c4f249c98a861ef623787bc8147279405089cd0dd601dc03a807300b2027c02a80a300ae27f44fc813d0a9627644ee8ab90b463cac22a8adb1d623ecc72a856b12f6195c32a89db0bae030c3a38b55174925562d18455120e26aa09ec4010bd204f43ce454b8a960dd209dc9071ca901fe4fc84010f3a02844e680791392100404e809f12422e4c465903f0142273403c89c900fe027c05189e50c6e18e409d86030bba17a44ee89e1179e276241ec6ed04520d143c78bf117d901fe03f89fc901b001c5b5407f901a2754039807500ae01dc02a80590d1e276c3cb807f13b210043ce89211196279463385e913f101fe05089cd07ca1bbc186878b080201dc03a807300b2015402b85a30fa6403c367863d0f36246448b830111660e4c4fc807f15963c144e8874513e2047c39b8d3e8d1f20344ea89fd0f2a2774347893d17ba2792406c83d07be203241ec201101b27e440689e48d1f2e3c347480d8f0e100403b807500e6016402a805706ea1e74301854b122e24844ee839311961e5463389db13fa17742f48f050f6227844ec89f10e8a42423e9c6ed1d61080610089210d1d0afe0b38070840308044fe413b8802027404f813a8403232c3c5878900ee01d40398059013e0154051805713ca18dc63386030a9618243d685d713ba27843ca80130b9e05ac2e689db04020afc80d42018f12) (ReplayFast.packedGroup 6 0x218c7738dbd0a462e0432686450f92335444384c90f7d012656f906710c60e4c3c18af901ca29840248a9481cb1e0c3068c5f1759012602a803106220c3c3c18d2b02520c8c5c085e90be60d3c1f583571a222b142bf87f701ca01221a7c05500620c443c1811902520c8c3d8874f0cd6343484f87f708ca0394266855486931e7449088cb122e24645bc8b8f06920d3c1868353077a0f443d48a5885971e7449088cb12322de45c7891705960ef47c683d1095e0e6c1a487a9069e0c3452c439b8f3a246443285d720060c341f28dc30736180c0ad85d085971e7449088cb122e0e4c5c7841b0596297453083490c1a2f743d9900307be0c5c57b8f830af20ed43438173090a11141fb444393be220a165c41b06a60b2c0698347069a0c5c18c8bed122a1cd446142cba0ce1e7448b8dbd072634ac48c8b5f1702148c4318555086e13442218303061a400c57b82cb099a39ac2d842cb85960fac00e80190f62180c25a874516261a1a266c05500620c441878cd5158a0274024843d20a9110e02a80310f3a245c6de83931a5624645af8b810a46218c5698eeb1dce388468887c9158a21e444384431c6e18f4264c1131cdd106e3ce892111962e3c48b85d706920d4e3ce891916be2bf41a7c03100aa1e7448b8ad3072624645bc8b5f138e3bac1a78a71152a25bc6de8c870f521e948028bd2869f0154018879d122e0e4c5698eeb138e248446589191c2a344466a8ac510f220041a78967144229ec4eb83530a5238bc08b8eb286a72d7c2a88ee51c42134c221434f80aa00c43ce891707262b4c77589c71242232c70a8d1110f224645af8ee71e3e148c5c08c6b0c1a106c266807f08850d261c98a5d14c229ac72b860d0635099e094805514fa29b454b89871bb62ad43ce8cdd1232245c4908b5f16f2218c46587a904ee401485b82b909a62b9440a889307d100f601c81291b2600f41338a8b01662daa133c1290062049c6c982330f3a246448b8921171e22c41c988cb0f6600741f68349151229ec5358a951d122be47c5826702fe277a1a4c05500620c6c5308a7f12de102a18dc031003a33fc740403d807204641c085a901f641cc01e81ed06920ef47c684510ad615bc3c685d709ce136c644810105860c6c55a8d5700cd0c6e5ff8a59019e040a16fc5a903d90b0e49e893b171e2de43cd87a91e91092602a8b8104910af61cc83a1030206ba130c3f11aa60b7c20842499db63d520f6c03d18d100e61b8803880830884076403b97da1e442d4803a8073046401c8a25008216a42d38a1f1bc628bc5f68413062e287418189570bd2098436682491aa21c845148f6b03da3192130c0550bd21e6466f891916f23b9460387a50f52134c15c8ff28083046401c8a25008228c2124cbed0f1e1b346a88d4f1ed507b632287351455010608c803d143e2fb43c78041127a24ec5c78b790f321b346a88f6b08921a443908c4b145d010618b8a1d17ba2ffc510860302c900f65f68791007703ec47c4039823228bc124811903da00ec01c82bd04c222b448c893b0f321b3401e82c3144500f608c8a1f008200f2161c119070208f45108a311de20d4c777423d8cba1e542378be90d8d00f608c8a27057a1974518803d0f4a24a411e853f100d08f60188a1f12ae28846f18ceb00fe1834512403d944e287c06786710cce00f411e8de3143a0c347064261857a197408c8a27143e04a45bc826105861e940678ee3047a378c8528a1c8587010450f42bd8232289c50f812914523d64450863d1232247c48b8b01072609845188037008200c402a8a2714622de44ab87a90f4a0ae439080cf122608f40d28a1d078e390a130c0550062287c4ab840b1445092601d8381068e03b4069811903da289c01d8039143e0e041a2820519de230c1308a290cb611a41248ae1146228ac31f909f125a28945108a2f188631cc1a78aec849300c45138a1f12ae288c6618249113e2d7c43189190f321b3476b87951442364c6ab861700fd09261248a2484c3289c450863d0d9e246462c8b5f144a09245708c428493287c5118cc31b9507b601d8381068a0d1c111822b01da3c9c0a6c655191100fe246814d092100ee08c803907a22874186803b1f1a046451783d1143a0f741de803f125e24a41c98835171e1e64366851f190228c40edc745159500fe0ed8a1e807704645178f8d077a287c1c0803b145600fc3cc891916f2076e3d480418bd2289201fc6cd1ed61d6428f8737190100f62158f6a8077289c622863f0df224bc7b588970a42378c40385951c3a42a201cc1190702086c2d480fb20e631a45108349143a0ef41618f8d145e0c340558451144615ac2b7852b0f1a03d42eb84e709b6088c3d48101144e30b44974031937a09240208039007a26944e089bd03b626d421580308073015401c81db136a01044d28ac90c0600f44d8846f137a27044d68e75122e0e4c48f8b7312322de45c7803f128a357c4d48f51138a1e943d387af0f6633fc2f6874520fa265401d86d513a60f947794041935a39d448b8863008104f65f68dc0807b26f401c8ab9134a076c4da86510dbe2b6a01dc9b1137a1b546f34039937a00e44c88c5503b626d401d89ad1362268448c891716f2218c703842b13723a744e0403b807600f448b403b937a00e462a8990807300ec4d081db136a))) (q (ReplayFast.packedGroup 6 0x1bc08c8381003e08bc0a6804997da012200fc205028a010401e821b002615c401c8119070204a418c822303e607c40fb801f027e1f7c059845b08d6099c76c862a81673dac30182330b4e04a43cd8919122e0e4c0a481530166147c65341538a3e12320a4c79b12322e2c21b84e509b21c746898b2f0cfa35bc67b413f863201040368013007a169c10d8571007204641c08129132604fc0ee811d02a5007e18c8381068e07dc0f982230632078c0118145008201b4009803d043615c401c8119070204a44d981490f2a007c1dc815704ce116c14c4145808201b4009803d043615c401c8119070204a43c687890f22150c2a08345068e088c0f981450386077414c801f08b611bc1dc8266838707c40f981e300da052400f83b902ae11bc7d341578b4e15c409483db04ce116c2cc814117b23c1c39b90008293169c2b88129023a1f2c2cc845b08de099a0a2c54303e207cc0f187910f121e342b88129028a04fc0e687cb08221de43b98e3d0e2e0f6a09fc1e3027d05162a181e30f221e243c685710252077409fc01f077218ac28485111fbe1c7c1ed4041807a0e0402087910a860d141108f268083004c01e85a70702055c020813f038607743158d8b028a05244c9859c838704fc020803d0026169c1c081db02a6167407b878b102e01c416082bb044210441a981cd02ee070c31541db827e010401e801302ae086c2fd85a702320e0408e862b1b16140c2888141091a0d3411e807103b6068c71a8449019508f61c0834d058226ba0e1c3b91ad904fe020803d0026055c10d82330b4e00e408c838102ca0a648248599023a0d1c1a28f2701ee050410282bb058a08ac16081c309263dac20883b9086e121c3cd83f5208624646898b2f171619f480a4041807a004c0ab85a7007204641c0845b08de119c235823d04c2077c038813f0b36264c0208816827f04fc4b28221069909862b8838102520d4c71a826704c2047400c83f105f21042130c1530b3603dc66b8816847b0e04315859103ba07340a9841101ee3bd20edc743045d055e0ab81df00e20bfc37486e3007200f410d86cd0f36245c1c9891f1602246400981dd0b4e04641c081290eea0ffc3b681db0532180c3158509047a0aec38d8d1304c2354c7ae4261861a2ffc64c88b2847b0d3440b813f0b39076e3b686e90dc615c422d846b04ce00643bd828f0b91055e01e85a70702076c233846b09060d4c0ab8159023a03dc00c807105e60884208877505c1076e3668013007a086c2d3803902320e043cd8919123e245c580839315a6076c0b290490b32165c0838347068a3c9c3c380f705760b1416081c308220ee41ef876d06be1c5c1868f5c83b70e04094860301673c1c1ef87b301662a2a009d09f007a169c0ed83491f1a004c20d853f00720e0411e83530596006413083030f16167408382f908220f7c66242618702076c1a48f8d007a169c009841b047a0d4c165801904c214fc10d803902320fdc301834f05f210441ef82ed0736167c038439b80d62fd41d18b450ba621242198f8f1ed61e6c48c891716f20e4c3d9839a87ef106c7c6853f07020d1c793901f19e50b2e2d3821b0c4605946238f26847b00f42d381db06923e34009841b043615c401c8119070204a401181e3063238d411e8459091a0b2c1fb83da88370474312859887ef1ddc48943db9ed61e6c48b8ad30726247c580891916f23d7405b839b89be376c13b42cb95ee09847a04013807a169c2b8803902320e04094845b08de119c0098bed06a638d41338af705950d260ed834886a703b44b28152869301bc01e853f0b4e0e0484f851f06920f4418b8af704c20b2c7a8848d09c641d21a4c119007a14fc84f8349069f169c403846f125a3a9432e89648693147c84f803d0b4e15c401c8119070204a41a48153069e123422d84671d06099a1a7c06d187e00f429f84d909c6174a1a4c51f213e14fc2d3857102520d24133845b091a13642718b20869301bc03688351912114c0f6869a84cf01540188f6b0f36246448f891716020e4c569893704ce0c345658bff07ca02dc4e384fd001636aa133ca5314a21a9450e40b780aa00c4432830d15962ffc1f28dc91dd6271c27e8dab010a02ec05b883f116634bc1d082ad1c81076e01e803902320e040ef81dd213e099c1a4845b08de119c2358bed00320be41a7814901da38d47b5879b123e245c5808393126e0d4c28f8e9909ca244c3be81db1eb90d4e7c6807104420d121a7c03d08ce2fb41c08409068d0d2684f82670a7e169c1c083490a3e12540a28149218616721a4c1df0a7e169c10d83811f1a18040388349069a264c110859d028a30fc4b28d6b09250d2629f85a7029204fc249859d0f0e3eb42438b208533169c0b28599027e0d1a133c1dd0a7e0b2c14c8f51003214741334299862e0f441c083f105ca354c147829d05323e741a381730a3e052463c8fc485970c5c1e8846708d600641f882e51aa60a640b942678a7e169c82485990026051424a41ed83ee03b432a822e81cb0184055c18707d101260768346807b00f402485a901560f6c0f6404980aa00c401e803902320e0409482670f3a246448b892116be0e4c56988cb05960d248338adf1a5601247758c2701ca2984535860d0fe617bc2f6874d0cd6110a072c05500620e4c5698eeb1a56) (q (ReplayFast.packedGroup 6 0x2f8c4a8853701ea1e441028651176e1c843ac89cf106a2e9c4a3856f0b521f3406b837902c601f21bcca5714b628cc52c8a5514962814527895f06f1251e3c887210bae00cc0ca87cd01ae0ee452d8cab14b1156e4a38d8d148622f452b40f98f12241c22a82a10dbe2fec4ec8e71124e19445db855b08aa20d43b580f91295251e3ce810312320ef45bc83b3128d276622a80f504462fea476c65711d927563ac877c910703d444149d1971e26d418d49cd86021d64388811f0f7e16ca4e4cbed12f90bee32982fa85772324497893d19fe18c43d287a90576133c21949c59562315450b49c1971e1e7408f8d72937b19642b149b996f222c461d478d8b521e32132c2650bc617844b1814c84cb25ac52f85f1029900a6014802d04c91be63f18fbe8b17195c3c78951045a1be42c5437998420de448c892102061fcc5bc8c3511960f243a7874d011612024dac9211196245c1c98e3e8ef31de420849b38b463f6a4d8c2271cc1022e2f6808a8d4f1a9c6c049af8cba196c07690a8935b2dc4777402180422592174c80b02b9094e108868484a3094412982e905d62b5a2abc02f0056155a4d4c0e10815269e1c988771df520f641e8cd908a63e322bcc60917462ffa273cbf309cd10f64568aef16be24f46358553087a15e24d2c16d076926862418148910b0cc4442491b890a19f2171cc8d1b9102860508dec83f30b8c0fc44278caa109c34843198632246a4cec8390441236606d80e30bf919b639c866c86431b4c190879e8c0f0e04845401f8f32181c00f415581de25940aa48b995921e54237862511711e3622a8cdb0f1a02821bbc3770422236474b49998f1a15a24cac6ef0a3e125a12ac2550ede1d7438b4587820e161a4c8c46d1a3526262f7836292f7399c3d8496792a232d24b0c1f12119251618b8edc92730dbc57849158b6e22c445649139c7a2b2458486e30ebe2c9224dc2850502126a286c50d1d1923e6031887e909317bc31944a39092128a472c8890291234607a856c911b14dc472488583ee37e22c5c06f0b151d0618c8740910702342b448758cb221d243dc0fb12723c4c07a48758ec61c7a433c65b212521264458220908f03f446a8d0f00e120563c68f4701e9201e3748e60834703e40d141cb83962c2a3f2cbed16391f8e32a865701d9083610683c91a491f8610e839e8fbf063417047d7914213723e4ccc915311f1e60a87728f7f1e2c3c784691a4d1dee555836d14811dd67b58cec8ee7033c3d2476d95662a847e98aa88e872ac46228a9c8a7b32c46f7853c8df3195432b8f028d4b05143d9468f80ee2422343c7a5180e177e3958729029116f62de85b907b6177c0a943699b2a0da4516466b92ca166a316c2231d450a5614a80708637232418d461d99de1c5a30bc261040518160628acc886b22dc497893d0b6e16d45ff84348bfb08f40a4436383ee052204ec11106de0d8a018c031013901fe018807e80ab015456345f580aa3cda2e4c0551029102e01880550815009e0188055004d16be01880550c09126e02a80310935168602a887a8b3f01540188b748b3b01540188e428b3300c469c45958062015444643d980aa00c41ec408780aa021a01ac055006200d2190c03100aa0c822c8c03100aa18722bcc03100aa269a2a5c03100aa3b4221ac055086907f602a81fc8a830154606450580620154749450380aa3142273c05513cd13960188c5289b301543eb44d780aa00c456844cd80aa3bca18ac0550629132602a8031194512fe0188b26890300c4240449380aa00c45e6448f80aa00c457d448d80aa00c4607448780aa00c47e7448580623b52241c03100aa19aa221c03100aa37d221cc0551a0510ce02a8f54883701547a743ff8062015465043f7806201546ce43db806237921d1c03100aa27fa1cdc05513f50d7e02a8ea686b700c47174353806237aa1a4c055006236fa17fc0550062387a179c03100aa39ea176c03100aa27da170c0550be90b2e01880551cc90b0e01889de858300c402a8438857700c47194299806201546d5401180620042133c03106b5098601887be847b00c457142218062015456242038062015466a41f780aa00c468841f1806201543e441db806201543f140858062015404241c380aa1f1a0abc0550fc9018e02a806282a701543f0414d80aa2b920a4c055184505160188dae828301544f7413f80aa00c444240b380aa2bfa057c3d10f95027e2ae84db1b4d01de1868a5680830494554403d9566295c5528a9d0c7a36a201cc65b0cba347200fc01f1596293a00fcd5b15962932009c03d0b4e086c01c81190026007c1de8f8d07a21304020866508a6027c03b801f1f1a046401c803d0436004c1e883dd0082114c2fd85a70d9a147c41a85b119121234274865508d612fa03bc03104661e6c03389191512260c5358a9514b22a9c7c58525061a243c4598cdf016619240578dac80830ef411985a70a3e010423786e308560d3c246878d086e38f416187450d8a04742cc86030f5e355c597404184663dac3cd891916f21ea403b8a8914d62a9c54f830d008102ce3cd8919122e2de456987a906c228bc11f8aa6808314946d0401f807a0e0400f804108ce04fa020c381003e205c1a68145008200f42d3859d028202cc09fcbed068902ce222848f09ae080c1a2401f8082) (ReplayFast.packedGroup 6 0x49c25486cd14de29fc0f7865100661b2452f41ef803e049c254882b08fa2a1c54481970f3a245c4318ad3072624645bc86f10d9a29bc53f8a810ee61b54622823314460ef41bf8cf51516364c5d687f31ad208dc1694127950e007c53786f1064629fc4b5812715021e6448c891717162de456988631512065c3b98c45086220f43d082330bde0ef41028607099a11f41868c2706c20794307412795121994543801f14de0c8c53f896b032e1c0c48c891f122e2de456988630f420afc12b837f168208a4526830d180e0b046138157104e0864307864d02860a1c09381ef037e090446a8d651505183e60382c102920c34272860e857f2a1c0cb8703122e2b4c00f8a23002611f44558783024e0d8401982be9157007c543801314161c0c48b886314de364c630460f8c1e301c1608504907b1cac15a81028f4317b43948cec85831cac1e28102803f2a2416087a106462a2c41e88ab0f2a194436e8a871b8a1d143af87610d8e007c1e882e318e922ae19182c1151220f4381891f16022a0c1ba8c7b144520f653f8703122e0e4c59d891916f2022c5c586f112d62a043b98c45086217bc15a8149099a20b62418aca85831e8453f8a870d9a12a43ca8a89032e1e7448c8b79105a288c16086d514be2a046258dc50ca21c8436386b51dad20b637884a915122a1c0cb879d12322de41bf883d15021dcc6228233077a33d4489482b80262a1a3d0c45b150e11bc0098a830952282c1b987a1123e2c044a68a8a8ed7088c4a74703950e065c3cd44a9950e2a0c36786d303eb07d4540431d8a860a7c5b0419385ba0c7204fc09f07be1c0c541866114fe2a1c4b58a8b03260a7c54480891232247c48b8b7916020e4c3d88f83171a1d143098d490e2e05ec39087350f4e2a04367859d056a011a044c19701110d0e0cb8a7f150e24ac53741938e062a0c04f83df151629343b58a8115122a1c3678a7f12d6065c25e879b0c26184448c891f122e2de45808393180e200a04fc703150629fc543896b013e2a043678a89032e1e6c48c891f122e2de458083931516153c0c98a39068629344df8abd180e16721a1c29f1289064e54386cf032e1e6c48b839314fe153c48f8b0112322de44b58eab000e35c4526859d0c263e0a04fc66100462a1c3b58a4d053e1a0c20183bd03261cec254809f00de115c1a18d550b6228e410286cd1a491dae5458a89150e065c5b58197150e1c0c5418661000e28e43b5879b122e2b4c39a882b021a288a401cb790f1326fc2ce476b8e062a0c54382c10d9e288c4768a808e071a7433086f100462a1c545870307be065c3ce891707261ecc6c987cd0f2a359c37c8a4c8e072a2c34e86f10df229343ac8ad68df30c341f28197150e29fc6e1879d0c26245c36bc39315a6156e775848c86873a8422b869904460d0c46845478dda26c2287c0f511ba220a285c3931ac113d654386d50d9e288c7da8a82897b2a1c5c3879a8953366c28544799b92300408480b2873b0c14775438d8f620c7616a831c857f08fc5414073853a0a5c03980190952376415f43799d862a1a18ec7010e06192c26384f511ca1282171c3f10a8d0b4e5378a0b08fa22ac63042c1950e1b4c36a8a83054b00cc54042a182ce0ed2134c72d029909961bf883c83eb0dd451141cd950e065c3ce8b8f12d629fc11982ba833703d44168882832f2a1c0cb83711445065e543819702320dcc50541998c7a00dc2ce419794720db4543404384521be40214195831213320c8c6ed0ca63a120b0c4cf029903e63248260814b2a0c48c8b9916f20c1405280eb8792366419940a5950e2a2c48b839315a60c147758ec312322de43db8b5f0a9225ac052824101d608841328e19058103ae5458917072603aa052c96b150e2a2c48b839315a60c147758ec312322de43db8b5f0b1e0294075c54f14fd02962a481f70442076c0a482651006321c3d28e1909a6341c08b40898f3a2a1a03ec79d122e2be4643836280f70c740cc40338dbe19445db873501f223b422a8cd90dbe194403e8ded0b522b6c5fd820505422edc3908835006601ec3c5808901d6364c0c883b506f205840524191832a06447a64161854a11e484c855a81d7022436f8651176e03e441a803308aa23b45fd8c831e9a03cc0cb84690ef209a43b48428814b291453d8a17156a044466340898dbe19445db807b0f1620d44e780f911da115466c807d1bda16a456d82a117f61c841ef80a51e9a03cc234909301d6022425e81cd0a1d03ae6b68dd9071902962eb85f91b260e744e287a5125e24a442b83930f66103203dc6df0ca22edc07c883500fa37b422a8cd9139e23b42d48adb05421c843c9860b03ea0294236846901d603340798161063e01ec7a685d70336189c23c81cf21321e741ef839c83eb03e436f845517f619445db8dc505a61dac36b40a58d8a0292019c19d00663d3207cc6df0ca201f46f685a915b611545fd8205176e1c844e788350e6a03e411181f303ea0b8c1c6c38d0ada00cc75f438d871a365c1dc456f8c06364c791850e85c7035c8208ec906f103e636f8651176e1cd441a89cf00fa37b42d48adb0e4211546ea8d5101fa270c2b685d7006606541a383671aea11e44e0892f0f4a29ec50b811114f62a5455a82e314b101f607c8789120e115415086df17f6276473889270e8a)))) (q (q (ReplayFast.packedGroup 6 0xb760fc8d17076d0b2658b867e80f7198403d42bf9aee01c2152c0e706710a6612a8df10f1e0eca136c2fd059108ce0a68f7483eb198464841ef9ece358a05bcb8d061a02dc0058298834b23543459010832f16a472d416d8efe19bc591416385160af2008c0111031048e84b8440814b195461740898616098200fca8b003e28e454381970f3a245c5698393073a29fc5448a87032e1e7448c8b79003e28e40448d7112d62a140458273029a245c1c98b3b013f09bc30882208113007c51c8a89150e065c0528a8301121e7448c8007149a2484465891707262de453f896b0de219645458d710eb2069415287a7077a0f240ab814d1206027c6be821903de2c3c14e82bf04420b2c24684eb173a04a41ef816d003207440b181cf0ef2048c0fa838683df2a1c53f80a51512065c541879d122e0e4c378801f1472246454581a512d62de46b882a50f4e0f240ab8903043209b40f742198c2635343d741ef813e1c2c052801f14722a2454381970f3a24640038a4d0e6e25ac0d28a7f16f235c454582a50f4e0f240a68219046607bc2eb86f11242232c48b839304420b2c24684eb02520f7c7808b471ed9027e4b581a514fe2a245438197014a2a0c044879d12322de400f8a39000e29346b88a8b054a1e9c1e4814d077a0864119809f0eb2196437889211196245c56983931e1e1c5438b807306f20c147758221091a13ac5ce83df13c605b40e883b5039e10b43c58107085e1b2a152c2190466007c51c8a89150e065c0528a830f3a24645bc82dd1d560a9216ec01f14722a245438197014a2a0c044879d1232001c5268a8b0cb21d643908715122e0e4c56982190466027c38b837900e63c3c3d18a7f034a2de46b886f11242232c5cc896b02a605342fa8b3f057e088424684eb173a0f7c4f181d1194a073c108820b020e09142c742bf950e065c0528a830f3a2a2c48b839304db00742158d928433069400f8a3915122a1c0cb879d123229fc5bc8d7115162484465891715a60e4c4b589b50f4a1ea470a82b9029a0e7411041a5814a2a0c5448a87032e1e7448c87590cb224844658b7914fe13042f687670f4a2a0439084cf0dba1c543188de11b261e5436040899516189c10c81a50c062a2400f8a3914fe25ac1368a85011209be48c891716f20e4c09f87ae84db02942158a828433180c5448197014a2a0c00f8a3914fe2a1c3138795151618ac27584730a220864540826d0d9a1b5427a8a23046e3044067840113ae282c52f8c211666161c48b426d9512065c543801f147229fc4b58703097a33dc48c891705ba2de41c98eab0ece35c40a682299676088210cc62b0a22189c0528a8308e61e546e241f588e21e5436589b704de09b20f2c3df175905b6341831f076a0ecc0b6829d13c502960528a8882c31aac357864708c10296543801f147229fc4b58a8b0112246448f891716f22c041c98d710a9e02945408eab16761672052c0a514be0584044891707262a2c37484550b622b545428d931ac105860448a8b14fe175c0b086110c26029452f8a87003e28e44b58919123e245c5bc8b01072635c43d287a90e420f242ce8a81192e07dc2ef8a850ca6336a0e6c1e5042d058600f8a39151629fc0b08b3b127a2e3c0444161832e29fc543896b0f3a246448b8921171e2de41c988cb19fe1e943d4854f003a18c41e481610441049e05984e51f32388a052ca87032e1e7434e801f014a28e2018c1090885007e0fa83d10712049c2548a83150e065c3ce891715a60e4c48f8b01003e2a141918a7f12d62a2c59d854f192e07dc11082030452027c8398a0b039a1d143ad8bbd0d2a0b8c5668aeb02da2dfc2098a2304ce00c411f8eac839b007c542809f03ea07343c3821920de0afc6be873501fa0b4a15fc3d10f0e1c5438b84b300e6023456683fb132508a65448a87032e1e7449088cb12322de453f8a5f0466275c3d480e5857221ac44880e5079907d60938a83150e065c3ce8917072629fc5268a8b1676153c0fa41ef813e03d20e6c12715062a1c0cb879d122e0e4c00f8a8514fe2a2c59d854f039a07d4526831707a207bc3ad8bbd05c61f2c341870f17c907be5458a89150e065c3ce8917072629fc59d81271506153c0fa8a4d039a007c542821903de14dc18e8a5f0e42275a0f7ca8b15122a1c0cb879d122e0e4c53f8b3b024e2a0c2a781f5149a08641e881cd095224645bc801f150a08a4329865f0cc20abc15f829705a6023452f823303de1ea2169c3d1062e0d2c1a3837f045d0afe5b4871b02ce35f2157c6610cbe1c4c2848507055e2da2114c563149908661e8801f150a0b8c3418945159a0a7403989e302da058c32f8d4083eb049c5418a89150e065c3ce891715a60e4c48f8b0112322de453f896b180e043440181f483df2a1c53f819713ae0ae418b879d1242232c48b8393123e2c0448c896b0ac61f3c31d8a810f723d4c2ce81f7030e22441f441cd9516049c5418a89150e065c3ce891710c62b4c1c9832314fe29bc6c987f317ba0734526907314161a9c1694127803e2a143ac86590d3a2a2454381970f3a245c1c98b8f064629fc4b58a8b0df2293418b83d1024e364c1a181cd05763e0c1ef90730bae2514566897d00e62bac6a0871516fe01b438680fd11860e9a093c01f08562a1200fca87003e2a240cb879d1232) (q (ReplayFast.packedGroup 6 0x1c6449f87af1e0a153c3018613063a1c1c6188499111e13d403182931ae2290a18ec2d50685078e5528ab1153a2a4c39085dd093a24ec5bc87a91216243c1de85210a5614cc53c81e308aa336c40385a3084e162c2b241e3954a127449d8b79127a238c3228a9d12fe1c841ba86eb148635c42ef8503047a22d40f18513063a095c54e86db0b461f4c40245138caa113c34845098ca21b847ee444d97123f9a217c0c5104d109e29b85a308aa2b547a589ab09c201bc2d643bb82e60eea0f6c4e72175060626784d509a63c7c5e28c6a809301dc1828a43107a2a740c08ea304560e041e88303068e2d040f687210c5a01247ab844d0d2228b42138a690f061e045498aab156217a45598cbf0ba5109e03b818120e60c1452141818f060c0c41e8a9d15261c8450a8077060a290c1e8842f0302175c14985090446209c07a84268a131c8441e8a9d00ee0c14521842f03020a4c1818e790b5a1c8441e8a9d00ee0c14521842f03020a4c2eb83d1142a1e0c549806f09c620547a58af5084f056c2c88a791fce2062149c5cb0b8a01c4115851305260e9c052808c830310bc41e8a9d00ee0c1452183d106220c3c50a830315262aac4bf87211562060426c8ab3084e21242f785df047a104c43583b5003e173c28482e290d705ac0b98657044635541498512884f136430185cf09ea1ba40b58427119e195c0b9484995561ca441e8305061a1e0c1818a9d152625fc15d8aef18c229e485d8aa51cd2358465689410866232c0ea8848903324546654181955620f454e8305085e2ac454985dd0e520c3450a8783060625fc559860905762bbc6308a790a6e42ec2c88e69195a060421945d38d9a1b7440c442f94d22a4c1828a4300ee174c55885e9107a2a745a08a2d07a228543c1830311a210bc46c834b104e056c2c88a791fce2454637459186062a4c85d8ab31cd221aa217ca6915260c145218ab10bd22aac394872b107a0c44187830d142a0c0c54e897f156610bc85d8aa51cd208fc45585910c06184c3088f050b9e0fac45c48d194d22a4c55885e9142a23445348a93156217a41828a4307a228543c1830311b23bf41a58a791fce209c637815b122923665348a93156217a43c1897f01a6154c4518ab31187182415d45d3942a230c2eb8a691562174c468c4e7085e2aca461c83d153a01dc1828a43168228b41e88ab10bae29a441e830514860c44187830d142a0c0c54e8a93155625fc39587290ba62acc21790bb154a39a411f88ab0c2618442c88f0507be0fac3ea88b980aa0314209831902e516463c1893d1276228c4718b790aa615445c887a9082a1642455c7291ac232b44a0843311963e1a217c305152625fc53c8fe7085e31ba435c7830c122fbc3d7483d8cca41fa415c6030b11209e5b482e50309206663d8aa48f97024c0c287ca90071b8c0ff47d78a7e14e400c47c1850e09043f747b580ee1ed23b2c0d30d790b9e3a28de8854f0b9c15346df8bc214944dc46cb8f321784561466f8226099a315c5251d9a25e201fc4450a3e00fa1c3c651070d18961258d2087b30c341ec443d8c2a10f21cec5230739021e368808680070c2400140bd8f0602f2276c60d09d90cfe32f833e8077168c01d40438dbe010a0d0c06b034101ce0fa80728c471e2c68a45ff8f1e1b2a2fdc7950cdd17e603590228b5b16b42ff45f78b5a18aa0bbc5ad02ed174e2d685fa897316b425c41798b5a05e200fc5d3003d173e2e7801e82e705cc00f416982d2007a2e0c5c1003d12c6258801e8b9717dc00f45c58bf2007a2cfc5c5003d05ae0b5801e82e305c400f45458b96007a255c4ab003d14fe312801e896b12d400f45398c46007a25bc4b7003d12be257801e89df151400f44e78a7e007a26cc539003d0f663c183d8887b14ac21e439d8c1a139a014c02909b1021e00784ee8007000c043437186da0e72190c37106410a8e2d882a289af3cec2cf422f8ece135a0b2cbed045d00ee01d816488cb1bbc4e6434f9172375a0ffc401069d010e0218464834306840ff46b38d66290a26ec4dd15391c4e3918dd08e1f236c558470da10a2ac2381c563126d145e3758ef68997132c28b40478d9e011a37cc02b11b1168601585a08d6b197435a4035805a00d213cc6e304f1032637380c8828f0dfc0a3454b805e152a365c65121510f5e03783d68d5f1e6455846ab8ae226ca353c6e3132119be32d8fa4815f0c5c05746278a6e2b6a127c5a3049d183e3c78be081371d7c04d45d58dda3da210fc657043d0e0e32c8764840314dc10040438706010a2e8cb59156517363ca89b68b7b194475d45bba03a29a22c3cf491561158e6ab8ab28a231f044bf44f58b9a007a25ec5d1003d12ce2ea801e89531e3422a85a9120e26ac41a449b85f21df223ec7d70f3a0dcc508422f80e203c48188c41045d00165ff8005127502f62da85bb036602f222eca450bba28ea0d4c45d03523e22239c2410d2a300c27d875682bb05742dc41a983521d5a238cb790ee5119e18f89a480e71c5c039871483972ac453d8fef0af631c445041978d9e065c51e416597da059423381cb166510be57782ba867b0cf478c442d8b7a176c2dc43cd8e02126c37f43878f1e26ba1bcc2390c2d07ce49e85af187106160f990a68297052c0c24343933a0a2218ec5370186080217eccc114e1) (ReplayFast.packedGroup 6 0x29145e885e9147502fe12d866506d20d9c521830506d6285477f8301106a1cfc39a8ab103be0cb43bd817b142a25fc3908257039e0b8c52b8007078627cc7d88869127640b449781b305020a1c14287b1171a1fa40fb82210dfa1fdc4108897042e0d6c05f82a4839f077c180872108220ef41ea87690f4e40b452b89290c063f9c4348393039e09fc3d880191da639a208ec11d058f169c47841cf83ba340408e82c71a16073a12dc721106a1cfc39a825b15260db451d425b9dfe1dec1b486eb0602025c175909906da291419c825b05e90ce60ef8eff012e02541b38a3705ee24ec5bc87a50f4e312c2eb83bd0b76068c20883f51f2a05aa17bcbad17ba0f7c5198f7f08210bae1b38a4315620c141b58a1503be0bac19682f70a72096c5528e691e0a19145e8893b2052175c0038499097a05ac52b432d87be0f942088f7f14ad0bde7f38a790f6640b449d83bd065a0f0c5bc8aed14ae1e94534816b0bae068a175c60915b239a42be825b14f1097625a871484b71944429424b922e0e4c30485dd13a10086615802083cf01e4377830105d60bd43af80c883571bbc18080970a3a3d0c17a41a782d6007a0c2c1730b9d00d6325803483031b7469040a987d607da024c36b142900d632686f8801716d40d3863280132acc41e8a9d0e4200d40048a430092002c1118e02809320f401a800914861c8454e80a90f162fb432886dd084a1a42005c83d00922aac0058a69006a2a7432887210dba1a4421b904f089a2e2453c852318d6061444f4009806a20f454e86dd0ca22aac024800b0152002452b81810f2a06ac290892d1acd005618f8019174e00541dd41e38c0614fc3eb86310d8a145424d41ab953a1b7432881810f2a2a4c0d58609125a139c6b341ab830229a45498185113e06ac49e893b112e22c437b81e3153a29a460d85b5142a139c3de41ab830a231444f8a690f5e1ecc00e874d1ec6078c60d863303560b0a0c0ca69152625fc53c8fe70a4606040c288c503c607340a286311c96007444241e38bd22ac20c2c39312121bcc3d74009801202a641e8a9d006a1c840058049155606141ef86e10ca20f9452b8691191211247bf80a8830b1c8454e803f0b7a290c5348a93156217a40c281cd952625fc53c8fe70d49061654985e906022a7439085bd14861b84328885300320b9c395825712fe1ec47bb893d077a0f0c1e587e914ae140c1f988251a0228541b58685039a323a01fc6e10ca21d8412582f708521df423b8690806b20f454e8049001600d401f8aab14d22a940c28b411486095c7348a93156219144bf81e312763c142a78b3b07d607c40fb8221111e177c3db83cb01c624bc49887e91c26225c0e0833906b6079c61841e38e521cac4bf8b7912161edc2ef8503029a0d4c45a81e304773c142a78b3b07d608820f1c93d11c608ea0c2ca57107a2a74024800b006a00fc5558aa50c8a39a45348a93156217a41ba8a43208e3b7c1e189310a52149c6568f770382184c30880ed87ce07c402a888f1c7500fe5558aa514d22a4c29286091b8d00d60f18a57145a2aac55286451cd2002c5348049107a2a74549823f007e0f7c1f683eb006a2db467887d10a4a14a429385230c2223844738221040601545cc871910ba222c4008c3104fe079c4a28a4306d2163c3428116806b20f454e81e314ae2a94516825b0d9a012401f83eb07da0f7c11f800b14d22aac549897f01da290c55885e9006a061407183cb11750616394872b0bbe140c0ab81f70fb62114308854f009a0bc46e3893d05da20c412e403581c2191439485e9117638e41e585290a4e177c01a81f719262ddc2a740ed94ae2aac5528645001629a4024883d153a25fc390832307a20c5c076842706320d2c11589450faa06146948ab109361ca428f807102f605ac219862a884f0e0430240ed94ae0c5c1e8800b107a2a7402d8347085e03b47ab425b945a0d9c1b78369142a0f4418b8f57068e03b63f18c88807f28b4552823f1cd22aac7828c8f127a0d9c1b7836911c628541e8831718f62e443168f57068e1b3422d803f01d9078e5168aab154a1914734800b14d20124549897f07ca08fc55885e91c5a3ddc5659053191e0f1c4a1825b0bbe1f041a9400b809220f454e87210016295c0198e69154a2ac40f1837514860a860038cf883c728b41f2823f191e0dbc3c68a14801720f454e8033001502a618f86dd0ca2145c00782a080172ac441e8a9d00922a4c5558aa51cd2078c0058a791fce3abc49e8857015241cc5a08a15145a0e4611f8d4a81533abc49d8b79127a238c394872b153a25fc3908a431ae2309c6e385df0a06139445a80a904771b6c34a40a98a5e3abc4a088cb127a238c49d864512fe00d411d87f517221e34141845f09022852005cab10e4215c4005878d08aa1ba466d88070b46080402980a90f1e195c46a829385c6259a005caa50c8a0e242a4897f0e420dd43758a430a260c7c005800f015a05cc1a1893d12760a4c44b434389b21ebc782860307be173c1da85cb1efd0a4e32287290e562de438c8d710bbe070c41b85350846107c1c8400f8cae3462005ca430e521cac2a4897f0e4223845bc890b1ae20a4c2ef800b001e206a149cb01127e1ebc309854f1e0a238438c864507120a4c18e84230e0d0a4e26c8645071225fc4708b0116f2))) (q (q (ReplayFast.packedGroup 6 0x29d22b2cd791479143625784e88a13148c03f450782d2173a08ac61f022a398a25ec29f08cd0616277818481130c2404444b98a0e12e222fc20b0b090fde25b831a801b003420e83f6889b05ac1da442f89f6109e0428db4884b12bc00f8049809205c45de44118f2a1d02204c7c50d010fd6192870487cf2d5c1ddcf2f0f5e18245384399803e37ec2e7439797b6244a1c1cccb14f90db65b28eef14e10dae5508b0515510da64dd8e7306950d4629b8fba868b12ac046417982f203420dcc1b919c109c63048cf6843f025428641918b4614dc72a845504021bb40c887d312aa087c2eb80090c4e2ac441a86551cc2151c06180710b36147c4ca860304e21df43a28cab156505064bf820302822ce423086b086731e0c1cb85b6865b1ed452b431b888e219a17bc4b509e901b60118d49162601b425c42eb8f2a2b742cb42c7819e2a4c54e8aab1b72312a0f0cab103c22a52162c7050e021d3425042758dde09d2152cbed1f02023214dc78f0cc2197c65942858f223e0407a41e9895e1c72063c319068e03d40638bec829f0d143c78bed08921a6208ec5e1029d02fe0398acc809305ac0ef8d4902e50116022811d1fce2a4c77f83690602290c05f804906ce014402386ef03ce01e417a8ba10efa1dbc1238df10a2a147c55881e91cd209543298dcf1dda30cc5e481d114ae18dc00388c683d31ebc150894114ae232c7bf863703a243020efc4b70cbe1c520eec3eb0ea6090c4bd41ab84821fd208ec3690602011452180bf00920d9c02386ef03ce01e408e8a9305ea2e843be876f048e37c40d5851f1dfe2ac40108eed03ba00247348ad90542295c1db83b302e61e2c25d85830b76180c2c941dd8a861c6c5e48a5719ce12dc003871712ca24ec3c38d4317ed008637785d5095201c40ef8020823b077408e41c78f1e197c0b983b883671dbc0f440c9819212bc72f801f09ea071c0d94281852e405c171859f1ed9097625a82e2834717ac2f383cf038621b20cec3db1c9209820cbcf0f0cb207d438a84b5096e12bc17180191efe119a0bec31f12e9032632c876304b901161b48045017e0124023c0c9012a06aa022c36d147e01141de80bf00920da41b38301008e1b343678f3500a2079c2ea82f521821df40ef858c808f0db45238a3f008e1dec6c38799123e245c580839302fa402a023c36906da291c0228049147604a437880471e6a29143cc8919122e24845bc83931196153c59d8c97033a056e0f888fb03ee17a462582b901ca1cc460382c31ecd011e1b68a47008a28ec4ad80470b761e6448c891f122e24845228b7912922c041c988cb0bd2312c7a9854f16761cbc0fb8149078e0392023c36d148e01140248a3b12b602fc0948799148a246448f891712422e3c1258b7912922c041c988cb1ea6153c59d81f7008e056c3a28eb902fb0d443d840478f4a011c2f782b50595056e26c8a3b12b604a43d1872f06360524301807502f60f1c2d28a331a9203bc3c3865f0cd503be38a906f095e01c2022c36d12b6291c022819701de3cd451d815b147e1d4c3a88799148a246448b8b7912920e4c3d387a916761cbc4c4415b86d201240ad817c81df0da4375804902fa02fc2898369001e03bc07a8197008a1d141b68a4706ce0c043be8515147629143cc8919122e24845bc839311961ea42eb856d111a115c51b80751a8e0bda0cbc0450e8a05f41b4836d017e012436681a30a26003c07a80ef032e00cc51f41a38d9a0db405f804906d23cd436783010efa28fc28e80c8808b0a04366817d06d20db452380bf009229141428b7910ca1ea42eb845d09b201143d7893d171e0a6c289800f01de15b4446819708ae28fc284865100e21a4c0ef81690b9e007c0d18b491bf63dfc0878e6c85370db402483691e6a228451f815b80a216a435380c8808b05f426c86cd06d20db452380bf0092180c03a85cf0b4a056c6978a3305363cd4367804485371364289800f03090a161b68a3b0d9a0da452380bf0092246449d8acb0f5e28cc30180750f9a18242d282850a26003c18f896502e603bc06842858d9a0db402483691e6a2284022c045147d0a061b68a4506da1e6448b8393148e28ec5658a331242232c48c8b7902fa256c05f804902521e9c3d487b118721ebc59d84d50bae11742f783eb1572180c30881f70596177c39785cf0ef63cd40b88bbd0ca601ca13ec3931b7a34ac110417d8b760da41b68a47017e01240948367060209f451d8a450bd21ea4497892912662e3c1c988cb0f323854366817d14660a0420881d10c7214540f3877c85030da405f804905c60fcc0d5417d8f5224a41c98b3b1266232c5a783e5061a302469783990e8a0b5c3be81f70a2a204431c817d03ad09f61b68a450b760db451d8369148e0c0405f804906ce17a43d4892f125224cc5c7839311961e64366825b00ea1824273880305ea025c204802084b71ebc6368630817f01241b48367017e0c040e7411b87d60fb416540458f2a046c022859a839f01443778d5d058a09f2024d0990092290a0d9c01905360e0a0acc20b0b2902fe39a836904b602fc84c836d02b2291c0648d3482b302fc84c836902b2067625485ba82b302fc1b681b3017e0db4523836721320f7c1f28a33106a077c1ea87788043169c02882c7023a056400c8021033a43020d9ca470e42) (ReplayFast.packedGroup 6 0x271c2ad41a3947a286c36a8a450346117467641a3947a286c74b8b8f0daa291c4ad8a450e5a117403380d7147610cc09cc60919fd042e14e862a81f30f241098eb681c7149407c405f93522462014c045005229a40718aa515622a4c2f48a43153a25fc559805f145a1bbc180810b142a079c0e7805100f20e1417a8ba10efa35740d982471be208147768515186622f40e88a570c722f2423888c682172ac4182855315662a7431e8a930bd225fc0708139117614a429383c90216155442a88c71276300470a841b06ba0fac02a82ff109e3c42085cab1152617a418288bb07920f0c2a98ab3153a18f44bf823103ba042c37b81490de2082c7888241106e3a7c426405f8c7a17a402f82110da208c40d185531916054c0a6882f118e238449d87db1086224c78b8e15059a0fa411081d30099068e3c1830906160cec2a58ccc81c71a745588a930bd2290c54e897f01c628b41828553008e285407081a30856002440e87730216319449786d90a52149c3f488e91e2208f20d1cab1152617a47f38c6314f1011e0e7804682172ac454985e9153a0024555881d058e1c4c63285290745038e3718ab1152617a454e8211060a154c5dc83c901c610ac004881d0ee6047449784e70fd207fc1298a1481c70c145598ab1152617a44bf8fe714f2148c1ce85991dca3694463893b02361eca02cca95156a0e4c59d89831fde142453d4029808a00a45308a6314d628d43ce891916f235c43b389631d56053442181530fb605240038a49123e2dcc5cc8b8b0096287c4c586d5059a013478684850cfa117c1828e208053123c0148973153e3f84546879d1232245c4908b5f16f235fc1c988cb0f521dcc3d283c90de217d45508c8709a63d9c4da8e1514e6156421580e11532325c1614029891e00a43ce8919122e24845af8b7917320e4c46580e31d561edc0858b4b00b2068c3678a8f133e2aa44eb8767136a3854770823301c2172431c41a38f3a246472e832a82171e7448c8b790f6e3aac5af87810f060c24185858b0a961b3c4cf855081c71e7449088cb122e0e4c48f8b0112322e645c58983156a2a9c54a86cf0c7a397465783050b2622cc79f8613035a26d41a983c10bd60522014c48f0f3a24645af8b7917321c1c5a580290aa6001c75580591166038c215877315be15342fe40598efe190c02c40e396f23b9c4599067149614943d287730e4201fe3ac819680531c1c014879d12322e645a589211196245c56983930dc6123c55a8a9500fe10ac2378401212a2aec50b900711662c6c1b88c010416084c1ad802d0442068c70a407f952a2ad43ce89171fde01fc53d40298f3a24645cc8b4b091e00a4071842b019e1b8437e40e38f3a15943ce891916f23aac5cc8b5f1cba0cac34280598c82016408540298f3a24645cc8b4b123e2dcc5af8a950b0e28bc7f88e5d06ee0ccc6458c931c5238c407186411b4a121401482b10df11c1e182848e8dfb275c51245658daa158c51284ed1441123e5228a3b13ae1e7452285e9148e248446589170726385448c8b790f52247c5808a3d0e5e033c4da895b09da28dc2158565147e32bc2ce81f7180e03920e7c301070a073a19dc3090f0601843db85f301c60cec24746f78a520d4c2a581490ab2229447b46778be21ee22a9c3cb0be6038c45d433b879617cc19d8552891f2ecc247433b9152228c428892f067619dc3d5458b97162d7c5bc8e5d11663aac3db858a8de714b4297845e83170f2c033818b1605117e031814910fe08f4220845e809305ac6be80488ddb18f401b8ec30b390cae3cc891916f23aac5c58ecf11ee05241a98c190616152c19585848d331a643cc46e18daa08445c1891917162de45cc8e5d1d561edc4b88e310292152c48d46b18f3a245c431839319d601f2352c79d0b1a1a6620589188bfb0c145bc8b99130222cc0ba8f110a4e17f234ac1111de11a4636889131549029e5128a91149e2a5c0538a8e8c97192c55046859bc6084471446818c221d3467b46759a261f2230bc6090f3a245c1c987af0e9a007448c88b10bb214947c58e890b6a26d40a180b1093e185a335c0d7146519365f588b68bcf128c3cc4555860a03845af8b990e120cdc78882b50cea0d4c3f381488273038418288990f0a38e44538b9310a2179c2f585550d0a084c1d1804f021204e2325ca8d1786294209ac135117d17e670a86310c66221403082c28503194c14084b50bf118de22d8d228c5b3f8c6e1462b89ce1f5c17b4379931a14b429783788c3f14942ec89a680ff148c1c98b3b00fd0bf617e8a0c85ef0bdc2e78171003118167648fc6805b370c301802c8bab347c06845678f3a245c4318ad31b862d6c2b38a4a87ef13641fb45d3823e16f63c5803a8b771b9c32c834e8b5314bc133459f8f160c7c2348c248b2f38744cc416d84820a343fa40f9921e03e4459410b8df20cdc334816c8187042c06183d715e9128e2ec84178c12149448c8917124226d45af88b107260ffc46581b70aa216d400e8e91082e128a2cacb63007e043a27ec4fd12c1164e31e86cf0f3a245c1c989190a9e397460c835b044106de2f381b6841f18fc393820e8b232a446b08a8e841f083c33d435588360d52016c91715a637240838588805700bc015802d1ec2256a2c6ce4f12b5162e185854b166a19f22c1ca730d9e)) (q (ReplayFast.packedGroup 6 0x109c2f6811b09f63b02079c02b009a068c11a802904a61e7448c8b791d5603cc3b3879d12322de400382590f4e0f2c2c6814d02920ef449088cb122e218c569839316760dc416581f7013e18445c687af07be1d1427d8ec1149629dc32c807f1afa167c22640f38f3a24645bc800704b21e9c1de87a50bae3aac48b8ad307261c645c5858d0052152453887df1d86131c2688305149e1b9401484d9008e2834579811107be074c1b08a91046e19643ac807f1afa1a0c1fb86c30852167c0b580f3030a40945df80d084b31e7448b83930dca033c0588659149e292c764881f18722eb40238566846b01340158029046a094e3728913159211bc58480390c4a1f5a11ac6e51fde1e7448b839315a6218c3d78745008e29ec50b870f193e36020e9c63f161a19fc382874d0247082c18e402b8052013426c81a30a9200ac54f8a2701ae2944058812303fe200c4978b8f09b9048e5468a9f12e629cc7f187f30f3a040c48c891712420f241e58b7917320e4c43188cb0f4a00742f681230292070c272852f0ffa31dc0738481173a13ec095858082672a7c3cd891916f21e9c1e4891707261c6467685ef0bda25cc340826f027e0e34807412390c60e4c6758af9201d02c6390807f019d00ae01580b100521e7448c8b7903fd02c606b8029009a13640d18587145e3fc452c879b12322e2c058870d1bfa1e0484a843706ee01fc0698d7d0b8a15b2058c79b12322e6452c89830e4201fc058402b81ae01340d1869d005215240e981330f3a24645bc87a70f4a063475589211196245c4318393171600ac36a895714422894091876702922204118867f0efe19042314231841619a40fec32709ca22ca015c79d12322de43d387a5031a3aac5cc8b8b005607f4510821112e223e469841fd8f3a24645bc87a70f4a063475589211196245c4318ad307262e2c09184091bfa19e41058327144a1dfc320876719d61412091c18d09a21f7c0a9860d10fa193c09141338f3a24645bc8eab1242232c48b8393123e2dcc5cc8b8f0d3a1c8406787230e5a1d640cb8a4f1496315c7648a1d169a33fc3f9801d0daa055c4228903059a08643aa82cb173a04cc5e041d38f3a245c431839312322e6406b804d03461a747f88a7b1fde1ebc00e81d30e1a1dfc31f8ceb15f2109a0e9c74514b2260c390819701632ab4392830503f902662d181d2809b01340588ab5002e033c55a8099152d02c6058879c83a714dc215834f15922c2401c8e1d133215ac36285f709c614742d68ec70ef902c6058804d12322de401481d303ff15c421589130b462c243b98e1d0bae1af20e9c3010dca245c431839307760db43d681d1008e0bf20e8c9211196245c1c9891916f2357c2ee872104b5069e43183930a5618547978af919d6007421340b18f3a013437281a30052246448b892111620e4c569886311963b0c1b88047142e2a543048ccb1b860eb43d780b114f61d1444283310986173409085db044216e405682e88183119c00c40b1952a00a40238a17199618c453d85d700f7244c58485a30b2d01360268aa100f62a7c04c8a8c80f72a7c34e80cf0de210ac53986150a562a7c54685dd0f3a26d41ff8916809b068c014854900f62ad44c38a310ac6084474b891917162de41fe8eab12e2054c43e8d31156a28c474b891917163f0c5578b7912e23aac4c383fd029a1f640ab88450292247c5b98b9904220b34026842b1e1a29f454b8485017101ee0d181a700f602c436a8099144902c667685dd144a33b42f2879b12322e2c79d85e316f23aac0a4814d122e2b4c1c9891f16e622c45cc821113d60b3c3bf84851d862f0411080b10c32030467b407b834e068c2c38a2f1fe21c343cd84090efe1e0484a863f0c86190448c843706ee22c460f81d301a6161c3cd891707262464432807b03a1074e26884c50b6a18542158a7a80f7161c3cd891715a60e4c48f8b73145e1a7401482a9077e274c11a8a59046e01ec07a8a950c123b0c12c83fe83a306244c18157029220fc437823d079e02c41f283a10f620b5c14541a783461a740d3879b1232245c4908b8b16f22e641c98ad3119600ac0e8872f0e5a0ff41b8814d03a63b0c1108a250bba38520e9c72f0f3624645bc83fd0e5a055c42282f102a60534391891715a60e4c48f8b730422097c6928ec304721e8c11083db0c320ffa0e8c79b12322e2c5cc802b122e2b4c1c9869d1fe20c1476180d7152a07f4304872509a613541ff877f0cf9069e2c386d50cce033c3968957085628840e98a248347068c52381a7148a07442af80471406291434e8a3b0bda17bc3ce81031232245c5c587190726218c59d81ff0de210ac51b80751b021fcc00e842e83ff28f44ad80290a92290465b81e7090621e40a482b5055a0fd433f41e795961c0415684cc83a307445a941a7948a069c22e855e834f068c18086e5148e28f44ad8a4500521c84067872d13aa145451d845d0c12069c33385bb146e074e05c879c834f1e6c033891712420e4c4658bff0c6a061c21941a38052068c26c8a3d14363a5c48b8393123e2dcc48c8b7917161b54523895b148a1a740e88ced0f4e175c1de818d01ae28ec51985ed1676133415a820f059e2904246875907be065c6be816b034e1c2c1db41d195a60e4c51e8a450d3a1c8406787230eb2065c519881f07ca) (ReplayFast.packedGroup 6 0x76c726822110461fe45bc8d711242232c48f8b011732403c2f687a5099e013410b8bc1016a039c29a841f0c623d9c16586a8809b10143184011860a18f40a9815707b620fc105816c800700ac014801100061b3c31e879b12322e2c5bc883303a6013402b8a971ae2045c0a4808114fa022426f867b0f4e05f610581fc8113055c48181530d9e1e6c48b8863123e2c0448c863d0a921bc437988b3168606a404440818d9e1e6c48c8b8b1066245c5698305010202ee5d482430ed9020631e86cf0f3624644598b8b16f2074c6b8811702ae240c439815310fa001c2a48081165232ea040c63d0d9e1e6c48c88b30a6e15c452d891715a6247c58086f101020f7c171835d038a13ac12080bb0eae103c13040818d9e02041f7835d038a090405d83db04c2012403a841302f902063788b390c7a02043ab8d450d51045e39685ed19d9015e367879b005624645c5883300ad01d62e587370849015e367879b123e2c0448b8393123218f45c58b7903a62b4c182818b0dd9013600880030d9e18f43cd891917162de40e9802b10662484465891715a60e4c48f8b01171e00a42a48a47147600dc7a9804d0a421e0c03a857100ae301c2f78a330ee61ea41de8139009224944e3822103b6045c4118e4d04ae085433e84190a6a02b415d815d896e180c25941178f06286c359823f06c2107c05d853480eb1b3c31e8037129228ec5c58b7903a601d467f819900c606b473b404d9476291c00186cf00561e6c48c8b8b1066245c4318393123e2c045bc8b8f0c7a004401488b30606013429b8057180e17bc51987730f520ef44d380b380920ed417282e30fae027e25a84b280af291c367863d0f3624645c58b7903a6245c1c9891f160228ec3678b3b0331013651d86cf0c7a2e2c5bc81d300ea28dc67f8ceb0331000e008802b15522dac5ab80b30f06000c5958eea800700a42a4802b147e01342b88b791d5625dc54787671ae2070c0598b9902a6015c3668f6b0602000c72680070daa05244448837029a23fc4148719048a0a2408b8219013e1e7208bc77f0e461c1421182c4813f2484465891715a6294c4bb814d0ffe070c3c1809f091a276c55183df00920d8405d81170a6a104c5ce831f02560ed41de87ea800718241ed800303a2308202bc5710f36245c1c98ad306e22de475589770ece35c40a688ff0f36245c1c98b8b0efe015c10c872311820c54218405796f23aac4bb87671ae2070c4588007029a23fc0a4880902ba39345c588291086015c122879b1242232c48b8ad307261ffc3c1877f13b60d8405d81170a6a388470a8b9d0cf204ac3d18b0282bb1e6c48b83930c1209c470d85330bba00743aa84f71a9a057202bc79b1242232c48b8393123e2dcc3bf821105660b344f58d25059e086402b87a31c2902ce0148549005628fc0268a8f01662daa0aac38500f212ec02882f5048e0552059c5370166168c2b88b7917320c1445986670cd21e9419b85d70ec902ce4bb879b1232245c5bc800707262b4c3b38d711d56294c0a6814911fe02cc18288b30c76344c31f8485009208640e5861106e2276a0e5ccf71f061d1405684b70e3e12cc14e87d681670e4c3048e1b0bba08641ff404d92ee2a3c7f68a750f3a246448b8921171e2e2c5bc8b990726232c67f87671d5600740a9814910fa01343bf87830a5a13941058003066612042208e150f4619fa026c863072633ac4864011805600a42a48a45154e2a5455a86cf0c7a1e6c48c891f122e2e2c5cc871916020e4c5698037195e02cc2b8853703961e0c79f82b1071201344e381db03e20214726888f107e0a2415a86f10092004479284190a6a02d405d8b03038a0ef41ef8925076e02b414e84b700c31f5c25940118d9e1e6c48b83930c7a247c5808037195e2b4c3c189c703e223ec0ed8e4d10da1ff448c8b8b17323cfc49088cb13061ccc0308cfd099e0f3c19a80b5004a004420f8f670c622ec4165c12b0f5a071215acab5155a40cc37a841f18610136367879b1232247c5808917072632bc31e8037152a127459d804c85632a9c367879b12322e2c5cc81cb0f063cfc48f8b01122e0e4c657863d006e2b4c4328a9514b22af40ed8085101e20fc82b88bf1b923c145b2825f8482058a026c5310099072e55386cf0f36246431e8db081672ad4367879b123e2c0448b8393195e18f401b886315a624644c18a7b039614b42978d2b016609664c68c02839718f44598ea906162ad44c18a7b039633ac1cd423587be07120e9c72f0f4e0ad433d41a38d9e1e6c48b8393123e2c0448c811b078e3c8208dcb79137e1b3c31e80370b3a03ce1f28f0a809f14ac63f404d97322e2c31e86cf130607c410188fb011222cc79f83db0416316c58f404795a60e4c1f283590f6500ae0158a97130e2a8455a804d034600a42a480f304ae005c129879d019e2abc53e8919122e24844cd81030c7e0c145bc8ad317260f241e58c271166327429785ed008e013c0a486f314321034438823d0462388c1f782d905aa1fd2079c02b152e261c5508ab5009a068c01485491462158c82082111d2e24645c58b791d5635c44b8815310fa02c4698402b809a068c014802b01e6094c5468a9f12e61a745398fe30c5a1fcc3ce82591232245c4908b8f02062de41c98ad310c6395c46581f319fe0f243d28bad06e2))))) (q (q (q (ReplayFast.packedGroup 6 0x35405a8aab0e7a20744bf87430ece35c40a480dd127a24ec46b817d086103765588a9d0ece290c0148a790d3a035405a8aab0e7a25fc6b880a98152052205ac6f1016a24a41c987b31f060f7c07a80510bba14ac06e40d58d3a2a74558897f0e42002439180b10cb21d642ee852b0e2a12642da88b711622274577893b126600743d78d71010223fc5c2875481132acc0028a42809f290c558897f0a922a9431e80890712013c0658aab1cd23abc56c893b09b22de406a40cb816a24a41c987b31f060f7c07a80510bba14ac72840b58f4a357c2eb801e809f18f400480b512520e4c3d98f8307be03d40278050816b2ac4396872f0e460e2431e897f1ae2052441b830503ba0a3405a893d1276225c272820b035502d62a78d2b03ed028e7c180f5016a0142044ca431562295c0448747054100460018ab31526290c54e8ab10052028c3668011154a039c0758a57024628b410886910cba196c584846f00f634740658d210bae0c1416e83bd1771048e0018029153a028c0088aa50d9a0c0404c40f98906237c0fb40a9967604fc3d787b10c2202a204cc09904a503ae0018a43153a2ac401489f3125e1fa44c28a2d19ce094a073c42b001100463668ab31526290c55885490d3a18f43688a2d00ae00440048aab1cd2039c56c838901d624bc498892911ae07041c9902f161a153c6b08f05162e184c33f8213024503ae1c48571156225fc75587671ae2055c031814d107e221c11d893d1276238c38c902f161a07ac5c884f3083a1182008ca150c7a290c558897f0de200440738389013e357c56c8f95125e1d443a986a110aa24ec3f48305138e0d8410182210212067441c820b0fe20ccc156828c81cf290c5588a5700d3001c42a82a1009b1a8445f4005800a2ac2008c6f1156225fc339804d14ae027c008892f12521fa41c98f09016900463048ab10bba25fc026872d0e5e18f46b8808100d202d449d89411196039c04183050022225a073c97f156208cc64240b5810218242ee872d0e5e153c00e8233016a088446283ae80d3232449e854f003a01a2026c007009a24ec040854f157a0f943ee82208147000c5598a93153a00a40518aa501ce0024555881d0006290c54e8ab1005203ac497892911ae215c1c98fc30862304c516820b060a271c484841904a6182456c8533003a1d3402a40eb80062a745218ab10e7a25fc01487671ae2357c031888f01d610c446988d7072623bc18285af12121ebc586861108461282075c21104a628b2073c00300522a74051842b1549037643b83ff036216da051c53715662a4c5218ab112fe1a7431e80a300122aac734873d0542035449789311252235c47181c10726230433d8b0d205e32bc0ac87ae81ab2b6439e863d0ece32746b885d702ae053441f80bd0c06184430984f5044212648148b0d05b2171c47940bd9ac233c449d81eb19f5028e559863d1526290c55885490de2022404f860901463e546af8ad9118e24ec49787510ea61ecc46b80f90cf619e410580bd1562357c494887712fe131421d8911085a14cc0d8805481472a4c5598ab10e5a028c49789291266238c1c988cb195e02f659d8ab1110a321205ac393010208a2051cab10e5a1cbc54985dd07122acc4bf8d710f5202040e1880f02a6182431e80a3118e238449d8037195e01a63d9823300d20882051c87d0c7a2e2c051890f1166110476583da814722c45cc8b8b017a0ca419383251ec1027e29b805100920b8c29c809e811318f45218ab112fe295c18380070786238449d8037195e2af4101808504421fec41f808901461e9c66886bb125e24a41558897169e2eec0bf802481470f0c183872f010235c42f7892911762ee45a7817f16b902265588a4314ae0f0c4bf804d01021e9c66886bb125e035410988d709ad02063978268809b0f0c18385ef01ba22ea015ca9f1abe2a3200fc4d90092014412e801e8007000c5468a9f154200ac54c8a3d12e600a40268fe314e61e743f98919122e3fa43a38b791162001c1c98a510f663e0c1ef80f500a214ac051405180ea01247bf8f6d076a0a5c18f8071096e171400f404d80062a3454f8aa1005601343668f6b06021e7402880798c120742028c003154200ac54c8a8d005201343668f6b00ae1e7448b83930a9e28f448c8ad3141e1b4c29b857112e601e4028877f0f021a7c600803106c101e65508a9f1532245c1c9854f12322de46b8871912e635bc54d8773019e1ebc3d8808b04e6184c0c9900e80af168c180815480a3000c5468a9f00562a6451e80290a922de45cc800714a201d40248f7f124a4164459805109ba03ac02b4051860201441c28079039e06cc14c4057953e35c448b892107262b4c465854f192e271c11081db201e1fe44118e4d0bda085c3d28bc1016a039c29a84131ece0c7c0958235076901360018a9f154200ac54c8a3d12e61e6c48c891712422de41c988cb1ae201346af88cd093a17d42678c84809b000c5508a9f00562a643cd89170726153c51e8919000e294456980290a6e15c44b9805700ea01247bf892520b2013464b89c70c76191c324822104ce02b40ae81ca80af2a7c5508d6f1536033c67b8613026501360018a9f0f3624645bc802b153228f4014854920b201341e487a7056e3492026ca9f0f36246445989170726153c64b8ad3138e) (q (ReplayFast.packedGroup 6 0x2863d7825b0e8a175c085871680e7248446589170726247c580891916f22d7c2b88389060201e462585e900ba139c39089b50f52385412d83bd0572180c0108029148228fc3228f050116325c1aa84cd03e22e440c48887071e1562014c91916f2312c2f487a90572245c1c98921119638544da8b5f00ba35fc054801b00ba17a42fa84d31ece325c2ac80e10585008602484b3096e12d418f8c94801f0014010800f0f3a00940148a35148a01462768a3680531e7448b886307260c1c4068aa714f63fbc535862f0f5e1a8c7734025949229642768a4a804328ec54a880d149d003e002800f004228fc5198a410f3a245c1c9905e804300844068aa7155a1e7448b839320ae3c12010ca49200629644af8a5314aa1e744da86451232247c48b826f16be2de458083930c2200a43d48f05110207dc25382d91faa22ca007c30100061bac002800f146a291451f8a330f3a17a403c8919122e26d45bc886507262b4c2a7891d010a076c41f880f0195003e00187350ca61bc40078307101a2a9c535879d1232245c251886507262b4c2a78abd123a076c40790571b922b2c68282bc801f000c39a86530de21bac52490030f3a16c4349800f0946246421b822716be156472f80e1096a12bc50283850041001601280031486001406b8a5715262acc558805105f600247348ad90245014652b80510005001612b8aa515262acc4bf8ab10cca00141c4819114f23f9c0398aab001239a4757864512762de46b8808b04e600a40a6883711d61b6c05e40738f2e0282014cd71011600a200dc919122e2de41c98d71014900165528a931562295c003893b000a29e47578aab0ca61cd400d400594ae2ac40028e690541001629b86eb0ca61cd42d8800f0a26115c00285170c0618242e28506804b009400180d50f3a01cc5548ab5152e261c53e8a3120821b4c17d8aaf0c8a1e8405c81238f2e048a05cc91916f202e46af407381aa1e7448b8393004a035c00180ff024e2a54023873500e6136400f80750502171403841278006009406a879d123e2c0422a86e90b6204cc093858d147e28dc50d8d35064104ce5478a9107562892093c00308aa1ba42d8802501ae03543ce80ff122e2b4c1c9891916f21e5c727812307ce092c0fd80a9060a0e446cf41238dd2115426c8cb11baa1e3c32a82a302e6254411683d3077103fe48b83931d921ebc17d903a81ab009400180d500a2410206ac02501ae0352075cc7b15590356001805101a9037648f8b01075502a66b88aa3014b09cc04580a880e7182439a865316ca1ebc7c183df0e8a41bc039822d014a355418f83d50769014629b84550dd2168c10080510c4e3ac44d58cb101fe1e3c2358293054503565298a1d0da61e6c48f8b0107560bec52a40a18dd61cd40508513063d011e5538fef1ac22ab2012c003004a291c51d8047146e1fcc17d8d34808f009402340cb947e2914519881f20260f9445f8dc90de239fc12f404f84820a2a023c537148e000c02785a314661f4c0238b5281470b043d0814c804b000c0128ab5154e028c7f7879d122e0e4c6b082fb1559028e0128aa7156a000c37580a3009e415a051c4550b6201445568a1711ea3c12050c6eb0e6a1f3c00780f4811305ac2e2839880d317142e5807080a314dc2d280a0804b000c01286eb04ae115425485b1009e393c3ce8919122e24845698863172601445548a9714322abc53e840d0c8a044447e830506c222cc61382410a5e049a028c003004a013c3ce8917072624645cc87970dd611542d888ed060201a4028878f0caa0a8c0b982270d1215bc3d987af07be1d141da877d0a3e3dfa034c79d00f234341f34051920e11543758bb70d2e1e4c41a82050606171419b80d31e99013e476890709521bac2d186270d56255410087d30caa20d4743853b0a8e166c10f807105c6172c29e85f6804b0c04012402984e60522012c3050dd611542d880251c9e1e7448c8b8f000e293c52d8a5503e6292a012c90709521bac2d186ab12aa009441a83c30a8e293c52d8a0500e2308403c85ca804b396c09d80d30bae22ea008d06f057d000e0278003002229e47f38ab31526290c54e8ab112fe00a42a480510d3a022452b80d5016a2aac40e8025127a24ec46b8b790e863aac3b38d7100c6052443f82310cfe0c146138440804b000c0148ab115262acc0088fe714f2290c02780510d3a022452b80d5016a20745558a9d12fe152400e87af0e9a01a4497893111ae1fa40e083051a56225c2be80f9040607c4042852d0a5e1fdc447883f04c2082c788867f06663be41e483cb0e0a00940f58d0880d32acc7f387af00522ac45498a790d3a022452b8a4301aa02d4555897f1a5604fa028ca791fce2acc5498a9d156225fc2a48aa50c7a01440048aab1cd23abc654893d127617b42f788d716f21c643a18eab161a0524031823110fe3f2a028c06914ae18f453c8fe715662a4c558897f0a92032c397872d0ce6028c49e893b0fd2215c5bc8d7103861ff418288b3066e148429580251c160142051c7b307be028c1e585ef060a2ee2034cab300d22ac2027c003002229e47f38ab31526290c54e8ab112fe00a4027869d0112295c06a80b51556207406e892f1252235c1c98431003a1ebc105874d060a34ac48482210a5a16a206eca9d14862ac40148a790d3a) (ReplayFast.packedGroup 6 0x44c6138260805b1e7448b886315a60e4c48c8a6b156a260c36e865100522ab40168a5906e20c1401a8a7b204e0194613827d028619ba01ac7950c161f5c02e402d922e0e4c00d8bdd14f5006e273802c801f00cc001400b800a1a74013800b0f3a24640308b5f14da261c05e8a468017000c002800f001600fc01386dd0ca21e7448c8b79002a006c5368bdf148e2abc70b8df70f521e943948329057200d4459401b8f3a006c0288a3480371e74039858d003501ce53384ed14ed00563ca8853125a0b8c00a80930a7e0172030c5dd1242232c5c9891707262e3c304824b0f5e00744da8e150002109c13782ba8017000c002800f007e035c3ce90410cd6257c005403f96c62544700400f8006001436e8651004e1e7448c891712422d7c5bc8ad310c6232c0078a6d17be291c00b8cbd0f521e946bf83c9094e2abc52d87210e5200fc03980611b9a1a92039c9871c2e29f485b8143184e1412030c1e300b9003e001879d1242232c48b839306021b7432880790052003c025858d0bd2275c2768721007e096c301805d14ee006c51b405d90a6139c171801902e212cc2e781a11f99003e3ce891916f201745198c07001d017648c8b99169a002a014c7590e6a065c2ca8e00804f000c0198004801f1e7448b839312322de42c6800b1466290455e8acb0582022c4d0400b9232001c00d8a54800b000c002800f01ae009c5218ab314d22a4c55885e9145a2a940058aab001239a43228c4b17a224bc49889291146238c0e083931c8e40bc2a78eaf1ac20b543098141060a384a005ca93156217a452b897f0cca002c49e893b1282228c5bc8d7f1196312c3d483bd079201ca005ca570e6a194c5498ab10bd22a94332854f060a2cec2a9800b005229e40e680c11871002e29286090f5e00743a287150932002c2da864d058500a6273804900520f547bf80ef095e1d74030402989ce029401082f90fad009e0078005000619940138aa914da2ad454b898717be291c51890410f3a1b4c7678919123e2484676806716be2dcc58088cb05720ef42538073155e1e844858f310bbe05341a982ed10863f22013c00f01ae0014001808300522a3c51d8a9512de293c51286d30f36246448f891716f22c041c98ad30f6e04cc329873500ba3ad464b8ec3041a13e401381f70292321c538405d8bc21494602840a80530014007808300061e7448f8b010052063c5228aa7145e1b4c07586d30f3a245c1c9854f13062b4c48f8b010de2194c39a84a3060a08fc8228ec31dd60f7c0f880a1110e1d1419081608053001400780830f3a247c580891916f22d7c5c780030cca17a44eb805d09da1ea41de80a9005228fc50d82bb146e0eac30186091482139c010402992322de42f487a9077a0ae45af805d1242232c3328d7100e6199401440cb87562802054c79d12322de42f487a913ae0ae448b83931242232c70a89b516be017448f8b0116e6035c50e8e1114661b4c1d58d710bea134c7b385510ab21dfc070832f1e2e0b0a041ca3514d6258c5308a65143e1b4c3cd8919123e245c4908b7916e60e4c56988cb1ae2153c2df8c971d8608342c781f7029212fc40885ed04c633b47b3812f03ad003e002800f156629a45498ab10bd22a945218003010602a455580091cd219146258bd115b224bc498892903820e4c38086ff0a9e30e46b082d5093229e430186130442139c25984f5060a222c0b58bf51c2601c426084a081530c045498ab10bd225fc37586650ca61cd418280b9015229e47f381cd028a1ebc060c3df0e8a028205cc0b9127a24ec45180bd9b9a102a05cc6090bd21ebc12d87450dbe231a054c7350ca6139c05283bd1efe2ee4212820509c61a6a052c4e70092008449285390fae0954171875d05dd020e5498ab10bd22a9452180030dd6295c82383070786001c45e892f126222ec49d82050382036c55e854f09e22aac7348645093a3c1470980ec801f00140018665001e2aa45368ab5152e261c5ef8a4710821e7470c8a5b1232245c4908b5f16f21c646bf8ad3119609dc3d482b9077a129c0398aaf0c8a177c281890b10e222241a980e30a4e09041ae858f036a0fbc041874b050630c2039c6f10bea133c26986310aa2180c29085250041003e002800f009601cc3ce891916be2f540528a8f14762a5453884750f3a245c431839319d624645bc87b71732325c78d8b3700f9029600280730f3a245c1c9800f00960c0400186eb0cca029402384ed005228da052c79d12322d7c5ea89211196245c431839316f21bc439a84a3014a2a9c53d8fef00ca2eb400e83570a81029602485e90f52096c1de8603124a13bc010407396ae003c002804b00e602945488d0d12de2a5451d8a8f0b221ec43ce8919123e2de458087b702ea09cc0a48305192e242c1af835304822e42052c04b00e625bc54a8a3b151e000c32987350f3a245c1c98ad3060a325c76180270bc214943528e911c32110a013c57109ce012401383df01421d743eb862b014a0082050c04908061c5c38a80ef03be0a7425a83d5018101ce2b8830100061bac332879d1232247c48b8b0107262b4c0398983148a2a9c2a780a1155a19146b08f050c260c147758355116607c45c88527110e1182050c9211196245c1c986f10ca61cd425184e70092028430180210b9e029625984db1efd))) (q (ReplayFast.packedGroup 6 0x22c005405180060e042d2887a8017000c22a86ab040202e442385d7001500c6001803100a22a9c52c8ab5153e29ec367805f0026285a02fcb2d20b90146001803100a22a845288a73000e004c507405180f200c40288aa9130e29f452d863d0d9e0c343cd8ee71232245c4c78a6d17162de443288b315a628c40e985210a5e14ac2968259048213941308821107634cc58f84310e42033c39680a102920ef43d481831a59014603e803100a2294c53a8a65022a0c341f2879d1dce245c31f86d680a301f4367879b122e0e4c48f8b011ea624645c5863d16f2074c4198b5f00620214028805e80fb00c403e80790f3a245c5c7839307760db43d68125173614442ee82ba80fb000c26c803101060dfc052879d122e0e4c03e80a99fda010203ec0310f3a245c1c98acb12322de44df891f160213643cb86cf0a221d1c05480511521017e5388a6108ea017a018c0310ae201f202bc07912f206544ae403180f2015c3ce8919122e24845bc839315a6232c05d8a9915422a3452889730522298c7f0891d1676153c18688bf1b921d1c3d4815b083600c205dc79d122e2b4c48f8b0112322de45c58057017a2aa45368a97130e296c31e86cf1d3a301c08b830d03a6018c0a480bb116624142398352817b1e7449088cb122e2b4c1c9891916f2015c06a897714a62a3c53280d7137e17a46038b3b022e385418680bc81ab1e7448b8ad30726247c580891916f22e2c02b85710c7a1b3c2888f5303a600dc04280d500a22e6c18689c70925035e3ce89211196245c1c9891916f22d7c49186cf14a62a3c53289bf13ae17a46038abd1c2a1d9c0a681490ce219cc3338221045e15443d8878306a60b5c16d87ee810b01e43cd89211196245c1c9891f160224645bc8a531492293c8018a511ea6312c2a7806701ca26d40fb40578ae201f402b80839ed62adc48c8b8b1066245c569891f16022de4041808515522a5c5508a310e0618f41868117180e1eec5608af1029a02ae27d8486810b3dac55b8919171620cc48b8ad30726247c580808515320434513408596f226fc0428a8f0082045c6038abd061a3bac3088362810b2de44df8051021a2892041cf6b156e24645c588331242232c48b8393123e2c045298a5b143a293c52881dd0f76045c59d854f0b3a07dc2f788910156019a03ec983154e296455a8a9f152a415c367863d061a07743cd8919122e21941c98ad316ca1ec45c68f05157a22fc6e4808503b602dc23c883f101e388415e82ab0b09015e29b80a5018201f436680570c961b3c4bb8aa9010611f203ec79b122e0e4c03e8aa1151a0f945b2407d8f3624645c58833122e2b4c1c9891f16022de403e83c5078e03545548a970c7a0c3408b8e1b017622cc0a9815707b6240c23940d583462a3c30480408183000c2e980b98b963a52054c6f10f3624645c58833122e2b4c1c9886516f202a454c8a8d123a153c55e830d117e37241f28221048239fc405883902c502a600186f10f36245c569839312322de42a489bf01520ef41e3829b0f260c0c05c8a8f0082045c55e8611017b3bac4ed40b98f3624645bc89bf122e2b4c1c9891f1602271c0cc40a98f3624645bc89bf122e2b4c1c9891f1602219403387a709aa02a4603805102ae01044818611061a3bac3aa8aca81530b840c18d2e814b294c4af8a5b149e294431e86cf0f36246448f8917171e2e2c5bc8b010726074c01b8b3b0b3a05ec2f780670ee60ef46be81390143000c1bf829b01421e2c40b811f095e0402050c00306fe0a6c18087930c522fb412a84b7020209d2049c07915422a34045c5dd1185020e0d18061151d01f63cd80671232247c48b85dd0bca2c041c98a8f12de2a5c08d8a8c80f30c8c001406587a635ea02fd0050d6101766af87a50bc22982022c1071055000e022800280a32de46038abd033100fe2ee8a60805b014c014c6e90b46080422a86ab033e125c28f85ac804f30543d4400f96e21eba005c72119d9001e3ce891715a64172002ca1f14ce1b4c06e879a8007002c003802714d214945498ab30c122ac42ee8a43000a000c014803f155600240078c4b15b23e544888309061624a43a6874f1276127c02a88770f6606c47444029800e009c534800b15262acc521897f1562000c00286dd0ca20c04182800f0e6a02e2007c5250c122ac4555800915b2047437d89108017001c5588a93004e29a42f48ab31486000c00286dd0ca2002c06b8a57007e00540048a791fce312c291892f125224cc4518aef0726232c60e8ceb003a17e2005cab1152629a42f48a4312fe000c36e86510cca00a40048c4b125e24cc45188cb001600d453c830518e61fb42108f1e80170c045218ab100061b7452b8cd1117a03841028ba11429001e002800b000e25bc54a8a3b001e29842f085250f3a017c6fb400780162a5c4b78a951476000c00286dd0ca2009c530879d1232245c5bc800707262b4c43187b7149e00b401f8015152229c423a827319d60dc403e402d952a1e7448c8007149e29845bc87b7122e2b4c1c9896f0dba19440148a91006a09cc538847506e21ac2005c00b13062ad4016802714d617643ce8617082d00b60058a45156a260c00180050dba19440138a6b0f3a246448b839310c600b406b8a59007e00545568a7b1fde409c0328dbd003a33ac10183050286) (q (ReplayFast.packedGroup 6 0x33c2a180950ebe147429c85cd0efa1adc76380d302f103be08c800281db13fc00140eb80be2982071ca2f06f6285a012c007004a021406bc373142d031e0018aa915421b3c1b58799086e24640718e59155d020e1b98a0680d3000c26c80fb037e08ac034800301ae031c1ee808281c735f428640258006001c01280e1802635ca06dc0031e4e01ac0274025800600940038375002611f41898919123e245c580839301b603761b98a0c81b70dcc55e8b79180e28444a98a0f0a9e1e22048c51d0eb61df2021c5bd0005009674780068037000c1bf8090800f000c003801b004a29640668043145e285c729891707262ad454a8bdd15960b9c53d401b800e036c5358ab514b2009400d8525153e2a5430485d90f3a2d5c20b891916ca18fc45883391165006e5358a9f156a1e7448b801b00b1036e0038a59004a2ad46e1860315923fba06bc0030ada15a4346844f0fc903561ef87b31621034603c879b12322d7c03381950ab103361328002809b179402640c994da0184530403f8bc200fa054c0030cb202a438b81df19de2fb481880fd052a023205ec813000502ee00184e70f2a1d6432c8629139217ec2e684b70dca07e458740b7844a0592055c00309de087445740a989b2196403785cb0191029e00186511f5901ee3ce8b7b00b9001e00180250dc602a4009879d1232245c4908b7907262b4c4318b93201202ac03d80a3014e194413280b70176001c54b86c914d902ee1868a7d14e2265c53b8acb1802120c34340b78dc61d645b18e010e6a16c40fc810f1a7a11dc24d40a78f3a24640538007152e2a845368bdf1c2e4292055c00301520094371879508de10ac05586511bd209943638ed70ed21ad2055c79d12322de40128773019e376c801805d003502a600180250dc600cc009803b0f3a246448b892116f21c641c98ad310c62e4c804807b0146029c088830d000e2bcc74d8a9715420f8c60380a90ee6033c55785ed0f4e18fc160838b029a1c0438284f7044102a63ce891916f2301c48b8ad3076208dc5c58759002e17442148e25022e116c11c89a309ca1dfc0e98148814f1e7448b8ad3072624645bc8a7d14e229cc2ba89bf157a1d9c60383e51dd605345c68220814728645068bdd141101ee52d8a051d92292c3d78c611b021d1422d90b9131900ee001801300661e54489842b0a6e168c1cb807b03fe00ec31d80cf0ad6138c49784372062235c5c782050cfe1372042c013000501361e387aa8083074c266403180061cd432981df17da1e4c27782231bbd00b61388a94804b000c0128ab514b22a9c018837505a228ba013ca6b156a2a542f3874704e10096001802514b62aa4018866506ea28c40208003004a00c41ba8a31004e296c554830d005a29f429586d3130e2a5c3cd83211832245c3518f70805b000c1ba80510059009e001802514b62aa4018866506ea28c4013804194da08fc18686d3130e2a5c6ed879b208a019c676891f12420f841f183c7078a2c0446580410bea133c269863119be13f46ee40418f36247c58080a3074a02ac805402780060dd45548a31047e0c343698987152e1e6c822891707c20f8c56988630762009c53e81130992263a013caa914621b4c005402580820094013879d122e0e4c1f2836c804f010401280270f3a245c1c98ad3159601340544083800620d446785130f1e195c46a88830ada1a2c58e4027800601043cd8917072602a43cb8921172600c41ba80250dd2004c80480270ca61cd434980cd19b6088c277808280fb13a41a2856c80830104012803100fa1e72020c00309ce01043668025006219941ba8013014a1e7448c891712422d7c5bc839315a62e4c4658085201212946e481070106029c55e89d70bd21ea405b817509a607bc509812b0ab102de1e28149105a17d2041c0030ca61cd433685b119121a4c224860f0106088c078816901a10296001862711aa0802020c0410f36009403e8030810b299465c8bc680fb000c1ba89211726245c5698b8f0ae20214000807c810b245c1c980f30109008e001802304460c645f68e79018a173a050c0030e7602942298f4b0141029600184e700e218043368e050b9e11ec244904c814301bc329873b095e397a013c79b122e0e4c48e8ad312322de40538c07004d022e25b8e5e810b245c569839312320f9405b8aca809f000c7c680710456053c0014041800600943cd89211726245c569839312322de40099009009e2a3c0208c07157a18441868acb1dd608840518426809f000c0278031004a1e6c4908b93002640241ba80530dd2139c48b8ad30726247c580891d010a020c0bd808b014e009e55e854f0442202c41c80a3021a009a045c00300d61ba4273891715a6194c39a85b10d261124307822301e205a406881071b91021637484531912147c2d8863b0922116c4a6848b0d59020e00188351f1a01c4300822b0cda3eb434d878f20320e62027c79b009e000c018805112422e4c48b8ad3171e00941ba900900fb017c75a88be80bf01e4045404f801600c2013c91715a624644328b791c4a06bc18683e5117e0e8473f804e804b00c402f802700be1e6c07f8025149d017e0018a530da60dd450e402780be1e6c52489211196245c1c98a4f2006275c01389b500f2294c2a780e5192e07da02fc031149e01e43cd8b8f12be) (ReplayFast.packedGroup 6 0x9400383890eea31240e98cfd031a0552037c4d9021a042c3cb81c7039e33bc061402b805601bc04e80850f3200bc48b8a0714da29744318694813b001c05184ef0092021403780250216008408c86031ae60f7c55b8fe5122e28c45548a1914fa2b4c11f809c80df001c015808300cb1e640178b8f12c603ac536402b810a00940038d73021a2adc48b886300561e5c4dd817b177a01bc3ba872103ea023409381a907f60192037c79700de177404c417b821602bc1f984bc8133021417e8a710c2a2a5a037c007021a26ec085808509b20124051802103561752015c025010a001c6b98ab712322e2c4198b8f0712020c04c877500ce1c84049872d027205ec2d1806f00550626518805f144902662eb85a3005501be2d6806f09b6138c2ae8188805715c400386bd01fa06b46a4829f015e2ef2012c025000e012c0158d13019e001c1c48799189224645c58b790e3220cc3b985f30be20262015c007004a00ac0258799122e0e4c43180d5005f1e6448c8b790bc200bc3d240d5800e021407f810b0156012401081190c060352015c007004a012c01581eb019e00946698007009602142f480dc83d7344c067800707121e6c67689190be617c45c58b790e3220cc3d3809982aa074c1568a9915422a6c7f4902e8057001c012804b01321b2c01541d787e20a740c94099800e0094025802b005f14942f0800707121e646ac8cdf12320ae401784d3013100ae0418006804b00ac04280ff000e042c0eb810d03d6067408f81f3039207ec0fe8799122e218c6898025141e2a8434a8a7283fb344c003810d0b9612ac27a86030f32009448b8a991542142c54d41fb800e043408580ff033a07cc0e4802b0f2e26ea015c1eb010a001c08580ff033a05f40f982050392079c68981fb005631646ff402b8f3624645c58b790cf600aa0fdc00702c6043408f819d021614dc04285cb0956053c57584f5023614e417141f382c606a20f5c1eb019e001c06c81b3833a05f40d48797036507be575811a83d7079c06741e98c360fb43d941e78a6e001c06c810d021603fc0ce811f035207340e4844b095a3ffa0f1c4d9000e043403a811e828f172c2e28147020201c20e3c10d09b21e4a061c661038d000e061800280f301e40f341d7850a000a0e8c8270005073e1b48002817f02fc00141cd8536000a0e5c411000507261528002838b0d4400141c3870e000a0dfc9c9000506f64be8002836b26f400141b3867a000a0a5c14b000506960d2800283630abc001419b8336000a0d7c465000506b62878002835739cc00141a985a6000a072c07901c9068e3b58002834301e415d419f80f210d20cec7e1000506667028002832f2f6c00141958e82000a0c9c9450005064618c8002831f181c001418b80f209220c4c4e1000504f609e800283070dd4001417f85be000a0bec39f000502be057800282f319b4001416f91aa000a0b6c33f000505a63118002811b0234001416597da000a047c08f0005047e08f800282c705bc00141618bfe000a0aec3d70005056e7e0800282b3086c001415580f213320a8c9930005036606c8002829f2bd4001414da0e6000a0a3c3a700050516789800282833efc001413f9f1a000a09dc959000504e603c8432825f360c001412b8c52000a093c969000504965a0800282471f54001405b80b6000a08dcb7f000503f607e800281f703ec00140f781ee000a08ccacd0005045e03c837c822b0d2c0014113869a000a087c3470005043618b800282170f4400141078682000a080c22b000503fe1bf800281e70e0400140e98f2e03a2078c003062e194c1288fc112f903a600180a309de33a2070ca1f0da6299205bca250da62a3a059ca1f0daa298a020c3a91fc201e431f87a5031a001c1c48f3b19fa0102051c00300920a7c49286611d421cdc0f4409b9fc21b3c4cf409996be2de402b4095800e0164041c00309ce0f4418b80b2808729943678a62804b000c6248e4518b1004e50f837b140d003e00186e708de2aec2d18043069e2f6c5a8811e800f000c00380e100060094066800f000e0d9c009831301ae037403e85ab01061d6404a4083800e037406b80830bd20c4c3b9892f12522bbc1c9860506e6028a04ac00306021b943888f8d012a02642348c11085209ac40b409980060c0437287111f1a196407680cd0132349c310847f04d61df41a680f11af902660018f8d016e205a04ac00306021b943888659019a03a48478151012a11a438b84590eee125a04ac4950eee39b203ec00301da0c0406686e5011e1194067807d1f1a047c2d98cf50f1611a43df84470ee21b1c24882a704d609b42b9834c80fb000c07a851f08a21df43a28ad90b9601f2007c003000e003c07040398ebe146c3be400f8006001c07780d7004a03346ff831306ce03b42a183010dca1e54237842b0132033c04180390f1e2fb4305884b10a641443a28501001e16240de8d3716fe051c1de84451ff6219c4988499095607045868ad91521003e301800f0fad00e60018007010611bc06b80cd06ce03b42a183010dca1e54079809501fe072468e81bd007234dc59e81471eb63f14135896c812b000c180809501363cf47458fbf188209ac13c40f38a861624301842b08de1b9406780f301fe14fc35b800f01a61d143e18e3c81ff1b142e140f38856)))) (q (q (ReplayFast.packedGroup 6 0x1e94269818a8043021400d800d000e0014021809b0106149423e8919171e2d7c5bc855716de017433880928037001454f86cf154d00360028f6b0d9a0214003810d02c6067408f80210352147c046824f08fa245c1c9800d008e2ad2006c0051ed60084003810d01fe04bc0b1819d01ea021408f851f0352023423e891916f21dcc2eb80cf122e0e4c0be810b029e1f2c57581770236019c10380c6800b0214002801b01ae1e7c48b8863001a009c04280d714d62ad44c1800700fe2ab401680738c2e2a52016ca6b010a285c003810d03da29ec7f78c6e804f0214002801b01ae1e7c48f8b01154e2ad40068007024a40e4013802a803700340198005010a0034003812501c62ad400d82fb206600b200dc005010a0034003812501c62ad4014809f1fa240e2002c005001a002e0428007024a35ca002c0cb000a006c34e879b0016032200dc005001a1e6c48c801b019629b4003810d03da29f432886dd0d922a5a00dc005001a1b7405380cb000e04340f6801b0216030c042879b12422e4c804891710c60e4c48f8b7312322de45af807314e22a445068a2514c211d469581111b7a321c802857f01f2177c0a4845b10221e9c0ec89d3026e08dc06984290302064469480ae80e7003436e8651010a1e6c48b886315a60e4c03980d109da18343f98bad140e2b3c6308d811ad208dc4c640d18f4202143cd892117260034804891916f2001c1c48a5d20ce312c390872b199e10dc06840cb800a00cc00640c3801a0014003807f821a006c3288b630dba1cd43ac81f90b6201fc38a842917fa2afc25c40678b9612ac27a403789b2071c658865503090016061800d000e04943cd891f160200140998a96800b02140068007024a00143cd80c3002624845c990091196247c5808665071217a46768067057200dc5548a31155e08fc3d0900b074a04e40688749082a07542658638806f17a400389211196245c1c9891916f20e244da8e1501962a8c0ba80f90272224401b40cb8bd2245c1c98921119638544da80070712325c0fb80e481870014003800d001600ae04180e8801702143cd89211726402448c8b7916be001c1c485e10a4a25e434c8ced16de037c2698138800b003400381250f3624845c9891710c60214804802b000a004c00580290132021e48b8863171e017c1c1402989b21e5c0e381a502de051c2b6400b801a001c092802b000a0214029802900160032015c0850f3624845c9800d201200ac536808714c22e3c003805f01d1021e003879b171e03ac0414025800e0494012402b85f60032012c79701e1004e48f8b01010a286450880cb142500360128013155a2ad40428a17001a29ac4c18a950d5e2484465802b03c2182430b85d91ee500ae0128a9f001a29ac0098aad0d5e24645c58c3d1242232c48b8393152a00ac55a8085142e260c00380d700b22cec34080f9112200d4517820f029217ac01bc1d507d100d6085810d0dca03fc01a80ed0cb6016c0b981d0805700945538013155a2ad48198025153e18f455a800d14d6260c54a86af1232247c48b8b01072600dc75c8d611e0a184c1aa40138de2009455a800d14d62a7c54a86af0946025448b400d8056004c012800d212a2ab40428039145e038c0128ab5153e021450b8983152a021c74b8609080e1a0448c891712422e2c45888cb075a083c3a783ed04060d241ec820907b62422015c025010a004c006802b0072038c5178aad004a29ec55a8a9f010a285c74b8917072634ac4318ad313062a547f7868118c200741bc8d808027004c012800d156a40cc043c0251ab62a52009c025001a2ad48198aa7153e02140098a2f01c63d7a009c007021600940068ab520661364042810d01fe067408f810f0b96023425584f50c06035c67b400d810a009450b8007021a2ad400f800d0026035c53d8bd70d2900360128021145e2a9c003823f010a038c00f8ab5153e285c4c183891d2e246448f891703ba22c4580839310c6300c27c81e90d2a080c59c8a950c122d94043846107b60032010c00701b2079c0d9401f800e027c0f184d9003e042c03780210b8a170408240b9a0de00440d480fd1af9027608584ef053e2494341854510ea0b8a032c007010a075c03f87210f4a175c2f482f708ea180c5838996808333bc0c9402f89b2043408580ff033a047c0f981c909560c6a015c4d9000e02143ca81cb038e2c2405c865b1efe000a012c02b004a033c624879912322de43b98b8b0081009604e8085005e014c012802b000e01942d58049017f046435382e2813b10ac012402f80561e6448b88630726001c025802f00db020c06a402b804a00ac01c80cf000e0e243cc8c4912322e3c5c58b7910b21dcc0c6806d004a00e40428053000e042c086809d05c60fc4051c6e31e7a1a9c28e846d04f612442b08114813b001c01280390232064c67781f9011f05c43718f3d1a420934234817280db357c2f1818901262a4410781548073001c0858085021a1b9408f8301011e00e417181ef076900ae003810b004a021408686590eb2075c83781af1ae600443908d7d19da03f42eb81150352007c13d8f3d00d9004683780bf03ea0b8c0d480fd0021004e32c87950a6e06540de4005810a004c536800514c900960158025010a35cc3cf891f160219d43cf8919171620cc5bc8d13019e) (q (ReplayFast.packedGroup 6 0xe242eb85ef0bda004449d8b790e321e9c38082ad02a900460868d610686180c0b58037106a1e1c66d400d8002002c0c18a2d06de2a9411f8ab314ae01dc1f28c8f05f639a2005c005000e00040058a9d15662a9454985dd0c12004c0068389021a042c0088a690c3e227c4948c4b0ece1cbc02b4011800200140038a930c122a7431e814d142a006c51686d1003e1d140088a790033332c577805e802300642d18010803f24043d74019800a18243908d7d0e723e5407e893b1f0606a2008c5370036042c0eb80110f0e197c0e6816d02f633bc00c81b10e35006e08580ff033a073405c8bbd07e604640dd811a801b00040058a93156618240068a690a4a00f200bc8a300bd00360008a571566002c5498609154a005c5168077007a00342958a1514f204ec0e280bd09c616b200bc005000e000452b8a9d00162a4c2ee8ab30c122a9412b8077007a0f945ff85330a6224f449d885716f23e543b38c07137e02040a4885f047a09046c88365022e04c42bc4013800200145598aab1cd232a2005c0070002001454e8ab3154a2a4c005801314d217a400b893b08722de453c80830ee5005e000810b002e0124041811903ca29e200bc001000a04345528aab001239a43b98f0512620f7c0e083b304fe40ba009c00100162a4c54e8ab3154a004c51686d100362aac63d88e3127a005a00dc09f00dd005e0008007000a2a74497876711e62a9431e8aab001239a43b987430bde01e2009c001001613642a4810b021a2a9454e863d156603fc0ce817d023e043c10285cb00ea066c0e48aab001239a43e5814b00ce046c30183df05c61ecc81484eb127a235c164400b800200140038a93154a2a7431e8ab314ae01dc0058a69003628b4368823f002e24f449d843911c6225c5bc8ac10d5a149c00987512145006e0008005000e2a4c53485e9153a18f40778a150036007c49e893b1282228c42b889716f2232c2528c4b0ece26fc00980630ce20d4c44a8559048204d41f4401f800200142f483e5153a2af42a787b10ea61a840f881f7112a004c49789331146215c46588bf19ca04b40988559087e0fa2009c001000a2a743b380128037000400280070bd22a7431e81dd0cee005c49e893b1282238c44b8b791196004c33183531cfa07da00bc0050002001c54e863d0cee07741f28abd0a9e1ecc0fb81f1110e004c49788e3112e106c78a8bae802700040028007153a12944df81488017000403b8a5715262a745598aa5001628b4368823f001a28540ac8a791fce2f7401e893d10ae238c6728577175d00360008005000e2a7436881dd047e0f941b78939191e215442b875117162de449e87bb0ece301c55e836280170014003800100ee295c5498a9d15662a9412b80c114f23f9c5ee8c7d007a24f449d852f10ae2de43b389bf180e05240ab823d10c2090445f8ce50222045a003c00112fd00165588001800a00040068007024a021400989830066038c5358ab500fe01cc55640058026003455a8085142e260c002858700160dcc5358a95138a185c2514013800200340428013006600b444d89211389004e0038001001a00140428587153e002c53589c5122e016404a8034801b006c04280131ae6005c000800d0d3a01ec01f879d0e4224640648ccf16be2e5200dc0050d9a003400080a70ca232240388017010a004c0298007021a07b40b585ab017d005e0068033000100360098005002e02cc042800d019e35cc4eb8005151a1b545124017801a004c0028563010a014c0008007021a042c6b9803b0f8e006c2eb8017003e05c4010809701450086000800705c60104126401f800e042c000808500a6043408c82e501460b8a00bc4d9000e06b400b81a90ada05742238172802f13640038001000a1b340cb80fd0ac2023443384691f8a12c403882e30232064c0b8828f003100360098005002e02cc04280010856001c2b18d730f3a006c04e800c802f004c00280010856158c042801f1ae6006a009c007024a001c005804b0216021408680130bc2005c3b987c712520c4c30f80dc802f17842928001010a001c0868389002e10ac00d80dd0c3e182444f8929118a06dc4ae89790b421e9200dc0010d3a1e74030891710c60262009c007000203fc00580b100261e94497892915de0e4c00d800702160214086805b021e03140e8401b80da001a009c08501fe02ac00080070162012c34e83890bd217c42f98fe1141a03744b7879d0206246448b81550e32218c156800d006a2b7c53884750c7e1c1408881430afe26044e5400d922e218c48c8b790002001c0418064801700e4000c00d000a001c0008aa70da604945174001801a006c0108005000e0494070800b071202dc3ce85e9123224840098b5f16f22e4c00087a90f4a0ae43908027004a2dbc2698056804b001c085810d004a064408a81730202053a012c0070216021408680c5004a074402d40278caa34ea012c0050d9a001c08680d3020e156421b82a2804300140068007024a042c366865303ae05e412887351912056c69d8071027a05ec0b3801902320fe4048401b801a00143668085000e049405280b7005200946b9879d1242004c5c98001010d0036010800500360034021808501361dcc5bd847c8043001400d800d008602140038389013600842c1847d12322d7c5bc8c6b0f52) (ReplayFast.packedGroup 5 0x64a007c00f0015000e3ca8537036a071c0e58b090cb6000a008c001002228b45498a571566003450a8a9d00ee0dbc00d80171e8a29e200dc005000e0dbc1f2860917fe24f449d885716f20d7461b8767137e301c11c81090292054c1ed84851b51005e000800d142a28b41b78a5707ca01dc00580bb000a14dc3ca85a3024206b471585d708e10046000800500162a4c55980ff00f900360008005029a295c54980f301f6002c559800d02c200442ee860917fe24ec5bc8f950f521dcc39083bd0eb218740c7401180020014006814d14ae2acc1f28011002e3f9c81683bd02fd005e07d800b01e6058448940118002002c39080090eb202a2006c001000a002c559814d152603cc03e400b801600440068001000a001c0858a690bc21494086838915662a4c304861f113e24a446281b7189625e431981870271002e0008005000e00340088a690a4a295c5598aa500162aac0048e690c8a01dc347832d112e24a430d88f3009a0f32005c0011566002c0068011000200140038a9314d2178437485b1086e005c5b74011800a000400d800d156600440048ad91525006e0008ab31cd2004617d800a801b0004006801115662a9400f80211556002400086450216006a010c0110056002a00fc0010022002c559802b1cd100360058011001a00a2008c001001a29e400f8a690a462a940088aab1566295c03b83e51c59007e0008ab3002239a40058183145a295c552807707ca08fc647800106ce0dbc0348a148023000400f87450022002c329800d156600140008a7914d2148c54985e918721ba435c401f801600343cb80308023002c39a8653001a13643cb812b037e113c25b81991cbd0036000800d15662a94008810b01062aac0048e690c8a006e5498013800200140868a690bd2312c5e8893107be070400983b2802300040068ab3154a295c0088aab001239a45498001000e00143228a690bd2312c5e88931125207041c987010a9e0a1c1ca82f306b63192008c001000a001c52b800d14d2002c0c18a2d0cca2acc55286f10ca61cd403b823f07ca006c5658c8f12760d9c1b78b7910ca28542528e7f1526312c2fa84c1009e004403580f702ca0514045401b8002002c39a8653001a060c5168ab3154a1d143a8875300621c5c38a81df0f1609fc2578001000e001409f8a5707ca01dc53484e7154a2a4c2f48011142a24e442a885b10ae2de443288cb0342301c1d086630c06076c050880f004602b40af401181e6036a006c001001601445498a15000200140058ab3154a00340158aab001239a4322801117a21e941ef893103260704009c27f0e01004600280070c8a))) (q (q (ReplayFast.packedGroup 4 0xc5348a930bd22acc273846f08562aac004881d0ee624bc494885707260044516892d06de005c52b810b002a004c32e874502e60b74214401780162ffc0228dc8802300140008ab3000629a454985e9001610ac3b9892907262cec55589331196385407c88e908de139c3ca86e30d3a095c07f80350db2295c1638bff1596081430187450b121b0470e8140801b0004003800500161b8c0018a69152617a4559812901e603bc0e1800d14f23f9c29181a10b322bbc62e857b01a6116c007810b02a22c54089400f8002001429185e914ae01dc5ee8ee5127500362d384e708de0baa001c00b00660004002800715262acc0068a15000629e400c8001001a28540058011000600bc516836f14f204447f38a9315661b8c007892f125234245778393046e160431b8c38801f0004002800700160044001802f0d3a29e47f38a93156602c405a8aab09b20e2454e87670f4a1d0c2eb85ef02aa0aa4007801700e203f4044856c802f002c371800d00a6042c08684510a3e146424882e30d7e048c1d98cef011d003e26c81c7032a065c0d44003800e0014000801102162a4c559800d153a002c3ca8537036a2aac004881d000618246af8ad91f2a24bc49489350e9a1d3c49d887716761ecc10183df07b2225c1ed800f145a082411c87ef04fe) (ReplayFast.packedGroup 3 0x340078c4b125e228c5b7843703462e22007c00101ce002a006c00b0012033436e816903d900260008005001e000c7f38a9314f20024534800d0bc2149454e8ab3135a10f47ca81b907d631bc463893b0bf1003e0028001152600240018a69001a17842928a9d001610ac555881d15663a7408e860915b224a4188830f16fa1d3c3a68393093e2cec02a400980020014003800915662a74396872f0e46000c534800d0bc21494005869d152618240cf88a3085629e400781a7071224a402b400d80020014003800314d22a4c2f48ab3153a003450a801114f23f9c6378aef034100460028001153a003450a800b0dc6)) (q (ReplayFast.packedGroup 1 0x2c00486dd0ca22acc0068a791fce148c36481a10d7222b446388a3003a33ac78f81b7110900360008005000629a454985e90016002406686dd02d2) (ReplayFast.packedGroup 0 0x8007000a000c5348a930bd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457789 : (runProg 6 (evenMask 217) (s2457789,get4 s2457789 0) p2457789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h58 h59 h61 h91 h96 h100 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457789 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z837 65),Z4015,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1624 96),(R (R Z2381 u112 112) u126 126)⟩,⟨⟨(R u7 Z296 7),Z3642,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z4133,Z1013,Z1013⟩,(R u100 Z1833 100),(R Z2567 u58 58)⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,(R u120 (R u96 Z1207 96) 120),(R u71 Z1991 71),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z641 6),(R Z3934 u124 124),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1413 96),(R (R Z2195 u44 44) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z4038,Z876,Z876⟩,(R u1 Z1656 1),Z2404⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3708,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4152 u127 127),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1874 u5 5),Z2601⟩,⟨⟨(R Z521 u91 91),Z3863,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1263 u91 91),Z2064,Z2753⟩,⟨⟨(R u70 Z679 70),Z3957,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),Z2222,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z913 27),Z4058,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1715 u36 36),(R u57 Z2496 57)⟩,⟨⟨Z391,Z3756,Z391,Z391⟩,(R u70 Z1095 70),Z1905,Z2641⟩,⟨⟨Z555,Z3885,Z555,Z555⟩,Z1309,(R u121 Z2104 121),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z721 71),(R Z3975 u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2304,Z3322⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3586,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z975,(R Z4115 u112 112),Z975,Z975⟩,(R Z1768 u36 36),(R u121 Z2532 121)⟩,⟨⟨Z437,Z3786,Z437,Z437⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2677⟩,⟨⟨Z607,Z3912,Z607,Z607⟩,(R (R u27 Z1346 27) u59 59),Z2158,(R u120 Z2839 120)⟩,⟨⟨(R Z787 u112 112),Z3997,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u27 Z1545 27),Z2335,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z849,Z4022,Z849,Z849⟩,(R u128 (R u96 Z1629 96) 128),Z2385⟩,⟨⟨(R u71 Z302 71),Z3661,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),(R Z4138 u126 126),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1839 100),Z2574⟩,⟨⟨(R u27 Z477 27),Z3833,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1225 57),(R u71 Z1999 71),Z2732⟩,⟨⟨(R u6 Z650 6),(R Z3938 u127 127),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,Z2204,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3500,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z4042,Z886,Z886⟩,(R u65 Z1675 65),(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3715,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,(R Z4157 u127 127),Z1057,Z1057⟩,Z1881,(R Z2615 u59 59)⟩,⟨⟨Z527,Z3873,Z527,Z527⟩,Z1275,(R u57 Z2074 57),Z2761⟩,⟨⟨(R u7 Z691 7),Z3961,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1459,(R u100 Z2264 100),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z4079,Z928,Z928⟩,(R u100 Z1722 100),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z403 65),Z3760,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1105,(R u6 Z1915 6),Z2645⟩,⟨⟨Z564,Z3897,Z564,Z564⟩,(R Z1319 u122 122),Z2117,Z2818⟩,⟨⟨(R u71 Z729 71),Z3979,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,Z2317,Z3328⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3596,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,(R Z4120 u124 124),Z979,Z979⟩,(R u100 Z1775 100),Z2545⟩,⟨⟨Z446,Z3793,Z446,Z446⟩,(R u71 Z1153 71),Z1952,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z613,Z3920,Z613,Z613⟩,(R u27 Z1377 27),(R Z2166 u122 122),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u1 Z802 1),Z4001,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2341,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3469,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z4026,Z860,Z860⟩,(R u96 Z1634 96),Z2390⟩,⟨⟨(R u71 Z310 71),Z3689,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,(R Z4142 u112 112),Z1034,Z1034⟩,(R u100 Z1848 100),(R Z2588 u122 122)⟩,⟨⟨(R u27 Z484 27),Z3840,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2004 71),Z2742⟩,⟨⟨(R u70 Z664 70),Z3943,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,Z2214,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3510,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,(R Z4047 u127 127),Z895,Z895⟩,(R u65 Z1682 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3722,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),(R (R Z4165 u124 124) u126 126),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1889,(R Z2620 u59 59)⟩,⟨⟨Z533,Z3877,Z533,Z533⟩,Z1290,(R u57 Z2081 57),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z700 7),Z3965,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,Z2280,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3570,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z948 u91 91),Z4083,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u100 Z1730 100),(R u121 Z2516 121)⟩,⟨⟨Z417,Z3773,Z417,Z417⟩,(R u7 Z1120 7),(R u6 Z1923 6),Z2651⟩,⟨⟨Z575,Z3902,Z575,Z575⟩,(R u27 Z1327 27),(R (R Z2138 u44 44) u58 58),Z2823⟩,⟨⟨Z739,Z3983,Z739,Z739⟩,(R u96 Z1508 96),(R Z2326 u125 125),Z3337⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3606,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,(R Z4124 u112 112),Z989,Z989⟩,Z1786,Z2553⟩,⟨⟨Z453,Z3803,Z453,Z453⟩,(R (R Z1187 u32 32) u56 56),(R u7 Z1968 7),Z2700⟩,⟨⟨Z622,(R Z3924 u112 112),Z622,Z622⟩,(R u27 Z1384 27),Z2170,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u65 Z821 65),Z4005,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1562 96),Z2346,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3479,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,(R Z4031 u127 127),Z871,Z871⟩,(R u1 Z1649 1),Z2396⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3701,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4147,Z1041,Z1041⟩,Z1852,(R Z2592 u122 122)⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,(R u121 Z1251 121),(R u100 Z2038 100),Z2749⟩,⟨⟨(R u70 Z673 70),Z3947,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2218,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨(R u27 Z900 27),Z4054,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1698,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3739,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2633⟩,⟨⟨(R Z551 u44 44),Z3881,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1294 u58 58),(R u121 Z2096 121),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z706 7),Z3969,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R Z2300 u61 61),Z3318⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3577,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,(R Z4088 u126 126),Z954,Z954⟩,Z1744,(R u121 Z2525 121)⟩,⟨⟨Z428,Z3780,Z428,Z428⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨Z579,Z3906,Z579,Z579⟩,(R u27 Z1336 27),(R (R Z2143 u44 44) u58 58),(R u120 Z2833 120)⟩,⟨⟨(R Z763 u32 32),Z3993,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1513,Z2330,Z3352⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3632,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,(R Z4129 u124 124),Z1001,Z1001⟩,(R u100 Z1827 100),(R Z2562 u58 58)⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,(R u120 (R u96 Z1198 96) 120),(R u7 Z1976 7),Z2707⟩,⟨⟨(R Z630 u69 69),Z3928,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1391,Z2188,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u65 Z830 65),(R Z4011 u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1618 96),Z2362,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z4016,Z840,Z840⟩,(R u128 (R u96 Z1626 96) 128),Z2382⟩,⟨⟨(R u7 Z297 7),Z3644,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1017,Z4134,Z1017,Z1017⟩,(R u100 Z1835 100),Z2570⟩,⟨⟨Z471,Z3824,Z471,Z471⟩,Z1216,(R u71 Z1993 71),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z642 6),(R Z3935 u126 126),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1415,Z2198,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z4039,Z880,Z880⟩,(R u1 Z1658 1),Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3710,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4153,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1875 u5 5),Z2606⟩,⟨⟨(R Z524 u91 91),Z3864,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1269,(R u57 Z2067 57),Z2758⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,Z1455,(R u100 Z2251 100),Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z916 27),(R Z4060 u124 124),(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1716 u36 36),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3757,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1100 70),(R u6 Z1909 6),Z2642⟩,⟨⟨Z557,Z3886,Z557,Z557⟩,Z1312,(R u121 Z2106 121),(R Z2804 u126 126)⟩,⟨⟨(R u71 Z723 71),(R Z3976 u126 126),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2306,Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3589,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z976,Z4116,Z976,Z976⟩,(R Z1769 u36 36),Z2537⟩,⟨⟨Z440,Z3787,Z440,Z440⟩,(R u71 Z1148 71),(R u70 Z1949 70),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z609,Z3917,Z609,Z609⟩,(R (R u27 Z1347 27) u59 59),Z2161,Z2844⟩,⟨⟨Z792,Z3998,Z792,Z792⟩,(R u27 Z1546 27),Z2337,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z4023,Z854,Z854⟩,(R u128 (R u96 Z1631 96) 128),Z2387⟩,⟨⟨(R u71 Z303 71),Z3663,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),(R Z4139 u127 127),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1841 100),Z2577⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,(R u57 Z1226 57),(R u71 Z2000 71),Z2736⟩,⟨⟨(R u6 Z651 6),Z3940,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1430,Z2206,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3501,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z4043,Z889,Z889⟩,(R u65 Z1676 65),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3716,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4159 u124 124),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1883,(R Z2616 u59 59)⟩,⟨⟨Z528,Z3874,Z528,Z528⟩,Z1277,(R u57 Z2076 57),Z2762⟩,⟨⟨(R u7 Z694 7),Z3962,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R (R Z2272 u112 112) u124 124),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨Z931,Z4080,Z931,Z931⟩,Z1724,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z405 65),Z3762,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R u6 Z1918 6),Z2646⟩,⟨⟨Z566,Z3899,Z566,Z566⟩,(R Z1320 u122 122),Z2122,Z2819⟩,⟨⟨(R u71 Z730 71),Z3980,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,Z2320,Z3331⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3598,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,(R Z4121 u126 126),Z980,Z980⟩,(R u100 Z1777 100),Z2547⟩,⟨⟨Z448,Z3794,Z448,Z448⟩,(R u71 Z1155 71),Z1958,(R u120 Z2686 120)⟩,⟨⟨Z616,Z3921,Z616,Z616⟩,(R u27 Z1378 27),(R Z2167 u122 122),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z804 1),Z4002,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1552 27),Z2342,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z4027,Z863,Z863⟩,Z1640,Z2392⟩,⟨⟨(R u71 Z311 71),Z3690,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,(R (R Z4144 u112 112) u124 124),Z1035,Z1035⟩,(R u100 Z1849 100),(R Z2589 u122 122)⟩,⟨⟨(R u27 Z490 27),Z3841,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1234 57),Z2005,Z2745⟩,⟨⟨(R u70 Z667 70),Z3944,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,Z2215,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3512,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z4049,Z896,Z896⟩,(R u65 Z1685 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3733,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),(R (R Z4166 u124 124) u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1890,Z2623⟩,⟨⟨Z538,Z3878,Z538,Z538⟩,(R Z1291 u58 58),(R u57 Z2083 57),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z701 7),Z3966,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),Z2283,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3572,Z188,Z188⟩,⟨(R Z949 u91 91),Z4084,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u100 Z1731 100),(R u121 Z2519 121)⟩,⟨⟨Z421,Z3775,Z421,Z421⟩,(R u7 Z1122 7),(R u6 Z1924 6),Z2656⟩,⟨⟨Z576,Z3903,Z576,Z576⟩,(R u27 Z1328 27),(R (R Z2140 u44 44) u58 58),Z2824⟩,⟨⟨Z746,Z3984,Z746,Z746⟩,(R u96 Z1509 96),(R Z2327 u125 125),Z3339⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3611,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4125,Z998,Z998⟩,Z1789,Z2554⟩,⟨⟨Z454,Z3805,Z454,Z454⟩,(R u96 Z1191 96),(R u7 Z1971 7),Z2701⟩,⟨⟨Z625,Z3925,Z625,Z625⟩,(R u27 Z1385 27),Z2181,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u65 Z824 65),Z4006,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1563 96),Z2348,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3481,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z4032,Z872,Z872⟩,(R u1 Z1650 1),Z2398⟩,⟨⟨Z315,Z3703,Z315,Z315⟩,⟨Z1043,Z4148,Z1043,Z1043⟩,Z1860,(R Z2593 u122 122)⟩,⟨⟨Z504,Z3860,Z504,Z504⟩,(R u121 Z1252 121),(R u120 Z2040 120),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3948,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2219,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3521,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,(R Z4055 u112 112),Z902,Z902⟩,Z1699,Z2488⟩,⟨⟨(R u1 Z383 1),Z3742,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1089 70),(R Z1901 u69 69),Z2638⟩,⟨⟨(R Z552 u44 44),Z3882,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1295 u58 58),(R u121 Z2098 121),Z2785⟩,⟨⟨(R u71 Z714 71),Z3970,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),(R Z2301 u61 61),Z3319⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3578,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z966,(R Z4089 u127 127),Z966,Z966⟩,Z1746,(R u121 Z2528 121)⟩,⟨⟨Z431,Z3782,Z431,Z431⟩,(R u7 Z1129 7),(R u70 Z1940 70),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z580,Z3907,Z580,Z580⟩,(R u27 Z1339 27),Z2147,(R u120 Z2835 120)⟩,⟨⟨(R u96 Z768 96),Z3994,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1518 96),Z2331,Z3353⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3633,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,(R Z4130 u126 126),Z1002,Z1002⟩,(R u100 Z1828 100),(R Z2563 u58 58)⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,(R u96 Z1200 96),(R u7 Z1977 7),Z2712⟩,⟨⟨Z633,Z3929,Z633,Z633⟩,Z1395,(R (R Z2191 u44 44) u59 59),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u65 Z832 65),(R Z4012 u126 126),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u128 (R u96 Z1620 96) 128),(R (R Z2376 u112 112) u126 126),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z4018,Z845,Z845⟩,(R u96 Z1627 96),Z2383⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3645,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4135,Z1019,Z1019⟩,(R u100 Z1836 100),Z2571⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1994 71),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z644 6),(R Z3936 u126 126),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1418 96),Z2201,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3491,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,(R Z4040 u112 112),Z882,Z882⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3712,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),(R Z4155 u124 124),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1879,Z2607⟩,⟨⟨(R Z525 u91 91),Z3866,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1272,(R u57 Z2070 57),Z2759⟩,⟨⟨Z686,Z3959,Z686,Z686⟩,Z1456,Z2253,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,(R Z4061 u126 126),Z921,Z921⟩,(R u100 Z1720 100),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z399 65),Z3758,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1102 70),(R u6 Z1912 6),Z2643⟩,⟨⟨Z558,Z3895,Z558,Z558⟩,(R Z1317 u122 122),(R u121 Z2107 121),Z2806⟩,⟨⟨(R u71 Z726 71),(R Z3977 u127 127),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2311,Z3324⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3591,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z977,Z4117,Z977,Z977⟩,(R u100 Z1773 100),Z2541⟩,⟨⟨Z442,Z3789,Z442,Z442⟩,(R u71 Z1150 71),(R u70 Z1950 70),(R u120 Z2680 120)⟩,⟨⟨Z610,Z3918,Z610,Z610⟩,(R (R u27 Z1348 27) u59 59),(R Z2164 u122 122),Z2845⟩,⟨⟨(R u1 Z795 1),(R Z3999 u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1547 27),Z2339,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,(R Z4024 u112 112),Z856,Z856⟩,(R u128 (R u96 Z1632 96) 128),Z2388⟩,⟨⟨(R u71 Z308 71),Z3668,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),(R Z4140 u112 112),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1846 100),Z2583⟩,⟨⟨(R u27 Z480 27),Z3837,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2002 71),Z2738⟩,⟨⟨(R u6 Z653 6),Z3941,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1431,Z2211,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3508,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,(R Z4045 u124 124),Z892,Z892⟩,(R u65 Z1679 65),(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z368,Z3718,Z368,Z368⟩,⟨(R u6 Z1065 6),(R Z4160 u126 126),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1884,(R Z2618 u59 59)⟩,⟨⟨Z530,Z3875,Z530,Z530⟩,Z1281,(R u57 Z2078 57),Z2770⟩,⟨⟨(R u7 Z695 7),(R Z3963 u112 112),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1465,Z2276,Z3231⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3568,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z937,Z4081,Z937,Z937⟩,Z1725,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z408 65),Z3763,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1116 7),(R u6 Z1920 6),Z2647⟩,⟨⟨Z568,Z3900,Z568,Z568⟩,(R Z1321 u122 122),Z2124,Z2820⟩,⟨⟨(R u71 Z732 71),Z3981,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1502 u32 32),(R Z2323 u125 125),Z3333⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,(R Z4122 u127 127),Z984,Z984⟩,(R u100 Z1778 100),Z2548⟩,⟨⟨Z450,Z3795,Z450,Z450⟩,(R u71 Z1156 71),(R u7 Z1965 7),(R u100 Z2689 100)⟩,⟨⟨Z618,Z3922,Z618,Z618⟩,(R u27 Z1379 27),(R Z2168 u122 122),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u1 Z811 1),Z4003,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1553 27),Z2343,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,(R Z4029 u124 124),Z866,Z866⟩,(R u1 Z1644 1),Z2394⟩,⟨⟨(R u71 Z312 71),Z3696,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,(R (R Z4145 u112 112) u126 126),Z1037,Z1037⟩,(R u100 Z1850 100),Z2590⟩,⟨⟨(R u27 Z493 27),Z3854,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1235 57),Z2011,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3945,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1439,Z2216,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3515,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z4052,Z897,Z897⟩,Z1687,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z377 1),Z3735,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),(R (R Z4167 u126 126) u127 127),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1892,Z2627⟩,⟨⟨Z539,Z3879,Z539,Z539⟩,(R Z1292 u58 58),Z2086,(R u120 Z2780 120)⟩,⟨⟨(R u7 Z703 7),Z3967,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),(R Z2297 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3574,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u91 91),Z4085,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u100 Z1733 100),(R u121 Z2522 121)⟩,⟨⟨Z424,Z3776,Z424,Z424⟩,(R u7 Z1124 7),(R u6 Z1925 6),Z2662⟩,⟨⟨Z577,Z3904,Z577,Z577⟩,(R u27 Z1333 27),(R (R Z2141 u44 44) u58 58),(R Z2829 u56 56)⟩,⟨⟨Z752,Z3987,Z752,Z752⟩,(R u96 Z1510 96),(R Z2328 u125 125),Z3341⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3613,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4126,Z999,Z999⟩,Z1798,Z2557⟩,⟨⟨Z457,Z3806,Z457,Z457⟩,(R u96 Z1194 96),(R u7 Z1973 7),Z2704⟩,⟨⟨(R Z627 u69 69),Z3926,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,Z2183,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u65 Z826 65),(R Z4009 u124 124),(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1586 u91 91) u127 127),Z2351,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3483,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z4034,Z873,Z873⟩,(R u1 Z1653 1),Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3706,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,(R Z4150 u124 124),Z1045,Z1045⟩,Z1866,Z2594⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,(R u121 Z1260 121),(R u120 (R u100 Z2043 100) 120),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3951,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),Z2220,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3522,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z4056,Z905,Z905⟩,Z1701,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z385 1),Z3746,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1091 70),(R Z1902 u69 69),Z2639⟩,⟨⟨(R Z553 u44 44),Z3883,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1303,(R u121 Z2100 121),Z2786⟩,⟨⟨(R u71 Z717 71),(R Z3973 u124 124),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R Z2302 u61 61),Z3320⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3579,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z972,Z4113,Z972,Z972⟩,Z1760,(R u121 Z2529 121)⟩,⟨⟨Z433,Z3783,Z433,Z433⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R u120 Z2674 120)⟩,⟨⟨(R Z601 u5 5),Z3908,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u27 Z1344 27) u59 59),Z2152,(R u120 Z2836 120)⟩,⟨⟨(R u96 Z771 96),Z3995,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1519 96),Z2332,Z3372⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3635,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,(R Z4131 u127 127),Z1003,Z1003⟩,(R u100 Z1830 100),(R Z2565 u58 58)⟩,⟨⟨Z466,Z3818,Z466,Z466⟩,(R u120 Z1202 120),(R u7 Z1978 7),Z2713⟩,⟨⟨(R u6 Z635 6),Z3930,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1401 u32 32),(R (R Z2193 u44 44) u59 59),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z834 65),(R Z4013 u127 127),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u128 (R u96 Z1622 96) 128),(R (R Z2378 u112 112) u126 126),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4021,Z847,Z847⟩,(R u128 (R u96 Z1628 96) 128),Z2384⟩,⟨⟨(R u71 Z301 71),Z3651,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,(R Z4137 u124 124),Z1022,Z1022⟩,(R u100 Z1838 100),Z2573⟩,⟨⟨Z474,Z3830,Z474,Z474⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z647 6),(R Z3937 u127 127),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1425 u91 91) u124 124),Z2202,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z884,Z4041,Z884,Z884⟩,(R u65 Z1673 65),(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3713,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),(R Z4156 u126 126),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1880,Z2613⟩,⟨⟨(R Z526 u91 91),Z3868,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1274,(R u57 Z2072 57),Z2760⟩,⟨⟨(R u7 Z688 7),Z3960,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,(R u100 Z2258 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,(R Z4062 u127 127),Z925,Z925⟩,(R u100 Z1721 100),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z402 65),Z3759,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1103 70),(R u6 Z1914 6),Z2644⟩,⟨⟨Z560,Z3896,Z560,Z560⟩,(R Z1318 u122 122),(R u121 Z2109 121),Z2817⟩,⟨⟨(R u71 Z727 71),(R Z3978 u127 127),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2315,Z3327⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3593,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z4118,Z978,Z978⟩,(R u100 Z1774 100),Z2542⟩,⟨⟨Z443,Z3792,Z443,Z443⟩,(R u71 Z1152 71),(R u70 Z1951 70),(R u100 Z2683 100)⟩,⟨⟨Z612,Z3919,Z612,Z612⟩,Z1375,Z2165,(R Z2858 u127 127)⟩,⟨⟨(R u1 Z798 1),(R Z4000 u112 112),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,Z2340,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z4025,Z858,Z858⟩,(R u128 (R u96 Z1633 96) 128),Z2389⟩,⟨⟨(R u71 Z309 71),Z3670,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,(R Z4141 u112 112),Z1032,Z1032⟩,(R u100 Z1847 100),Z2586⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2003 71),Z2739⟩,⟨⟨(R u70 Z661 70),Z3942,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1433,Z2213,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3509,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,(R Z4046 u126 126),Z894,Z894⟩,(R u65 Z1681 65),Z2439⟩,⟨⟨(R u1 Z370 1),Z3719,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),(R Z4161 u127 127),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1886,(R Z2619 u59 59)⟩,⟨⟨Z532,Z3876,Z532,Z532⟩,Z1286,(R u57 Z2080 57),Z2771⟩,⟨⟨(R u7 Z697 7),(R Z3964 u112 112),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2278,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3569,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z945 u91 91),(R Z4082 u112 112),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1727,Z2511⟩,⟨⟨(R u65 Z409 65),Z3771,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1118 7),(R u6 Z1921 6),Z2649⟩,⟨⟨Z574,Z3901,Z574,Z574⟩,(R u27 Z1323 27),Z2126,Z2821⟩,⟨⟨Z735,Z3982,Z735,Z735⟩,(R Z1505 u32 32),(R Z2325 u125 125),Z3335⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3603,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4123,Z986,Z986⟩,(R u100 Z1780 100),Z2551⟩,⟨⟨Z451,Z3801,Z451,Z451⟩,Z1158,(R u7 Z1967 7),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z619,(R Z3923 u112 112),Z619,Z619⟩,(R u27 Z1383 27),(R Z2169 u122 122),(R u120 Z2892 120)⟩,⟨⟨Z814,Z4004,Z814,Z814⟩,(R Z1558 u32 32),Z2345,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3477,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,(R Z4030 u126 126),Z868,Z868⟩,(R u1 Z1647 1),Z2395⟩,⟨⟨(R u71 Z313 71),Z3697,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R (R Z4146 u112 112) u127 127),Z1039,Z1039⟩,(R u100 Z1851 100),(R Z2591 u122 122)⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,(R u121 Z1249 121),(R (R Z2034 u36 36) u56 56),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3946,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1440,Z2217,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3517,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4053,Z898,Z898⟩,Z1693,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3737,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1076 6),Z1895,Z2632⟩,⟨⟨(R Z550 u44 44),Z3880,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1293 u58 58),(R u121 Z2093 121),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z704 7),Z3968,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R Z2299 u61 61),Z3317⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3575,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,(R Z4087 u124 124),Z951,Z951⟩,Z1736,(R u121 Z2523 121)⟩,⟨⟨Z425,Z3778,Z425,Z425⟩,(R u7 Z1126 7),(R u70 Z1935 70),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z578,Z3905,Z578,Z578⟩,(R u27 Z1334 27),(R Z2142 u58 58),(R Z2830 u56 56)⟩,⟨⟨(R Z760 u32 32),Z3988,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1512,Z2329,Z3351⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3620,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z4127,Z1000,Z1000⟩,(R u100 Z1826 100),Z2560⟩,⟨⟨Z459,Z3810,Z459,Z459⟩,(R u120 Z1196 120),(R u7 Z1974 7),Z2706⟩,⟨⟨(R Z628 u69 69),Z3927,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,Z2185,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u65 Z828 65),(R Z4010 u124 124),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u128 (R u96 Z1617 96) 128),Z2360,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z4037,Z875,Z875⟩,(R u1 Z1655 1),Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3707,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,(R Z4151 u126 126),Z1048,Z1048⟩,Z1869,Z2598⟩,⟨⟨Z513,Z3862,Z513,Z513⟩,(R u121 Z1261 121),(R u120 (R u100 Z2049 100) 120),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3952,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),Z2221,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z907 27),Z4057,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1710,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z386 1),Z3749,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1093 70),(R Z1904 u69 69),Z2640⟩,⟨⟨Z554,Z3884,Z554,Z554⟩,Z1307,(R u121 Z2102 121),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z720 71),(R Z3974 u124 124),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2303,Z3321⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3582,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z973,Z4114,Z973,Z973⟩,Z1763,(R u121 Z2531 121)⟩,⟨⟨Z434,Z3784,Z434,Z434⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R u100 Z2676 100)⟩,⟨⟨(R Z602 u5 5),Z3911,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1345 27) u59 59),Z2156,(R u120 Z2838 120)⟩,⟨⟨(R u96 Z777 96),Z3996,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1534,Z2333,Z3373⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3641,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,(R Z4132 u112 112),Z1004,Z1004⟩,(R u100 Z1832 100),(R Z2566 u58 58)⟩,⟨⟨Z468,Z3820,Z468,Z468⟩,(R u120 (R u96 Z1204 96) 120),(R u71 Z1988 71),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z638 6),(R Z3933 u124 124),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1412 96),(R (R Z2194 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z835 65),(R Z4014 u127 127),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u128 (R u96 Z1623 96) 128),(R (R Z2379 u112 112) u126 126),Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457789 ok2457789)
