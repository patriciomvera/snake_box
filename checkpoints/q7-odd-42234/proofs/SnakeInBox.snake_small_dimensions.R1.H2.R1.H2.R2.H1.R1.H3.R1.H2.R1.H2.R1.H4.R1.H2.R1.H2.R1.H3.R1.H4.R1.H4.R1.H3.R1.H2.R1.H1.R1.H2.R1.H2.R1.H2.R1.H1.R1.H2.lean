import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2477647 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162371) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 1126021967331803290)) (node (node (lf 1433735) (lf 3408169) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 131953610063926) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 130307766132901)) (node (node (lf 10671546515) (lf 3539291) (lf 10671546515) (lf 10671546515)) (lf 12550824099) (lf 58829979623499) (lf 1941613)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 101717107974297) (lf 941365585509941392) (lf 13577312604388730732592))) (node (node (node (lf 303109) (lf 3211529) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 16912621692) (lf 11342766243) (lf 11342766243)) (lf 9298010295745849426076) (lf 68725718556701)) (node (node (lf 1543675923) (lf 3506485) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 12885688384) (lf 12684992677) (lf 12684992677)) (lf 117111478853827) (lf 15973531814)) (node (node (lf 119309428007063) (lf 3539301) (lf 119309428007063) (lf 119309428007063)) (lf 99517816152213) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 136902151184537) (lf 990910679573102740) (lf 136904835801273))) (node (node (node (lf 79790579942186610048679940) (lf 3178773) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347790445215167578120) (lf 100066832859176) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691372719) (lf 53332690034719)) (node (node (lf 46732801122323) (lf 3522881) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 13490512067) (lf 16712081641)) (node (node (lf 87421711769747) (lf 3539313) (lf 87421711769747) (lf 87421711769747)) (lf 105015642841255) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 106113677910169) (lf 12886007872) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 66526426865689) (lf 208915598639164))) (node (node (node (lf 1417349) (lf 3277083) (lf 1417349) (lf 1417349)) (node (lf 58826892337187) (lf 116560312827956) (lf 58826892337187) (lf 58826892337187)) (lf 96716463925156082222497824) (lf 53332555735073)) (node (node (lf 117110136348821) (lf 3440973) (lf 117110136348821) (lf 117110136348821)) (node (lf 91880723694654925561987088) (lf 128658162139236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135164195684672269221896) (lf 1925227)) (node (node (lf 4093878299) (lf 3506557) (lf 4093878299) (lf 4093878299)) (lf 66524816023607) (lf 14966972619) (lf 16040943791)) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 1794139) (lf 1958079)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 14630920282) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 68725987057755)) (node (node (lf 1695919) (lf 3522857) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 109963645616186) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 129757943210148)) (node (node (lf 1253401) (lf 3342687) (lf 1253401) (lf 1253401)) (lf 33538930286629) (lf 12175328513094859710530) (lf 62129722712109)) (node (node (lf 2214846487) (lf 14228168788) (lf 2214846487) (lf 2214846487)) (lf 136902151184567) (lf 48933972254741) (lf 16175145169))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 102264782405656) (lf 11745419427) (lf 11745419427)) (lf 35738356244527) (lf 121510733455517)) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (lf 125908377182403) (lf 62129454227497)) (node (node (lf 7969714099905612644488) (lf 3457387) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571364) (lf 6241755205) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 1187975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594008) (lf 14966907031) (lf 16980599003))) (node (node (node (lf 6198790635083801870468) (lf 3162391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 116559507521576) (lf 97318121824421) (lf 97318121824421)) (lf 12953575583) (lf 1827035)) (node (node (lf 46732801187861) (lf 3490115) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 1646791) (lf 16712016041)) (node (node (lf 120407060603027) (lf 3424633) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552530086) (lf 6376005711) (lf 62129856929839)) (node (node (lf 864779649611399312) (lf 14228185172) (lf 864779649611399312) (lf 864779649611399312)) (lf 102816351084699) (lf 66526426767385) (lf 16980599021))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 128654940913716) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 12986944728738600452128)) (node (node (lf 7822230220957885309060) (lf 3211601) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833321) (lf 131957099724906) (lf 132503030833321) (lf 132503030833321)) (lf 99135754527527676485861384) (lf 1630363545496281130)) (node (node (lf 6241361941) (lf 1106053) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 16040845519) (lf 1958063)) (node (node (lf 55528894275619) (lf 10201735192) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 1558297154291458122) (lf 137454927200446)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 15302008932) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 68725718605901)) (node (node (lf 270353) (lf 3457325) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 125356808634426) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 16040927431)) (node (node (lf 84628054252200188107210772) (lf 3473761) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1387141674337476644) (lf 129206375243971) (lf 68726792478765)) (node (node (lf 4228112407) (lf 1089632) (lf 4228112407) (lf 4228112407)) (lf 106115288703145) (lf 12544200349672429617172) (lf 2048178))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 34638576148527) (lf 139103053717661)) (node (node (lf 12013723795) (lf 3277117) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 13422559304) (lf 7449485359) (lf 7449485359)) (lf 125908377247941) (lf 66528037642313)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 13758980293) (lf 132507057823949)) (node (node (lf 53330676293663) (lf 11275395112) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399003) (lf 122060287819926) (lf 2056379))) (node (node (node (lf 368657) (lf 3408153) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325103) (lf 1827023)) (node (node (lf 99516071190675) (lf 3408201) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (lf 1695943) (lf 136904835899593)) (node (node (lf 120409073901723) (lf 3539321) (lf 120409073901723) (lf 120409073901723)) (lf 855784546461073558) (lf 7449731143) (lf 132507192090831)) (node (node (lf 1306066984232058915) (lf 1106016) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9224227824150619963546) (lf 16711885001) (lf 16980484317))) (node (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 102266795671606) (lf 129204361732267) (lf 129204361732267)) (lf 12953559225) (lf 57731139018789)) (node (node (lf 10256524826167014998022) (lf 3473749) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855301943827497320592) (lf 138554572243056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502109321) (lf 131407546245323)) (node (node (lf 10537361557) (lf 10200743941) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 53331750412361) (lf 62129856913457)) (node (node (lf 55528894341157) (lf 12080783412) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311917) (lf 122610379350219) (lf 2040049)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 16107315312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084401006900703232156) (lf 53332555767837)) (node (node (lf 1319057) (lf 3375413) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 138550948364346) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 15973810374)) (node (node (lf 84122774184073) (lf 3391845) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608667668) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 12819112095) (lf 15704563818) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 120960776315076) (lf 1693419987324829752))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 131951596797976) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405495) (lf 1135028616763637916)) (node (node (lf 29138736029715) (lf 3408193) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (lf 8412670172895966150788) (lf 16175145189)) (node (node (lf 50031738724379) (lf 3441009) (lf 50031738724379) (lf 50031738724379)) (lf 4228309031) (lf 14832771277) (lf 9298240007368016167116)) (node (node (lf 53330676293657) (lf 12214919222) (lf 53330676293657) (lf 53330676293657)) (lf 1414164371814563866) (lf 66526963769429) (lf 2072701))) (node (node (node (lf 1286289) (lf 3522841) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 100067638165556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7084410014100092207262) (lf 53332690018337)) (node (node (lf 117110136283283) (lf 3539273) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 15704342624) (lf 62126769446959) (lf 62126769446959)) (lf 48933703852101) (lf 136905372803241)) (node (node (lf 981886983952629915) (lf 3391869) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772813337) (lf 14027448519) (lf 16175194319)) (node (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 35738222026805) (lf 119311307448473) (lf 2056431))) (node (node (node (lf 1302673) (lf 3162407) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 119858981978166) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 1603338648727093284)) (node (node (lf 100615985504407) (lf 3391835) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 8560262138234951729288) (lf 1071986469458493610)) (node (node (lf 12684894365) (lf 12080685108) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 62128917192781) (lf 13577312605488510992432)) (node (node (lf 125905424130211) (lf 12483436602) (lf 125905424130211) (lf 125905424130211)) (lf 95509714816837451367415836) (lf 1126021967399051466) (lf 16980582593))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 1810525)) (node (node (lf 1695879) (lf 3424553) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 128108474179749)) (node (node (lf 12282159251) (lf 3277149) (lf 12282159251) (lf 12282159251)) (lf 12550824083) (lf 58829979639883) (lf 62129722712165)) (node (node (lf 8117414157133615939732) (lf 12885991488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297269) (lf 1080978823360118928) (lf 16175194349))) (node (node (node (lf 565253) (lf 3227913) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808193998979228) (lf 105181121517887267174711324)) (node (node (lf 1812111379) (lf 3522869) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 125357211287616) (lf 15906218149) (lf 15906218149)) (lf 125907571876035) (lf 1908841)) (node (node (lf 101715094446217) (lf 3359083) (lf 101715094446217) (lf 101715094446217)) (lf 103916265447573) (lf 1053962173398212802) (lf 132507057873069)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 14967054535) (lf 136904768684216))) (node (node (node (lf 79791760533807327459983364) (lf 3195157) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826474012186542088) (lf 102265856147496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691372703) (lf 1576312652513787934)) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 13490512067) (lf 16175145161)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 105015642841239) (lf 8707854109071898132676) (lf 9298240007367613317292)) (node (node (lf 106113677893785) (lf 13422362631) (lf 106113677893785) (lf 106113677893785)) (lf 105015911276715) (lf 66526963769417) (lf 1711436585126035516))) (node (node (node (lf 1679493) (lf 3490077) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 119858847760436) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568176) (lf 53332287299617)) (node (node (lf 6641530511650192507012) (lf 3457357) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494582086001678942224) (lf 131956697071716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135754491495030974873608) (lf 61030211084331)) (node (node (lf 2214830101) (lf 3539325) (lf 2214830101) (lf 2214830101)) (lf 31339772715033) (lf 16040714443) (lf 16040943823)) (node (node (lf 29139809902627) (lf 16912449543) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 52233044189259) (lf 1827007)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 786449) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021021) (lf 53332555816989)) (node (node (lf 927837191354318982) (lf 3195179) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 116560715481146) (lf 4094042157) (lf 4094042157)) (lf 42336097181763) (lf 127558718357668)) (node (node (lf 18143619768341) (lf 3375457) (lf 18143619768341) (lf 18143619768341)) (lf 33538930286613) (lf 113813212455107) (lf 68726792478821)) (node (node (lf 6375612447) (lf 14630469637) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 1531274456747122756) (lf 16175145137))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 12282290339) (lf 105563317338136) (lf 12282290339) (lf 12282290339)) (lf 35738356244511) (lf 139103053766861)) (node (node (lf 10403094675) (lf 3359035) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 138551351017536) (lf 3288719403) (lf 3288719403)) (lf 117111747322053) (lf 66527500738633)) (node (node (lf 7969822190145161576596) (lf 3506539) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571348) (lf 7315497029) (lf 139104127639757)) (node (node (lf 1318945) (lf 10200743943) (lf 1318945) (lf 1318945)) (lf 9150449853405433495704) (lf 14899937478) (lf 16980598971))) (node (node (node (lf 7379382255801213173892) (lf 3211543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 119858042454056) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309487) (lf 14967070879)) (node (node (lf 83418980732527781374738436) (lf 3227973) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 14630518874) (lf 16040452263) (lf 16040452263)) (lf 13893165251) (lf 15638012073)) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530070) (lf 6375989323) (lf 1648378493627121710)) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (lf 7010609527555859234970) (lf 14564368585) (lf 16980599005))) (node (node (node (lf 918828892453732484) (lf 3391779) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 131953475846196) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953575613) (lf 12986944728738332016672)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 136355146301546) (lf 132504104607913) (lf 132504104607913)) (lf 114912455614661) (lf 13355938164705535279146)) (node (node (lf 6241624093) (lf 1187845) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 8781650092566125297862) (lf 1974385)) (node (node (lf 29140078370853) (lf 11274616849) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 1558297154291458074) (lf 2072825)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 15704342545) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472861) (lf 68725718605853)) (node (node (lf 401425) (lf 3178801) (lf 401425) (lf 401425)) (node (lf 90673421238059478307651620) (lf 128655343566906) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530505150531) (lf 16040927399)) (node (node (lf 84628054252196339615170568) (lf 3490145) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1387141674337476628) (lf 129207314784459) (lf 68727060930661)) (node (node (lf 6375596055) (lf 15301640197) (lf 6375596055) (lf 6375596055)) (lf 106115288703129) (lf 121510599237829) (lf 991287))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 10201333784) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148511) (lf 1135028616763703500)) (node (node (lf 12013756563) (lf 3244351) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 66528037642281)) (node (node (lf 1269787) (lf 3342703) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 14832738507) (lf 132507057823917)) (node (node (lf 35736342732825) (lf 12080021511) (lf 35736342732825) (lf 35736342732825)) (lf 1414164371881812010) (lf 14899789974) (lf 16846250203))) (node (node (node (lf 630801) (lf 3424537) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 131952670539816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819325087) (lf 1826975)) (node (node (lf 117108257235091) (lf 3424585) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688749) (lf 136354072559706) (lf 62125695688749) (lf 62125695688749)) (lf 1646665) (lf 136904835899561)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 7449862223) (lf 1974511)) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (lf 9224218816401005428890) (lf 14564270233) (lf 16980484285))) (node (node (node (lf 385055) (lf 3195173) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 105565330604086) (lf 129204227498147) (lf 129204227498147)) (lf 12953559217) (lf 59930162274341)) (node (node (lf 10256632915856606773254) (lf 3490133) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282405043) (lf 138555109113976) (lf 12282405043) (lf 12282405043)) (lf 128106595131529) (lf 131407546245291)) (node (node (lf 12684861595) (lf 10201636888) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 62128917192783) (lf 62129722695729)) (node (node (lf 88253503491431971867082756) (lf 12214255633) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311901) (lf 122610379350171) (lf 2040001)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 16643981329) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9298023808194401697964) (lf 68725987057741)) (node (node (lf 1450129) (lf 3391797) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 109964048269376) (lf 15906218155) (lf 15906218155)) (lf 55531042054213) (lf 15973810342)) (node (node (lf 101715094462613) (lf 3424613) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740181) (lf 129207314768067) (lf 68726792429645)) (node (node (lf 14966595743) (lf 16107044869) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 120960776315028) (lf 16712016089))) (node (node (node (lf 1630343) (lf 3391763) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 136349643374616) (lf 57727649128457) (lf 57727649128457)) (lf 106115691405487) (lf 1135028616360984732)) (node (node (lf 46730922074131) (lf 3440961) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702699) (lf 138551887888456) (lf 11879702699) (lf 11879702699)) (lf 8412670172896167501956) (lf 16712016101)) (node (node (lf 50031738740763) (lf 3457393) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835849238) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 87045020344130017658339344) (lf 12482723847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 138001528627387) (lf 53332287332377) (lf 68726792364093))) (node (node (node (lf 1417361) (lf 3162395) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 102266661453876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1581121) (lf 53332689952801)) (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605737) (lf 16107044960) (lf 35737416605737) (lf 35737416605737)) (lf 57729796874309) (lf 132506789159081)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 14966989007) (lf 16175194287)) (node (node (lf 12013854883) (lf 16107044871) (lf 12013854883) (lf 12013854883)) (lf 35738222026797) (lf 136903762026649) (lf 2056415))) (node (node (node (lf 1433745) (lf 3211559) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 12214599734) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 1603340847750348836)) (node (node (lf 10671562903) (lf 3440987) (lf 10671562903) (lf 10671562903)) (lf 12550856883) (lf 8560262142083443769480) (lf 9224444023324234301610)) (node (node (lf 14832378013) (lf 12214255621) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 62128917192777) (lf 111225344864161882050265136)) (node (node (lf 125905692565667) (lf 12885426193) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187765) (lf 999920078253801626) (lf 16980517057))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665309) (lf 53332555817045)) (node (node (lf 1433759) (lf 3457321) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 138550679928886) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 130307497435301)) (node (node (lf 12282224791) (lf 3277151) (lf 12282224791) (lf 12282224791)) (lf 6863008549520194945170) (lf 58829979607107) (lf 68727060930667)) (node (node (lf 1302559) (lf 13422362629) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 1080978823360086160) (lf 16175194345))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 98966247473176) (lf 11745435815) (lf 11745435815)) (lf 1564735) (lf 121510733455565)) (node (node (lf 1812127763) (lf 3408183) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 128655746220096) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 66528037642341)) (node (node (lf 119307280490633) (lf 3391851) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 5436448837) (lf 139104127639781)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 7084382990303170461848) (lf 14967054487) (lf 2072827))) (node (node (node (lf 79791760605864921497911300) (lf 3227925) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582280) (lf 105564391079976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12953575607) (lf 1576312102422429726)) (node (node (lf 46731190542357) (lf 3424579) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 131955623329876) (lf 12819226795) (lf 12819226795)) (lf 13893181639) (lf 16175145129)) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (lf 100617327796375) (lf 1695823) (lf 1957999)) (node (node (lf 725166411895472272) (lf 13422878792) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911276699) (lf 53332287234073) (lf 1711436585126035516))) (node (node (node (lf 1417373) (lf 3522845) (lf 1417373) (lf 1417373)) (node (lf 58827026554915) (lf 12080382004) (lf 58827026554915) (lf 58827026554915)) (lf 11806208975238779568160) (lf 12986944728738600517712)) (node (node (lf 7822122132367603810436) (lf 3490125) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 136354743648356) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527523827993837576) (lf 61030076604459)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 66524279136297) (lf 14966972615) (lf 16040943791)) (node (node (lf 55528088969251) (lf 16912539772) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860085) (lf 52233044189211) (lf 16846282975)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1187936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557138605) (lf 68725718605909)) (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 119859250413626) (lf 7315267629) (lf 7315267629)) (lf 46734143692867) (lf 129757741613220)) (node (node (lf 84626873552489231146975240) (lf 3408225) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339638464533) (lf 120410416455883) (lf 59930565189709)) (node (node (lf 4228112411) (lf 14630821978) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 1531274456747122708) (lf 8892402629997261095088))) (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 109961363914776) (lf 12282355879) (lf 12282355879)) (lf 35738356211759) (lf 139103053766813)) (node (node (lf 12013707411) (lf 3391803) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (lf 125907840344261) (lf 66527500738601)) (node (node (lf 7969822186296669536392) (lf 3539307) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828761849185206420) (lf 100344827939109294114947140) (lf 139104127639725)) (node (node (lf 35736342749209) (lf 10201653272) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405299277976) (lf 14899937430) (lf 2056427))) (node (node (node (lf 7379454313395251101828) (lf 3227927) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 11275075624) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309471) (lf 14967070927)) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (lf 13893165251) (lf 132506789388489)) (node (node (lf 102815008776339) (lf 3473785) (lf 102815008776339) (lf 102815008776339)) (lf 828762948696850582) (lf 7449731147) (lf 16175194347)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 9224227824150620029098) (lf 16711885013) (lf 16980598973))) (node (node (node (lf 253969) (lf 3424547) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 136351522422836) (lf 96218878664867) (lf 96218878664867)) (lf 12953575609) (lf 12986944727638820388896)) (node (node (lf 30238247673875) (lf 3391829) (lf 30238247673875) (lf 30238247673875)) (node (lf 7084346957107568115856) (lf 138554169589866) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147973) (lf 1630362445917274154)) (node (node (lf 85837127663781805736280084) (lf 1089553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023605) (lf 1712209) (lf 62129856946225)) (node (node (lf 55528357437477) (lf 11275477032) (lf 55528357437477) (lf 55528357437477)) (lf 35738221977629) (lf 12765570287955624935450) (lf 2072817)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 15704662122) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 53332555767885)) (node (node (lf 663569) (lf 3211569) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 131953878499386) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 15637995687)) (node (node (lf 84628054252200188107210760) (lf 3514795) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1387139475112755220) (lf 120410416439491) (lf 62129722662989)) (node (node (lf 6375858207) (lf 15301910628) (lf 6375858207) (lf 6375858207)) (lf 136902151184565) (lf 119311307415701) (lf 2039929))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 125354526933016) (lf 57727112241189) (lf 57727112241189)) (lf 11732417495893667069982) (lf 995415378645057692)) (node (node (lf 801725406134829203) (lf 3277119) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (lf 8412634141899923931268) (lf 62129453998121)) (node (node (lf 50029859676187) (lf 3375473) (lf 50029859676187) (lf 50029859676187)) (lf 4228325431) (lf 15906480331) (lf 139104127590605)) (node (node (lf 53328528777241) (lf 12080701492) (lf 53328528777241) (lf 53328528777241)) (lf 1414164371881811994) (lf 1777753) (lf 16846250171))) (node (node (node (lf 630813) (lf 3473689) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 136350717116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12819292335) (lf 53332690051161)) (node (node (lf 99516339626131) (lf 3457353) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622121) (lf 138553095848026) (lf 35737416622121) (lf 35737416622121)) (lf 57729796874311) (lf 128108474212521)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558581) (lf 100949364644900102929465414) (lf 16175194319)) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (lf 9224227823600260169882) (lf 16711884953) (lf 16980353213))) (node (node (node (lf 647199) (lf 3227941) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 109963377180726) (lf 129205167038635) (lf 129205167038635)) (lf 12953559201) (lf 1603340847951945796)) (node (node (lf 100615582834835) (lf 3539285) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 7969930299079227113608) (lf 1126030764565946570)) (node (node (lf 14832345243) (lf 11274616837) (lf 14832345243) (lf 14832345243)) (lf 35737953443865) (lf 53331750395977) (lf 62129722499121)) (node (node (lf 88255274378863047984037892) (lf 12215001142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810925) (lf 138003542139083) (lf 1974465)))) (node (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 10846928735012546469894) (lf 16644186232) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 9298023808194401697948) (lf 68725987057693)) (node (node (lf 1712273) (lf 3424565) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 116561118134336) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 15570878630)) (node (node (lf 119307280507029) (lf 3457381) (lf 119307280507029) (lf 119307280507029)) (lf 103915996995749) (lf 981897982156300482) (lf 68726792429613)) (node (node (lf 10671579287) (lf 16107217008) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 118761551593620) (lf 16712016057))) (node (node (node (lf 1122313) (lf 3424531) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 138548666662936) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405471) (lf 1826911)) (node (node (lf 29139004465171) (lf 3473729) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 15638241481)) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091763) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 88521357631641) (lf 12483354682) (lf 88521357631641) (lf 88521357631641)) (lf 103916399648939) (lf 66526426865737) (lf 208915598770268))) (node (node (node (lf 1679505) (lf 3195163) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (lf 35738356260913) (lf 53332555800657)) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 16643981408) (lf 62126769446957) (lf 62126769446957)) (lf 44535120437257) (lf 136904835670185)) (node (node (lf 2214830107) (lf 3441021) (lf 2214830107) (lf 2214830107)) (lf 35737953558569) (lf 16040730831) (lf 1958123)) (node (node (lf 12013887651) (lf 16107233392) (lf 12013887651) (lf 12013887651)) (lf 35738222026781) (lf 136903761928345) (lf 2056383))) (node (node (node (lf 1695889) (lf 3227943) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 125356540198966) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 13134568226422339960868)) (node (node (lf 12282175639) (lf 3473755) (lf 12282175639) (lf 12282175639)) (lf 12282388643) (lf 8560262142083443753096) (lf 1126029664986939562)) (node (node (lf 12684861589) (lf 12214902838) (lf 12684861589) (lf 12684861589)) (lf 106115288719541) (lf 101553310987325458780586000) (lf 13577312605488510795824)) (node (node (lf 125906229436579) (lf 12886089792) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187757) (lf 1126021967399051418) (lf 16712081601))))) (node (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 14630469649) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021045) (lf 53332555817037)) (node (node (lf 1695903) (lf 3506473) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 105565599039546) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 129757943210180)) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 12175256455500821782594) (lf 62129722712141)) (node (node (lf 2214846491) (lf 13422862408) (lf 2214846491) (lf 2214846491)) (lf 106115288719513) (lf 1744981) (lf 16175177961))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 12282306727) (lf 100065759117336) (lf 12282306727) (lf 12282306727)) (lf 35738356244535) (lf 139103053766869)) (node (node (lf 1234000593027235859) (lf 3424567) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 8707709976289488486564) (lf 131954281152576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 62129454227529)) (node (node (lf 6789122479188201341064) (lf 3441003) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 6936804533563976614036) (lf 6241787981) (lf 130307900350669)) (node (node (lf 14966841503) (lf 1187847) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594024) (lf 14564253847) (lf 16980599019))) (node (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 109962437656616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12953575599) (lf 14967070927)) (node (node (lf 46732801155093) (lf 3457347) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (lf 13893181639) (lf 16712016073)) (node (node (lf 102814874558611) (lf 3408249) (lf 102814874558611) (lf 102814874558611)) (lf 105015642742935) (lf 5436465227) (lf 62129856929871)) (node (node (lf 864779649745649808) (lf 14227767303) (lf 864779649745649808) (lf 864779649745649808)) (lf 105015911211163) (lf 66526963769369) (lf 1711436585126035516))) (node (node (node (lf 1679517) (lf 3178785) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 125356405981236) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 12986944728738600517664)) (node (node (lf 7822230220957683957892) (lf 3490127) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 138553766936676) (lf 106114751766697) (lf 106114751766697)) (lf 99135754527527676485877768) (lf 1630363545496281162)) (node (node (lf 4093878293) (lf 1089543) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 16040714439) (lf 1958095)) (node (node (lf 29140078338083) (lf 10200743953) (lf 29140078338083) (lf 29140078338083)) (lf 68723570860077) (lf 52232909840411) (lf 16040845503)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 15301640209) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138589) (lf 51133398294557)) (node (node (lf 139273) (lf 3440941) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 12483035194) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 1062977070777794724)) (node (node (lf 84628054144109948558278664) (lf 3440993) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33538661720085) (lf 120410282221763) (lf 59930565189677)) (node (node (lf 6375596059) (lf 786437) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 1531272257522401300) (lf 2056371))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 116558433779736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356211743) (lf 139103053717709)) (node (node (lf 10403111059) (lf 3522875) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (lf 125908377215173) (lf 57731139051561)) (node (node (lf 7969822190145161576584) (lf 3211631) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846776247694688404) (lf 14027432139) (lf 139104396091621)) (node (node (lf 53328528793625) (lf 11274616839) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 14497136790) (lf 2056411))) (node (node (node (lf 237585) (lf 3375385) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 125355600674856) (lf 128105521160357) (lf 128105521160357)) (lf 12819325111) (lf 14967070879)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 128657491050586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630403) (lf 132506789388457)) (node (node (lf 120407194820755) (lf 3506553) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 6375989319) (lf 16175194347)) (node (node (lf 2885984291) (lf 786439) (lf 2885984291) (lf 2885984291)) (lf 9224227824150620029082) (lf 14564368537) (lf 139105067180221))) (node (node (node (lf 385041) (lf 3457315) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 138550545711156) (lf 102816082665643) (lf 102816082665643)) (lf 12953575601) (lf 1876069)) (node (node (lf 30238650327059) (lf 3424597) (lf 30238650327059) (lf 30238650327059)) (node (lf 8855234388183685070992) (lf 136355548954736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 138004750246123)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 53331750412365) (lf 62129856913489)) (node (node (lf 55528894308389) (lf 12080021521) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311925) (lf 1558296054712582170) (lf 2072769)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 16107044881) (lf 30239724199971) (lf 30239724199971)) (lf 139100905971869) (lf 68725987057749)) (node (node (lf 1187977) (lf 3309873) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 136351925076026) (lf 11611234469) (lf 11611234469)) (lf 46734412161093) (lf 16040648871)) (node (node (lf 84628054252200188107194376) (lf 3539297) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1387141674136010772) (lf 129206509461699) (lf 62129722662957)) (node (node (lf 10805829783) (lf 15704342533) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 121510330671253) (lf 8120901689))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 128653061865496) (lf 26940786647049) (lf 26940786647049)) (lf 11732412989545260630046) (lf 1135028616763703452)) (node (node (lf 1220629) (lf 3309887) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 131954818023496) (lf 4228243495) (lf 4228243495)) (lf 8412670170696942895236) (lf 66527500509225)) (node (node (lf 32437539397651) (lf 3408241) (lf 32437539397651) (lf 32437539397651)) (lf 34638307581975) (lf 14027432133) (lf 139104127590573)) (node (node (lf 53330676293661) (lf 12214255623) (lf 53330676293661) (lf 53330676293661)) (lf 1414163272302936090) (lf 53332287332425) (lf 16846119099))) (node (node (node (lf 9887797121271134814212) (lf 3490073) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819292319) (lf 53332690018385)) (node (node (lf 117108525670547) (lf 3490121) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688745) (lf 15301640288) (lf 62125695688745) (lf 62125695688745)) (lf 57730333745223) (lf 136905372803273)) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 14027448523) (lf 16175194287)) (node (node (lf 12013838499) (lf 15704342535) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 136903762026697) (lf 1139548160517701820))) (node (node (node (lf 9961593105864873607174) (lf 3309861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 116560447045686) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 1603340847951945764)) (node (node (lf 10268893331) (lf 3359067) (lf 10268893331) (lf 10268893331)) (lf 12148170915) (lf 8560226109437932765320) (lf 1126030764565946538)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 62127843418185) (lf 13577312605488510992464)) (node (node (lf 99517145063587) (lf 12482723857) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810909) (lf 121510733373595) (lf 16980582641)))) (node (node (node (node (lf 172037) (lf 3178761) (lf 172037) (lf 172037)) (node (lf 10846928735012479320070) (lf 16912449553) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9298023808194401632412) (lf 68725718556749)) (node (node (lf 1204243) (lf 3473717) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 119859653066816) (lf 15906250925) (lf 15906250925)) (lf 97926090784102505085681668) (lf 130857454583974)) (node (node (lf 101715094462601) (lf 3506533) (lf 101715094462601) (lf 101715094462601)) (lf 103915996995733) (lf 1053955576194228418) (lf 132507057873125)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 120960574849172) (lf 16711884985))) (node (node (node (lf 40134926082057) (lf 3522835) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 98967321215016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12953575611) (lf 53332690034767)) (node (node (lf 46731190509587) (lf 3506497) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 14227865684) (lf 12819243183) (lf 12819243183)) (lf 1468216364241534982) (lf 15638241449)) (node (node (lf 10404224882845128286226) (lf 3506545) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 106113677910173) (lf 12885426183) (lf 106113677910173) (lf 106113677910173)) (lf 103916399648923) (lf 48933972287513) (lf 208915598770236))) (node (node (node (lf 1286277) (lf 3244315) (lf 1286277) (lf 1286277)) (node (lf 25841543503907) (lf 109963242962996) (lf 25841543503907) (lf 25841543503907)) (lf 35738221944865) (lf 53332555800609)) (node (node (lf 117110136316053) (lf 3391821) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 16912449632) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485877828) (lf 9150666052578913616040)) (node (node (lf 1946378261) (lf 3473789) (lf 1946378261) (lf 1946378261)) (lf 35737953558553) (lf 13893198023) (lf 16040943823)) (node (node (lf 801734203301724323) (lf 16643981319) (lf 801734203301724323) (lf 801734203301724323)) (lf 68723839311931) (lf 1117012018828214424) (lf 1958111))) (node (node (node (lf 1302663) (lf 3309863) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 128655075131446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1450199766641705027) (lf 130307766132933)) (node (node (lf 100615985488019) (lf 3490139) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 1663051) (lf 1126030764498567338)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 101717107974313) (lf 132505178595529) (lf 13577312605488242360368)) (node (node (lf 99517413531813) (lf 13422362641) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187741) (lf 1126020867820175514) (lf 138555110064320))))))
set_option maxRecDepth 524288 in
private def p2477647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215c05b82f31002044c4fa80ed0009325e64a8a0519160f5c3e28617141932562e985cf140231145024c939912287447685b5192627a42e985cf1402281424d8c95016e163a64ac099012e049c07e8c4e992731444f68c89143a1ab40f789f103c216d41bd8a0d19260f5c2088407191a27f44fc80b703720cb43cc82f3129227d440a842711761192649c32919230bcc6274c8d87ae104464689fc990326a44b780b719020cb423c8c8f85ee0be400c470d8e1a127433a4c8d86f606e43cc8949129e205440c88bb10ae11a411b8116991701644b7832906620be40724c8998a227b448c8a1518de174450086af0cea321e3858703144232163fb8a18990731b450c4c81934e25ac04680bb018a2c8a63dc61d0f792de65bc885298a3078404d809718a22874364879f04b531be2e885cd1402126c5024c519232078450a809b012e31bc63d8c5098ff1c0c352867498f71a8c36286750e062862637c91903c228542da809b012e1224338867318de28643c989f5044e095412886cb06a60e141bf838b14021e644fe89f1188a123c4a4894f03d2281440a8819121e24e442b8c7a98fb06cc061811098f727a42da89a712d6023402c896f141a15ec0dc87810eee19b433582d90e8e180c2cf80b701c6044404f8193161931e6002887b100b25544024c77813a025c3658c75899213da639c1b908d131c60db8831906201da637c1e10136025c3628c5198a20952636c09d0136017402d87530fda1d043c64c6b851e0a242344c69836210bc2334c678732096a632c0c30625318e1ec846498c30db41ec831098bf1fb450c4c5d8d961a6262dc82500ad31663e08c5792ba205444e831298ab096411389f498a71a6c628c227189f1e4c4fa4c4d888a312e1138c269893031c2c64c478d960dec4f64c458d56310e24d867498830fbc1894c3f818e2e3433a4b2790062c9a61ec961171e163261dc3ef0f8130e60638312986f19d45c5858a97531ecc5d44c3584c609a42f585e9027204f42828501164530ce06381ef06de0c5246dc95311b5107624185310971106e20e8065083530c60588106985f0e14616c22704b130ae29d85370d0d30a63ab82290d35309e1c28348984b2b9435384c91571302e2688c0a984714f42594c218a7a12e260ccc19183e291c3548ab2983f1ad43538a4e983330645714c1d8d4600a401589870d5e1a2c4ca4c1b86de00fc08b4c19956e1abc5294c178c0217e42d980af0c5a0552596c62d16593056208832a9827131c34c4c118b9e16ba607c6c30d353036173825a8f071e0c34c48d5927a2352605c7550d3130263808686980f12f43504c058f322e044a34c0384221a6a600c21106992ffe2ea87a297fb1b1c3d14bfb92b622025fcc2df048d2fde41a893111692fd640988ed0b1d2e96011801f174920e619b8466902301dc408883897e715ec3354bf191da256c4864bef8f661e425f6c3830f452fae26485ae97d31cc4035488990362222441c94b11052f9e5ef87c097cb2e345ad4be3895e1a1a5f0c44517312f7e584889c97bb2c244774bb188722ec25edc2270d352ed617d844f17692f665e2888097af1d4c5eac4c90d312f4e1f28b7497a30b240454bcf8cda2f3640a890e979722e45e4c95b11352f1e4688bc592b624625e1c94f1783245442b4bbf895e1a2a5dec4c90b612eee40a894890b7254c42d4bb99292252c45d4bb78dba2dfa5dac7b1079d21764aa885c9767101c1e74bb185f60d2a5d7c4b100d52eb6179838306952eae1ef87c0910b205c4424ba98c8e14643004ba78e6e01aa5d2c6170b212e8e4a38ba192b625625cfc5cd0f452e7635d87a296331ec421f8b1897371ea42fe4b9985e60df41a54b97870a11141a74b6796ce090a5cac64b0b65228e40d88a29727256c44d831497230bcc1bf834c971f20644794b8d8b1e2e2e48e893d11e12e2618a8b8791e62e1648a88a0970723445c0c95b11d92dfe1cc87a296fb2cc444f4b7b92922de64a5893896ef19242d94b758c121f025b9c8d5127a2532455c2ff05fa006243ec94310f9207640e88aa96e31d4c34f4b6f8042007c18a4b6d89922d825b3cb6711092dae25784fc96d3221c46bc81911ad2d9e40b8b65929a1e625b1c4c90d39233e4198943119d2d862e585ae96bf0bcc1c1834c96bb0f941884b5b893619e25acc1810c7214cc2a086fc96af03642cd4b558b9a16b25a9c2ab04d52d4634586890a7e1ccc0354b4f8d161a2429f84b2967b159c59e4b4d8ed2159c0454b4b84f61bfa5a4c7030dd12d1e11086c90d392d163a686fe96871c2c3734b418dce2cfe4ab892392ca248a59ec2cd01152cee1df85fc967324644ad8946966f02dc2c64b3588a6194c3f44b3382a617f2598c81712392cbe2da85aa964300140f88b20965b18ac0354b2b86020c0c00c4b298dee1bfc152853500d520c6418882780ae201e4038826964f20040024b258a361bf2591c0051643015c400895310492c7e396872b00d52c7628c8b1b8c9a17e258cc2f507f60f3a58bc713162b0fbc3df4b13899216aa588c49b15612c3e28a8486961b001403b880512aa20c2585c83100ed2c2640a895c960f120c37a4b0581fa16ba581c4c91603089c34e4aff83fa0be419080190952167257ec0df0b392bee1b68a7295f329cc57bc37714812bd61ad836114b9) (ReplayFast.packedGroup 6 0x16c4b78cf1079a0bec59582f513ea0f244f883550e021d0c1f784a90f8e257440a889d06260c4405b81e10b3a1e6c3454cf1935225bc379879107922caa677c7030ced2cfe59f86e899db1ec43c88a1d19d70bec62743c98a362c941e4860099d312a4673c6870d22121a672c05b00b21f5467182fb05ea27d421187f319bd338e3d8879099c327d466fc793143933763a987fe99b707bc4f64cd98132025c1cd85db198d2fee5fd895899af1fcc50e4cd58e021a22669cc2f13d933461eb87c0999f0f943e0411b80f226a408d80a9020d33364b188a30621332e17a83ce999332ac5004cc781be04c2662c6670f82330e5d0890c9983026404b80fd19730e3c0974caf995e180c04c80971352017402c896f0c9218e43d28cb9198a27d466189e90b9e03f409480d30b5e133c6604cc3998a27d450c87a5141a18f43f58a1d0b8e330c50086b1197a243c40a89490f320de46414cc58f263202661c5cb013a025c4d4896f09922db427a81030942330600c8cbf85fa1e4265ec57b0b86199240cc819122532ee04c809706a60d841bc89f513d203f42e7812e9973016402e86490fda18e265bc3a701be0eaa65ac4890b3932ce0f786769963122427a4caf80ba01643248634995b01ec02d80170dfe1e4417d827c919f233c03b4cab813a025c654c4c90d8e174427d4ca78ba21e8a652c5bb0372199a651c0c70629327e2db857b0cc9229e4a588a696fb07bc1888b7d16b5326618a85890cf1322e04c809701fa0e1c0974c878132025c1a98373190d322607e89e8990f27a407e812e990b017402c863a99071fbc4fe48199926206449f4c6f80b625bc0eb8206979b2f344a44c55807e07bc5fc4c3f85be091261ec0b7018e0cac4f84be585be1de248ec49b0b15246604d8097071a30b2460c7f11431205e3f58a2081d303b450a85b5016e03a44f489191442173c5028be50bba280424d858f11e2205c48e88c10cf52f9650e80ed01d227a42e78a05016e16d42e98a010d56126c5f24b3987ae1f5a48cc70b1232173c5024919941a16d430b8c3d0f790c8e40a88ef0b1903a605b80ed0b6a03a41918b391442246450e80ed141a16d42e68c6f140a19ec30b8c3e98a3026c04b835306ce315248cc66f18a2026c04c86771232204c4a387990f260d4c1bc89f513fa111423b4b39864603b42da87eb143a1fbc3f689fd14320de43528799167219da640c7eb143931ee11586a098ef1aac5004c3f971616425f9c1b917e50c8e1918a14971b147c30040e9942a03a4191c70b0e06064662f8a2081d32e3450e83d7021202dc07685b500b225bc0c889f101d20dcc2ca8319113e205c48e86770d5a1aac4f68c77140106461eb8325064630fc33b89191236204c40a894712ba06442088c7b13f930fe04d80970d461ab412d89ec971b02dc07685b50b9a31bc5028b8d190e2852460c7031909206e40d88c0971b2e3433d40ed908228740f08a150136025c64180ed13fa30fc4f881ef13da0e7c3cd825a987f0e542ea85cd18de28346458a0507ae1044510870b0c2e19d43e28b099612246a076cc83108228740768813126e078450a8c8114321c0c64f8c3f13da32646444ca187060bcc1944c3f8b6a026c04b825b07320e8c4f889e90b9a31bc61f8a04993f1c0c3638a011932327636489ec993715ec3bb4c9985be2834649c57b0f0132066418841143a03b440988d110a207842da85d10baa17346378a0d140227a450281b919261b643d089ed03de07b40f2803f06ea27c42748c81022d324e3378c6c990315d46404c839082287433786a319061a9c644c5d1140121062da80ed1026251c42089fd03c231ee33788ed0f32314635186a5190523b63c989f506a60ddc4f688578136025c11382509083078442089ed03de1ab44f8879313ea2f8407e89e906f61e62420c09b012e1e4c4fa8227070a0942119c23308c5209624c86748323210450a40ed98a227b46448a1d03de27c4076819110030e04627419181da322462889ed03de25640f08a15032228144008a210e16200e50686170f7920060f0891918a227b40f781ed03ca32240768191140a287435689f111da28542da805912de215c05b832301ca027c506870d134e25ac0468c7b092a00144008803104a015c646c6190b1931ee33a858b0e02180c30287d70f52282242bca0d142a24646448a1d18a227b435681e103de07b40768191140a1c344f4835313e219bc2da89a712d602346498949129e205440c88bb10ae31ec64c83d70822323420389fd075602ec06289f903720ccc02b846508d2209421582371006045442480f29933017402d832f0f1e0bcc3eb83ab0ff61cf263dcc5113da07bc4f88c8903c231ea0c8c9e913da287435685b50b0e172c5008a0d192625244a78815103222ec48788570322313a64bc675192b180c244859e90832884405c70b0f7d064601f835313e2269c4b5808d06660df417989fd0372045c08a80b701420cbc1eb846508d2064416a80f310922134401880b108220cc066807702d215c43364c9386a61e6263dca1d19221f5419740ed98a227b46448a1d0d5a07bc4f881e503da256448c81e1142a16d44d3896b011a324c510870b0cea122464a89e906f6325c2e58a01141a00fc24c848f18f61e643de87bf00ae253c30183d7104a20642cf83291006)) (q (ReplayFast.packedGroup 6 0x1c9c37a85310d0d35fe0d083ce8e431c84391806a905f20bc03b4d7d8c3a0fdc3e04d7b81860fdc189482d80ae241c4164d798e021a326bbc7050f7d35d63048abc927724ec49e89109abf357c3bb4bf797ee01da402c805000922563048812900f0b8402b88071129232e4a188ca9ae702dc1894d71897a1a626b7c6090f7935b63a287e89ad709ec1e64d69898216ba6b3c4c10b55359632487e89ac71c4c3df4d618ef2357e3df8d5d974224da6adc3d5079a05cc5944be98f5a1bda39dc73317d11ce639c80690e7535663d986f69aaf089c1a44d558d522f926a9c22b06a1354603380650e79353e0d181a716a9353608981110372293401f8ab09a9718c4317806a9a9311c423583489a8f019c03484189a8b0cb4194817d01c9350e22180f9069535063d88a8c9a7f2a4c1ef8aa4969f2d3c69ec02b0d1530de2db8c369a7707e43444bd180722f4269cc0270056167269bc5b7123934d62e6859a9a67068c2d94d31802a346600b8d18905f254c4174d2f8906147a696cad30bae2aba695c0270056167a694c7531431349e3f4843f0ffd34962c58b8b0cf1348e227835097072e0c2c54d218e161ef268fc57b0e02347616f878096d7175c5b54d1b8e26126c674c7bd190b2f742c548ef929623ba5f7c777179f2f3c49b4bc785f61e42595c6a70f7a2c2433b491b9296246a4accbc70ce9234e1a08a1d0fd6234a429c94b10a5234e4698341143a016402e85cd0c75234e4698341143a226c657807b00f2016403e805d0b5a2fbc3d7895901622cac0aa83050c02005c28f875d0fe611643f44c778fe627f2595ccaf0b5625bc4d484cf165525664ac889a97df226c6428341143a32bc2d688d300f226a466c8c3112b31ebc3c849498f6e1e42469c341143a226c657805912de017431d85cd16aa16ac66081030f5e234c071859d090233a2469c89b0f5e244a42bc94b11a50f262e58b128683215c50c87ed10ae28643a98caf1136215c50c87af1442283402c805d0c760d041e4894712b6256430187e90fea27f45d589f9089e313a1a0c8571432027404d86a30ea61e341a086990e3e132463b8a1086830d0463643c98f2627d43a987e9088a27f465d87990b6a170c5898a008683226c3d78791195e01ec03c87530d721fa434d87f507920d0422c48579136180c42b85b517de189c2e785cb144227a450086b11a362854409895d0f26252c4fa89490f5e1e641b9891313e1346e44d87b317de189c3b58795195e1d743f487ff1a2b11146274bef97de313a689c07900b2340e059815497df226c64287a9195e2fbc07e85b319f7133c674c8ab0f212dce5b984de915725bc4d488aa980b01e402c82fb05fe05525f7c89b190a1ea450288570b6a1e54657860313d2177c26485b30f220d14179869d13e21a8c1b98c0495ff005426781070b65244e179879090af313c657889b0b5a03f44f481030b562bfc510891312de26a430184c9099e280400c85c905fa215c3cc894712b625644098bef1429321e3a2877690af0d4c643837b13e227b40fb8856991f25bc4d48c8f0f21336e1ce8476979f256c6814aff9226226c65786030c4e283450285b915fe25244a5890f0f2616b42d589f509921fbc07e8a0113fa27a42bd81b90cd92bfe2dc87990f2616b44fa87ef01fa2f3a489c6b119f6280244dc05900ba18d46898caf12262bfc5088a0d1a2a287468d8a190f4a1a9404d809712de26a402e8ce90b5616b458984cf140212d42e1859d0f3202dc05489470032256c3c8889b03b60bf417b81d7023627c41288cdb0629346e3f68d129a330c143c84d179a0222f268ac7eb1a27016402e86389a23027404d87010e161e343a68a149a1f2eec3cc4d0d84421a6a685cba30f312bfe02c805d15fe18e2684c7b50f21341e35d869a9a0b17243cc4b6b8da22daa681c9590f7933ee04e80970d46132427d4aff8f962bfc50e8cfb122632bc3c989f50fd216b41a1879096d7027404b8b6a95ff1aec57f4d01927a24ea57fccfb1226016c02c896f135201743d187cb0fa218d434d86890f22092c0ed8aff040d33fe2bd84de99fb0bd43c84cfb8fa2244c6578cfb0d0e1a442d54cfb92261e9402e8059195e18d44b789a909521e442d585ad0d2202c434481d7003133e617c879099ef080c67ac6bf0d1530160638c050b192e164a3879891e723cc5c2831299e71d4c3ae8a19142a03b43538cee9083285438188410ced33c635f8686906720cc03b4ced8d721a1a5e7c9e906f227f2489c05900ba18d431c85cf1226173450e491393d2283430185b50b96280467489130fda1fbc3cc8a1913fa25242bd81b9179d2f360dc8667179a1e62674ccbb190531461bd8c5113d9244e3588c5e902b245448943c980ba01641e4863890271c143de43c994420f2422789f5087e27f421287b1195e180c4d4805d00b225bc506863b0f222cac17a83c513e218041f7835509061f044ac895d1026205445c889d08ca0c4c0dc80b713d216742ed8cde99cb00540a98b8c87931ec4657805d00b601646728ced0fd61fc43f98a2114321fa44fe86390c760f2439f8a150e0a180c03d89a900b625bc3c882fb16560c0417a89f504fe27c41aa83d107de17dc3e3895d102a227448d8313062202dc6748a1101da167424484a10cea1a9c50043c9944232bc30189a900ba) (ReplayFast.packedGroup 6 0x3f42d64e0b8aea1992704c1e10d11381e34586870546081a702cc2b0b01380e16f84629c031e3c1c38dff81fa0d2a1f0c3e11bfb07ac188421f848e09140e6821e9bf70b7c4b74df995d215ec55a4df797e2162a6facc35076537ce2448df183c21a2a6f7c2df06d2118a6f6c6bb0d3137ae16f8c929bd312a424342d785ae1dfa6f3c0cb101a211a6efc1ed07b60b6c1318dde9bcb04f45914845908a015a6f1c57b09cd378604a80910cd528265048011001a003c4644189915e248c61a86e8814b0624052815d027d377e38782929bbb06ec40788689bb7185424e858a9bb337641bb836d147d3766522837114b9375e6eb836506e229626ebca3f06b629026eac3d913691bee13886fa9ba72b743048ad29ba3194432980109b9f156c2b284fa9b9b109c1ef84629ab709ec6ad4dcb8af215cc4184dc981c2103c1954dc79b8e29041bd8a269b8f0d9c1b28a229b8b29fc3858a7c9b8706840ab41c5833607126e0c2290d4136fe04485611b7b1bfc4c6827c9b7700ec01b85ae9b7306e43344db795b218245674db581d228426d1cda315d21c2c5714d3d805234f26d9c57b007e139a6d8c029004e0cb26d7c7850f0e1bd26d6cdad1b5e170c2e48a329b5f2ac42e38a2c9b5b2b7451d85c5157136ae35486b315c936a617b87909b4f0cac19882f7041100d604b80349b4b3694520835f144536961ba835d144d368e382871315c1368600380090609367e00b81dd0a3a1bfa6cecd9b0c7216626cdc59d02fe1662672c103069530c6464860911fd2ece24184a51391270600982f91381279666787bd0e26299a4f0c3e50e2627144eecbdf0f7d2766182803700720d3a4eac06702a9274601480270661273601d80390d41272637a898d0e8525a60ea8968938b07bc5ae49c181b226f6196832b054208224dcc5d717f926d61b489b183de0c424d6c42706ba118a4d4ca7505fa0bfc47349a58da21e8a4c6c6f505361bfa4b7c1b906ea11a24b4c297040d259658384b10a3a1bd24adc609151925560f6867690831a9442049538f6e339200cc99d003124f64c4893c9263260c498491592fa2452483c9a5120d23fe4c888fe91f3268447c48f7933223da473c98711cd23964bc88e491c725cc47148e1932a238246fc97711bd23764c088dc91932634464494b8f562eca045c96f0115231e4b788c692870aec6184035804a00d2024c0250091012e012804a8087023c0214041811e0102022c08f0089010e0168042808300b40204045805a0112045c96901150046008808a801f003c045400d801a022a00cc9dd003124f64e480189263270400c491593720062483c9e5003123fe4e8801891f3278400c48f793b20062473c9c5003123964da801891c726b400c48e193aa006246fc9b1003123764de80189193273400c48c793520062040c081003101fe03f8018807700ec00c403980720062041c083003100de01b801880ef241c03b4005920e0012414c9311051203e498880e901b24c440648099286202243ac94310e921364a1884c908b250c42248239286208a462c95511b9222e4aa888a90e72554439484392aa210a43cc95310f121264a9884890cb252c432483b929620ea41ac94b106921be4ad886e907b256c41e40a792b6029a461c95b11f122b64ad88ac915f259447b416d918605b2415c8c31055224646188ae90b3230c42c4555922a1552436c91510d9218e48a8862906f245441b488f922a23fa296c93d0a5911fe49e847e852724f414941d1927a07422aac8e70aa914b6471852c90df237c296486d91ca14b2435c8e10a5911fe463847e90cb231423f4863919211fa149c891052520fe447829283a321bc0e8483d90d6074241dc86d03a105b6432816c906f218c0b640a79076029a41ac83d014d20ae41f80a680ef20dc03b4829906a01da02bc82900ad203e4158056800b203c002480d901a0012404c80900092d2e3da8b4a9ab71ed46ad4b7d8d5e2df2595c7131655305e3d48c1695ff004457f4d998f6a1bda63ec36b18f9354e17e8d529a870e1c6a14bb385ea2eca5a6c03b169903c601780f085c7024c17141bb812206ea065c01f0195033600f80cc85c3024c17041f3804207ca0fac02103e903ce01780f2843700c410d42198062086210ec0310439087e018821e897f00cc25f449f8046127a2bec0950af92c763d98b1c808700740214041803a0102022c01d00892cee3c78b3a9b2b1eb43c84cc18da2329a618c09b1b29308e2ea8cc0984300ac61149198d9224625a9c02b1841161601b8c30896f02742c2404d805612da01ac03500992cd63d88b348b0302742c04583813a160a071c02701c5039601380e481cf009c07342ef81360bba176c09b05d9012601a8048839302640e4404b806a012a142c28516a5071604c81c4967b00ec59e4107806e041a117c039045d12ce01584b285e3026c178420f8052083a0e3c099038d2c963d98b24897300ac25c44b5805612d225dc02b09750836014820c841300a4104420b8052082a103c029040d34be2988d2e9a831ebc6a0441d805610726cbc6d30f45365614a82f09b2706e41b584649b23060431d80690845363e28c85f89b1b146437e4d8b89a21a826c4c5190ebe1bd26c3c4810d3924a649e89289b0b084425e869c9b070c4444ec94b113924964ad89249b03))) (q (q (ReplayFast.packedGroup 6 0x1a8c6874da1800e002c004819711f21e4c48a87e308aa115c1a185b309a2022a69ec1b50cd9312669e899493a310fc2228da0832f002c00480071e72065c4bc8c4913a20bd402f806108b61fac20f4f4991ae22fa624c79f0f3a3ca44c48d3d132a065c4bc82f312fa0bd44c083951306109c0058009000e0e6446f839b11c61fc44c885bb00160024003801918920b7c35489871d9a15ec01f849b1176215c2744f4780be009c0128f3c9e8b03ec0e34f4383de2d6a0cbc0070012002c0cb87eb120d19860f7866106293b0e030802500522df612b825b057a0bc24f2c6c7189126c616f823e832f002c00480071362065c36388e6832f27947a189b11e52262402f8027004a002c00480071e8a26543ce89910c2e16dc5be80c712e604c409681ab032e071c3fe80190e2615ec76187bc9e8b1aec4d84b7d8936164447a88a3062a07bc5be4f4393ca0d4c4d88f4312e6399c4be835716f9399e01380251ccd3d0e1b78b7d8d9225da4f2c79b13633ca44c48307001600240038d3d132a26c41a987a30b6a17442ea898711c6264424d835906d6031c30b89151262164417d87fd11de260400c895d13c926c601580251362174426484f8936334f44ca8f291312261c24d89b1113e22845988b8f16fa3d0c4bb8f470f4616d47a24f479e5226240058009000e0e8c47185bf1e8b164430b89909e8734f44ca8f291312261c24d81ef183a19e25bec9871a7a265479489890016002400380c712e617543d183a10746260c46f83ef16f926c669e89951e5226240058009000e3d0c06389730baa1e8c1d083a31306237c1f789b09e8734f44ca8f291312126c012800b0012001c0148313062a0fbc0f7893112ee0e7c12d899105a20bac30b85b70032164438986a711e2340464949dd93ba0c4a7a0c95d0f7d3cfe16f89ac9e7b04c40968197038d3126015802500c613e474c84fc97e306e46248bf10ccd3cee48a82f312f1349624d81ef1a493ce63f989309e6f06e479ac3ef0cda330c3e34f338dba1e8a5c3cb870b153cc624e849516453cbe38087130d1a2652796c5610bfd3cae0cf84589e53173469c4f279d7611920cdc19b038d3c960e381269e4707c433b4f218e521c9c0354f1f87363c7606f832a8e83019c03287409e37105420b806a9e330f3c14c83d49e2f080c3444f1585be1acc3bf4f1383de3972788c7b50f2202b4180803a9aab35541f9cbc5126d06ce1f981b308d13c3e3d8844f07993c36506800f001a23fa590c1e916413c2e1fa871d0f7d3c261c183489e0300cc4138f009e0f0f9430688f29e0b19443b387e89e0706740834f018a9e3bfe0ca8b0a9dfb089c1c682569df702e41894baf8b3616740c08bae9b7b1e3c6de4ef9801e004401b4ef78e9a1a6a77ac4b119d93bce04a808f09d227fa778c0a901c53bbe3528a4e9ddb0dcc5114cd583c23352775c7130f013ba64ab88af0bd122464488962819704f409c80ca9dcf0b642314c3986d630e2772c4ed090212d2771c6a919df07bc6774ee19a021dda76fc09501261dfa5d3c735174d3b7672381ef141d397648d867687c70f8c72e4edb86e20da45544ed987b2380a76bc7010fad3b5636087a29c2717147094ed38e321efa768c60316713b3e35d86889d9b0dd40dc84669d97120c764c53109693b1e741859e9d8b330c3344ec3998619b2760ce6b199d2efe3688bbe9d7f208c02b4ebd88d23aee40d89169d7315cc2bc81b1085220c275bc5790a561dda721c1e11c853ad62578eb09d6702dc2cf4eb18b961662757c0a101e13ab62e7859a9cfb1e9c73e4eab8bba2692754cbdf199d3a9e1b78c389d4b333c66186649d4702546e54ea18b9a2e72726c36b1c993a7e3638bd497fb17745fe4cb981fa175465c4e9d85fe0bf44984b138ba22c4a74dc8af121537be1ec8dee9d3315642c14e8d9d1a17e274bc71f0d0d3a5626788f89d270bfc3c84e8f8c163a3a748c3d91b2515de2bb87070eed3a3e09c85ea9d1b06842ff4e8b837620a44344e898cd6149c3334e87845a1a82742c4ff0de93a0e0b880ab01c53a0645688b89c2700fc2738e1309d1378e019802d1bc6270a73fc6bd17a939f639287d69cf71c943464c6587c6319273cc25d1ab139de1ef81b908c939d64f8800d0022003c4724e739742333a6bac6171ae939c60bd81309cdf003c47c4e6d915a0ed2735c961102a199a705c61b1c1539a605b8d349ccf03f40964e65895e1662731c1e31645398625485989cbf35cc2cd4e5d81920c5a72dc0c10b19306e4178c1b161539660dc8a249caf1b0c5ea4c1b98b63914402466191422f045c7889f11aa031c2dd803f0936247460d866109d13956244868a9ca737b4728c4cf169d18564178b0b1066202462d86151c89393e0ec827c9c9b0f6471e48f391e61632725c0fd17d7174c5f54e49845613447174e47811e024c1234e458922162a721c4890d1939064fa8e3f984627a271ec0c71b2638ee5e583129c7309cc6ac4e3787b206c42324e3587c638ce06483129c630e1c51e4e2f8022003401c4e2d8e3e38a2715c03f09d138a635c86889c4f1c542bc87769c4b1d3434c46158c3218544134e2386e20f82710cb870b21387e0638b891c31387635d8aa29c3715ec2e286649c3316ec6244e179066385642680f29c2711ec25f4e1181fa2db2707c5cf1c1b) (ReplayFast.packedGroup 6 0x66c0cb84451aad3dd61138d571eda09427b9c7630c9a1fa27b8c6970b653dbe1a385b29edb0afc1784bb181fa2ec27b5c45508ae022a7b4c1b9018e04427b3c2df08c63d963df8f53974222e2792c1970f221e9401580290d1a1a2c35c819700c2018c6ca873e84670c1c4a8881b128e2f244c1800b0012001c46f879503360844792842504653c960cd819706920d4407e83ac8467113c4c083d9046631823bac19706a60dc43ba4da19b421ef2156c2b7055931260e68310855b0ab4231497d891a2c8a0cdc97d0f262684792897d0f262684003800b0012066c4bc8197004e00a4196839911be0e6c4718991065e0f5c624898305be25bc45c8ba10fd6241c6d087c09e9f065c0138029080e0cba7a5c60d0f813d1e306858c9bfb0b7c2bd877e92cf0fac6fe419b9e9625cc4be800b0012001c7a789671e9625cc07d8025004e04a402f8c49033616b26fac6c50d35259e624897d130625b44b3800b0012006c0038f470c7a19244648f530f4a1ec43d68907130226641f78c311876109c4ab881d115e37d27a9c1970f213d1e7a38f5312f93afe75f80409ea71e4c3f589a09e8f312402f81c71e9625cc4be830700c2002c0048007120e108c7a98f471e9f17547a74f4798923d2c4b9897d004e00940058009000e3d1c09480eb1e9e31244c183ef13223d2c4b9897d001600240038f290746262446f861718763d8e1aa895d12c62274453881b062208cc19d4f539892260c4be819700c2002c0048007084a109c46e87b1079a3d4c3f44f6191722e8461d4f5f84f211441ea4f5d8f4e1e42731c1eb1cc538ce1f68e329eab1eac3eb4c6386aa109c6314f53858e022c3b1827e9ea31b243d14f4b92fa002c00480071e9e25f4624898306aa002c004800713221fac4838f3b1e5224f279dc3ef1e5f031c30b85bb11e53c963f8899c9b4336844c84661818e198276cc1ef16553b5e11786a09da71a8c3454eb9814604fa711c3f51da5149e24c852709bd372e01580270c4e167a458c80f116135e613c808a9a1f1ebc2fe4c4992fa002c00480070fe63d3a4e8c0c71e0d11ce23982508eeb36c44bc445d87f60f3219ec00b0012001c30185f91861065e624800b0012001c6878019005600a44c88f4b1eba2534680833d13a225dc0cb89950d161a3436a87011936261a0cbc00b0012001c0cb88f913223d2c7ae894717923d4448a82fb13020bcc4728f55130631841ec8f3b067a254440d894d1a023124687801912ce006c0f88d7905b21dd43bb857b11ce372c232842b08ba3a8c49e8c651a7217644b94dcb92da259c00d81b70362372a3bac009000e002c7a8891505e623940cb88f913223d2c7ae894717920bec4c08f55130631840f88d791a1e00647118603129e20545c086730eea3d4c2c589889af30024003800b1ea2245417988e505f626047aa898307b23cec19e89911e963d744a8881b129a34046248d0f003225b44b3801b08d21dfc23181b71d7127467aa8983067a26447a58f5d129a34044a38bc9001600240038f51122a0bcc47282fb130231246878019005600a416f8dd50ef235e44ca433d800e002c0048f51122a27443a28e230c0626447a58f5d12a2206c003800b00123d4448a82fb13020bcc4728f2f1892065c47c878f0fde260c1ec833d11c6364c5e68e35884a38d219ec007001600240cb88f91ea2245479787ef1c46180c4c88f4b1eba253c40a8d0f00321e3c07e8e4b1e4a261c19e8cbd1c6b18f43f44e23800e002c0048f51122a3cbc7af897313a21fbc71a80fd0e8a388a71ac9911e963d744a38bc9000e002c0048f51122a0bec4c082f311ca34ac4c48e3512a2206c4a68d011e5e312468780190f1e259c030805f0036260c20c87d70e021ddc3bc82d905ba3a8c71bc42b1c6d388e4c88f4b1eba251c5e48007001600247a8891505f6260417988e51a56262471a8f5f12e63cbc3c7806100be3d5420c8ed713223d2c7ae89511036253468089471792001c00580091ea2245417d898105e623946248d0f0032065c47c89670036260c792838b11be0b7c76c8e230f0210a42158ea29e4b1e3c02f8027004a3c94093819b0fd13c96003800b00123d4448a805f004e009422b83431e493d7e695898913223d2c7ae89471792002c0048007032e23e47a8891505e6239417d89811e5e0dcc063831307b21fbc4984f5d80160024003819711f23d4448a8c4913a21e627adc46702ca118a7acc5d30b593d4e7a5802b004e34e42cf86030cda06e47a9445d801600240038d0f003225b44b3801b05ba11747198dca9eaf0ef413e4f558fde3cbe0058009000e241c4c88f2f00160024003819711f231247a58da10f7a25745dd87990f2624544e8c009000e002c17988e5032e23e41b8897706e625cc79d893106a6274411380fd069d31260058009000e343c00c819711f21a8c3528c489ea7173c4b94f518016002400381971e9f1e4c47c4f2f801600240038d0f003200ac0148f2e9e77002c0048007032e23e41b683611e753d2e0058009000e065c47c802b004e16d42dc8f4a9e9b14640454f4b8b3a24f279cc2790ded36860058009000e180c30b8d2b1279343e0058009000e065c47c878f0f2624543f687f505e61d4c72b8991120e260c472898706da170c6d087e91e0a194c324808b186208b461d869b12ba)) (q (ReplayFast.packedGroup 6 0x266445d800700160024084802b08b60c1c03187750f76006441088f9075a0c644a3894f178a2f0463f89910336089c48788bb000e002c004801b127a1dd40cb8025005206e46c98469084a0b441a8825501d61b2c08a898709ba0cf43364821801600240038f7711be37ec4c847bb800e002c004801b127a0424015808b120e1fdc45d810908b60c1c0cd80630eea009401483ad044e1b1412a82d11a5611a2045c45b060e018c04587bb12ba2c523ddc063060e116c0458f25132a1dd40058009000e2eec3dd844b91f21e64355844a8f773c944ca800b0012001c7bb88df1e2630742eb8d388aff1aa478943198d4a1e62045cf25132a066c0058009000e1c4c385899d11ee1d3404586c517b5022e79483ac8057001c00580091e4a26540cd80630eea24c41c4838511f2237c35681ef0f32251c5e4831100160024003893101161dd40058009000e018c0cd838911f23c944ca838511be1ab43cc894711862f245e281ef138a237421c8677000e002c0048f25132a271446e83d7032e1c043dd87130e1615fc4ce88f7079e0f343a6813304f21bd427f85ef119205447a6401b9e4a265403187750336002c0048007003624c41c4838511f2237c3568799128e2f24619401b818e3c944ca877500160024003801b07d60c645e488b9128e208446f82db12de264200dc0c71e4a26543ba801b03de2e24063858f0036116c0318307021208c41d6879f018e3c944ca8775003607bc22d8063060e042411883ad0016001c004849b11ce1b1c5c98937110200ac01284fd0ada2dc44ce89911e7625b25b8cf25132a07bc3ba82df0d521dfc11f89778e8a300a4b6c7f7120d006e3ba89771042251c4a78bc1003520860058009000e066c031838d11f2089c3ba8f25132a1e6435186a50d56267447384c916e1006e0638f25132a25b400d8bc91c662fd424e849b104e208402281171a5706e44c8431987d607c418c4bf797ee10da668c2db03da08fa618c3d912f2065c013802913130f5c197457f9e4a26540058009000e271438588dd0f6a23da226c10506a1112e47385cb1a71018e031819b088a002c004800708961fcc47c8e67128e2e8479289950fea00643898da08897018c0058009000e022a19ec6031a550c9e30b8d1a81171fbc4834063832e009c0148063130e3d0c7bf40639306002c0048007186223e47ba808b00323b0c46f87751e4a26543528799129a34044a8881b00160024003801905be3c944ca86a50056009403184c909ee13e42b685d30f023c544c8858311c61c0c38987451d9a156c47b8907084a1e9c3f4408b811626044c18009000e002c6d888e507b230c447c8f25132a0cf44c487750336065c7a188e7064e112c733834b0692251c5e48dd5062625dc06382231f0225ca225cf6b03350c9e7ba802b004a1132045cf75032e00ac013802500160024003802919a20c9c4728f4311ce2644225808b089b15fc26284f68897002c0048007186223e419e898913061dd40cd81971cce0d2c4a78bc11ed1022e0cd844d0896022a7a1cf75001600240038c3111f20cf44c487751e4a26540cd802500521aac3cc8947178a3d0c4bb822704ad30060758c0099a31fb46684f698336002c004800701d603f47b488e29f0b06e40884f838e162662668c0070012002c4838c3111f20cf44c4819b089e399c4c889470c2e2e846684f8181f2022a7bac029032e009c7ba8f7f865a25e27bac775001600240038c3111f21a8c3cc8947178a0cf44c48f75133a3dfc36289769eff1a8c0058009000e3d0c36188e69e873c947a189949eeb1dd40058009000e30c447c86a30f322534442894717923c944ca89830336065c7ba88df03de0b7c6ea823f11ba08447bec44f06913dd63b5819b032e018401280291ee930c661889909ef306c44184c31801600240038c31120e1fdc00c8db111ca066c19e898913061dd40cb8f7b11c6031c0dc8f7d121e245c429881b022203ac1a5842508ce0b7c7bc4f7d9306002c00380091ef6238c0dc8c31120e1fdc00c8f7d032e001c004800b1862241c19e89890c0a23243d4c7a90f213df6015802500160024003866d0ada15ec47385d10d8e13f2618c009000e002c6d888e5067a26244c187751ef63cec47149a1998630ea19ecf290016001c00488f91342238c4c18991067a0024003800b1b6223940cd819718620d2a19ec9910016001c00489a111c636c44728983067a30c621287751e4a26540cd800b0012001c69c85cb130e1aac3cc895110363a4422788dc867b066c003800b001236c44d08991020a238c4c181b91cce253c40a833d120e34e469585cb0c06261c336857b0fda267219ec94717420024003800b11ca260c030805f0f72108c19e8c311875399e3ba8f25132a066c0cb87990d5a355c4bb433d87de3c944ca81970016002400389471742202c47b87b31cce23741e6827901161464323833d1875399e02f8007075e2eac0aa86030c9217f24d0c5cf1cce066a3bac353001600240038775134236c44728f7d11c60dbc7bc4f7d8eea26841a98f7b833617547334f799eee25da6d8c1971b613dde0cd802500523bf63648efc8eeb0d4c0cd8061004a00a47bc877512ee089c1288257057e1b147bb82f09ef3066c1a98197001600240038d570696237c1bd80fd12e535e67b98d789eef) (q (ReplayFast.packedGroup 6 0x28746238a0d181e28647d08a1d1f3e251c5e284c91963303c50c809d012e1a843ae8a15108232c463f4fa1981e2864506807b00f201f43f989190d8e27f44f6869b0d3a0b7c35487450eba130c50a88ab0e061de449c89411236206c766842506920e0c6778e749f3f171c18c4f9d891213f27cdc35f06ce3e6666b89fc9f2f1e4c7c34c0f8ea6303a7cac01501c53e4e357803f06ea06e416f857b0cd6243c488888310ae34041238e2b0ce6324a76ac5db1da9384650685b90b8e170c50289e91c2228027c8c16b104d3e3e1b58f3a9f173e345e38f8b14413c261798f089f1b1eac5e34d118e2628643608d109f17283403d807900fa1ed43db8a15141218246904f898e2e316a08dc8d300ba30742e68d35096a12042d7811b1ea13e1e6558a1c988f311c6284f83816e0c4c06f89f0976712a45d9461f8c3e125c2c54f818132025c02c8131025e02a40734f7f8d7e27b24ecc2d913b13dee2f487bd1eef13fc38086f499a7026c04b86a30d66334a7bac1530f6e17f27b5c6b517f300fc1ba8bf8981312246044f6998763d765ee8f469a2702cc6898301118d3d5e1ef87be9e9f0fc42314f4d8a92154c3bb4f438a3617e279cc6bf1601093609386a10d32093436f4f2d81fa049a794c7ef14413c9619680a912d90a3614684628edb1c043b687d707ae118a44dc62711353c8604e8097095e13da78dc15307a53c4638586769c5f1c4c717867499d31c146744eff81b2167a77cc49b0b1d3b267a984649d87185c4094ea98d4e310a733c1530bfd39262bd849b0eee0fcc33a4e2f9662257c3de4dcb8e0a28526e1c09b012e089c1c582589b7b0bec6844dbb83d22c8a6d8c0df0b353686110825496e31afc5b8441388261f1a203c40705ea0f326bcc7030dcd356e5838ec8935b109c4d68e81076534e6196832902fa34e26a5c2f506521016201840500d5351617b832d06521a24345817d0a7e34e6152806a926720444994d2b86020c0c48a4caf8d922dfa643c39907360122621c703188531563258c31829e17f260ec5cd0b31300e3d6808905860b2437f87e90a6a2fd6324851c97e715040c0806a976b0bd478e4baf8d8a2e9e112869a8e371c6c41241659c161994333857102ca20c25c9c9f5001e0034008891497130be417b897905e60bd46de85350906121434c86a1045e33dc5b8c6c50e852d4617c82f70f4e1bd437b89790a221dd403d80069673008c010867c965b1a6c34c84c3045600ea594cf2d0bf9238e4f4800f002200344714b2189de308258fc8d30b8e0de40dc831912a2206c4f2cb3908c9276616e8830800f001c78d49cd800e3be24cec007174d26660038f20932b001c5d74991800e3c424c4c0071c91261e0038e2e9307001c6ad4081800e020203fc00700fd00de00380369303001c4ec4083800e020a01cc007007100ee003803a92f3001c4e64973800e352a39dc0070e751c86003872092db001c6a248ff800e2cb246ec00716a101ae003806a9043001c59447c7800e2c7a38ec78f0bfe32bc3004401830205d41e84029800e00e401d869d08961e6c01441978a7e12d2014c00711f21a8c22585b500521c0401c803700761e1c0cb8019129a340447f8b6111ce15ec64386a08337001c01b803b0b6500a6003803700761fb400c819b0c0623fc19e88f90e3a00a40cb894f102a16cc5b0863d197a239a19ec0070801066e3f588f90fda00643c787d7067a24c422585b50e3a065c4a7881503351eee298851c8337066c47f477585323d5a38ec007007200ec351869c8897001c6dd44018b9a36ea19ec007082211ac238840113b108ce3a286a08337001c01b803b0b6630445b0863d11c62fcc47341978f320d4c0038039006e00ec3c98915069e1a84045c7e70b6500a6003802880c70a5c13e40618a923bfa02fc75d0d4100a62da8dba80370fbc3e3400b893a1254590400983da079459140078036002c00480070052017c47c85b91321017e014801b1322066c2dd8973071e3dea014c0070016002449e8029003500ae7548b5c805316d469c40278f6a1d8479c401b800e002c0048f25132a066c031801b12e60e04472838b11be07bc1c38983071e23e43ba86ad0f32251c5e48c6111ba2e840cb806100be113c3d88027133a1d4c3f487ed120e108c1f78f0f176a370c0d080291f061efa014c7b10336113c6bc4027800e002c0048f25132a066c031801b12e60e04472838b11be07bc1c38983071e23e43ba86ad0f32253444282df046608fa00dc0630336006c4bc837d130634ac031819b003625e41be8983004e3d3c4c08c310eea002c0048007070623e4792899506fe237c356879912a2206c23482df133a1fb4013c01b12f2065c01380291312002c0048007120e018c0cd801b12f20df43ba838311f23c944ca837f11be1ab43cc89471742202c47b819700c2017c0138029065e342420f40258e3a0fc43df401b800e002c004801b127a3c944ca81090eea00ac0458907004a220c5dd844b000e002c004893d1e4a26547bb88df0fee00643548c5511ce175c4f2402580560094003800b0012006c49e81970212022c7ae8906804b001c0058009003624f4015802507ae0f6446e8f29000e00240058109003624f404589071b96116c183819b00c6065c02f83ad044e113c5da8351033a055a012cf25132a) (ReplayFast.packedGroup 6 0x1a841c28840916703b42648a009083287404e80970d4213d44598840926728340c88a1d01da280410c86cb13da0dec3618a191f3e251c5d0811b140a185c497c7130f7922ce03d87ef0e960eac117801303b6205e0e9896c8e970bcc6ca4385943219bc03d805d091212e420e8c7f002e285411787ad195908763498691196108660c88a1d01da2804506809d012e31445ea87530eba286410c8a14832303b4664415981da28040ac8a1d043a06444f6421d82b2287408d8a0506de07bc5068e1f0c2e205a0acc1590eba046c5028a0d01da28041b98bd50d961b0c4f68a1903de3e7c4a38bc9194505660768a010cde283404e8097142a32ac50e837302b227b43658c6d143208663528f9f0e06251c5e2867510823e720acc11b140a03b450086ad070a24844518c32823703b450088d3141a01ec03c807d043228742e3821d142a046c6078fa10456089c4f686ad02b239d41c2852796622d921c2c1ef013a026c677867714321c043a986c30f190566337807900b20bcc1c288c7138233e406c833f0f621ebc0ac80b4870b1284459411b81da046c500421d8eba1eb40768a0111a6042403d8059043a005400b84a109861e442cf86990d42038c36582f3045d08760768a011b2a22ac08d421981da280433788d3013a025c03d805b00ba1b1c3f885d709fa13ec3f584a10e8608643d6875d0dee1a6c72789910b3508660768a010d8e175c3f58a21013a025c27e84a109121fc450c88d3141a01ec03c807d1a5e08644f686a91c5e182450487af0bfe344c3c8421981da28040c8c91902373e5c4fa40ed81da19bc50684d30322086450c821d143a0e144fe852713da24643a58a2110fe046c50248b38b3236d42cf487f8936185c717474b843a3202293ca0d037215ec2e2808d12d60dd401f82df1f260914443888511062f0446b88bd1272045c71584e712de3b343c0877f02ce126414882b91e010e1666b821d870a320c1c287a5141a086450c857b0322171446981b906f234144a78951102a206c335863d043a1c043818a150eba1fa421289e4843b313c5068219143215ec0dc85c503220de4682894f102a19ac31e83850f4a253468087770e8a1fa4212878105b234744f6866d12a2206c46a866f00b6017411386a1097a2c7c293821d0e790e1610c87950ffe19bc3ca84d304321d2c36f809b012e016c3c989f5044e11141c28c4b04a20bcc17e820c8e97086450c8a210e2628342bd81910b8a3144682894d1a0223543bb87450d3212f4273803f18a627b210cc7530fe2287410c89ed0d8a314a10cc1910fe228743fa89fd06f234144a78bc1129a22144a38ba1170228340dc87ed14421714076803f19a2045408b8243014207bc4f882190e962eac69089f9142a21ee17a8d948e972834046896b0c36187440788470199086650685c50c2e24720c8c6ab0d4e230450e40ed8422311c50080ed0d461a9c694869a81db03b44fa821103221a6c10c86c119bd086607689f50432337a330c9330e9508763c087ad0dc22834046896b03720b74335866d0c7a3d343f4874b084a24bc7c884648433286410c8939188e064410e854f9a22205a10ec2110d361b244f68a0d140215ec68e8c76843328346238a010af608440c886a1097a1a6c07689f51f36171442b8bbb09ce3e7c01f8c9d1439064607689f51f36311c500866f11a628343a287530eba286450a857b0e061ddc49c891b177606447548f9f13da281408d8a1c832328342bd85c51236215c5dd8ea91c563e7c5028489183a2872076ca0d188e28042e288d3032228743f9891913fa27b40dc86af06ea00fc10c87450ea61d7450c8a150af60b7c3bf89391236214c4418ea9022e091c50280b701da166a10ccc471402064450e891913da00fc35787f313fa28342e282110d421a6c25e86c1143215ec27388570fd624e451087131a3906466238a010422234c0848a0d00f601e402c807d0d563e8410c819113fa153c17988ab05f60bfc73a89f901c6198410e8a05113e166c2cf8b3119e61204350454f988e28047d086ab141a17145c2821900fa01ec03c819113fa0844222834906fa39d47d08bc9043a27e4156c7b1178d08764e28f288323311c5008219007e3e843558a0d0b8a08440dc8d05128e253c4a88bc91782206c08a80eb043a0d44212844f08ca119c4fc83df05be064210ec07b00f201f417982fb1cea37544fc42199f420ccc108866f141a269c04d809700f601e402d896b00fa27b410e82f311560bec17e8e7508f227e4106825104aa0e1436289fd14320f647cf894712a22f2440d8efb18920ab463c8218843b27b4108821d13fa1114613421d80fa01ec03c89ed172239d47d08c4714021aac1998a0d0b8a08444d3808d12d606e46828947129a253c4a88bc517422f2468088d51782205440d8fa306a203ac08a8c7d1f160adc10e887b10fe21e443e889311663a240ca843700ee0f6463085530a9e15242348c6b09be0b8c75b88269d131aac506808d12d619ac74484dd00ae07c433c4f8b941a3a447c589f89f472834212844f1d2227e25c8cfa1141a311c50085c50422026c04b8b9106fe03ac12c83490d8a10942228a1913fa3e7c0dc894f12a22f0440d811108ca02dc1eb832a9f430d4c1bd837906e627b44fe89f1088a0bcc6ab4c4784223e5c4fa8c0f9f42))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec03c8e750afe1a2c75383e513f20c0417d88c7045e361a2bfc0e90d7628422b7c07d00f601e473a80ed140a283430b854f13fa006c4ae889d0add153e1d0854e8adf03b402c80e7068a01f403d80791cea27b45028a0d0c2e01743dc863b0132025c61189f506ae153c1d089fd07de006c4b38e3306220c4c0f180c10ade1754094456f92c220544fa80e9142228344d3809d012e02344b580eb02423d8c216842f084e27e418088c708f220145938b0b18b615bc2bf86650b6e280425184c109e915fe3c78a0d00f601e403e863d0c7e16ac50484850bf10d160768a05141a185c02c80e91422026c04b807b00f201f436983411cea039c1a289fd073e096c0f087bd12ba22742c8857f13d116460638ca3062e0d641f289f505f627e21a2c07d00f601e41a08e7501d2284436980ed140a28341f78b1512ba22741a2835307463cec4f443458136026404b825b04b2078418b8311018e0d544f489f5068a049a2bfc3410746153e2ea8f80868303a450886d30136025c2a7428f81be0e5c19640ed81da03a4508828f002a12a467b857f143a01641a085990b3e173c071457f91a630721c2c3ef19990a3e076828f0b22089c4fa857f118e234c66f83851a6a1f6c05687908b2315fc4638a0101d2284435f87b9141a026c04b805b00ba096434d869d06a61d743a984bd14321cfc2bd868711a612242c88a1d0b861ac45b987988b231f7c1c2457f81d2284435f809b012e07e46d0454f8406319a294c3e50f7d0e1669a80a916a90c9e2ed82b787461e8a147c0ed01d2284435f82b681db03a450889ed01da1a8c1478a1d0d6e280415bc4c91e410a3e4f680ed01d228445b58a010d6a2302145c28f051608fa076c0ed143a27b40748a110f72016c02e82b7064e0e1445582fd180a0bcc254871d040e381c28d868d0d721cfa1c2ca1d13da1e443d78327941a01ec03c807d141218243de895d177638443cc837b06e20ddc4f489f10b2227f215bc0ed19c104be0ed822e81db17340748a11173a0d4c50680e914222dac50089ed01da27a42e2803f011a25ac3f88a190af61fcc4fe81b905be347449c893f1282220c42b8815103609141238e2b09ce19b4335846908ce06cc15b828f0a523c02076c8d300f601e403e8cd90bb639d40768a190ffa27f458a83ef06d2257444e8f830b3503b603e807b00f2336473a85db01d228445b58a01141a15ec07689fd07422e72076cd1d126e2e8458a40e980f601e403e80ed13d203a41c287f1143215fc66c8e75025e25742a780e90fd628843f88a19064e03b44f486db87463d42097c07d00f601e407689e901d215fc66c8e750fe604bc4fe457f81d21fac51087f114320c9c07689e90afe0e6c3d18c9d01d215fc3f58a21141a281430b8385179e03a43f989fd0fe2286416f87eb14420c9c07689e907361e8c3518385141a324c3638a008aff03a43f58a21141a281430b87f114320c9c3f989fd070a03b44f4807b00f201f473a8f8100360e8c4ae854f8afe27b2193c0e901da27a450685b50bb61774502832714010e162a780e8849b3d4c79f412f8fd61fc45108b17143103a607689e90cde026404b8059143a0e143f6879313ea03f407488ab05e60bfc72584cf182216cc07387df049903a607689e9143a1e4c4fa80fd1c220e143f789fd0fda2864499807b00f201f4074835307020e2c3cc8e7513da251c4a681ef05be2f244428c61047e27e41088d2281d303b44f48a1d0f2627d407e8099012e04bc0938d9501d10fe60ea8208870f22c41fc4385943a03b44f483850ed61ffc36d8387189d1b6e1c2876b0ffe287407689e90db61e4c5d889f48db71b6c1c2876b0ffe287404d809900b601642108d1508ed1b6e1c2876b0ffe287407689e90f2627d42c8c0fd17c10e1650e8a190fea27f458f838506a60ddc1b089ed13ea0bcc40b438581da27a450e8b1f1166286451089330f32251c2c88933143a03b44f488b30f32251c1c2870b142a1eb44c88daf0f0a1e1c3378a0d0db62004301861716ca28146ad85d90b3520063fa89fd070a1c2c50a87ad132203b44f48a1d116624cc3cc89470db62e843c287870dee19bc02d87c117560f5c4fc827b0412200419846db970203b44f48a0d016e037c50286170b1916465d08b81178a03b44f48a1d163e22cc5108a19070a1c2c50a87ad132236bc3c287870fea27f4499866f0db60e5c5008d5b16ca1f045d583d713f22ed45028b5b093607842c880b706612d9650686030c2e281406f859e963f286451089910fea27f450e807b00f201f473a836d07de2c7c5b281ef0d8a27b25b2c933143a1e644a38bc906212c7e50c8a1d0f0a28342e18e571401279613d86f6870b26443fa89fd1266287407689e90f2627d470886c513da0ddc171879913e2251c179838117420e124c8ca1d0cde1e4c4fa8c6d1c4a1eb467d4933943a03b44f486a30d5a27b46e18c4e916728342da85b911a636c4502484181be0cba40bc0ed13d2089c07e834c870b03b44f48a0d0f7e1ef41eb86171e3a2812171c3ef1e263d0210ecb810b1508665bd8318832328340dc82f505e627e44fa83df06be109c76487be82b3119423482af05c5046e009881681db042450680ed1402046c0ac89f10322287410c86cb0d8627b450c837b1f3e251c5e2821d126628844598a19143a) (ReplayFast.packedGroup 6 0x284402c8a01095e226c758496b91da28840738701140a283430b8817143a0bcc0748a1100b228044b586871e2e12244f689a7128e1e643598a190ea639fa4d3ca0d1323185c10e496b80b228040748a110d461b343cc8a19128e24cc5d08a15175634244fc491981d2284402c86bd140123b617988c18f4a1e4240bc0e91422016450083831981200600981fd12d90ef64298883022a3004121434187de06461aa831080b3016438e80e91422027404d86b9102d02663678f16811b0c043c84059877a016450a87ad013201ec02d875d10021bdc4768d9480b30ef450c893314421e9402c88d30fad016650c83bd126628843f58a1d0d6223043838709141a170c3d281910af60f5c4998a21141a27f44d3808d12d60d044a689511a02206c02c89ed05be3c541bb84690e921d1c0d88c7080b303a450886bf00b21a22460ca19126628843d283bd11a61f5c50685c30af606440748a1113fa0d044a680591a021a2468e8f7e877b28340c889fd143215ec04c848901d2284402d805d0a9e19fc39f88c1143a170c3588919068232ec4a683bd11aa1d146b884de923328740748a11013219fc380809900ba134c25984810d6228342bd8919129a34043bb87450d3123062a7805b00ba2302499c70501cd23b60ee88c7060609f2400c483002e01ec02d8b070df21ed413e41918fe6064479443bd941a170c380871d143215ec3bb83bb96f61e620c8ca1d0776039c38080990e0a28543d6807d00ba1e4c4fa84450eba1fa437a8b0717e902660c880e91422016c02e86870e021c742a78a190e7e23b450e86b1013233dc1de89ed129a3404400409981d228440c886870e3a28644768a1d0d6228342bd805b00ba153c39f87010d1607844698099012e01ec03c807d1cea24644a3894d179234043bb87450d321a6c26781d30f4a231c703879117b6092c05880ad13ea049c2cf835b13d2328c50249198d6228342e18341190523b60c8805b00ba03a450886870e3a153c460c7eb0e7d22c601f8375048d205e3a9878c900724e468e4801941a15ec68e8c828a9f03a450887010e4a153a3e2c2fb1ef906460c88a1901d21ae450847a185e603f41c0834c81c7004c071471d81d22844380872f0a9d06460748a1103221aec50e41918d4603a45088a0d00f601e403e85c303222eec3cc83bd1cea0dc47bf454f81ce28821deca0d0b860d044fe87990f2627d47d08c8917c10d063cc80e914220db41bb87a113e106460c88341077a1c0446980e91422153c3eb868d00b3016c02c8791063a10643c98f8d13e9153e1a087950ed61ffa1dec7a50f5a372c510434183221fbc5108705142a1eb40c887010fde28843828a1501d2284404d809900f6016c346875d0dee075413e843f1a120ef417a8477049e25a20c8c939141a15ec35180e70f0228843f780e9142227f416f8f7e81db174c27e40e781ce28743f9834081cf0d040c880e701da281450686170b721c744ae88ef1776153c59b835301d2284404c8097065a080c4f6837b06ca27a479689f48a9f28342dc87990f2627d466983bb8fea28621a0c19101da2814506861701d2284404e80970a9e1c744ae88ef17760d0450e85b90f321a8c2c5848919ee27b435b8c7514010d0638e895d10a6153c0c880e701da28143dc87c513ea0e0c1a089ed13fa03a45088a0d00b601646608e410f2228042dd81b9007e045c08a8c3d01d6107c1dd8bac8f8b064407389fd0e3a258c40d834113da1e443d889f90b2223022a7c19113fa03a4508854f143a0ddc3d0c9ed040623b22a7c9fd068227b41ba835d1c8106462a781908f0b03a4508809b012e1e122a7c07d00f601e473a80e91422026c04b854f143a0dc41ad836d13da27d44fe87858d7e30ba2a7c07d00f601e473a80ed140a283430b854f13d21e1470c454f80fa01ec03c8e750a9e27f41b4835513da24644fa419180fa01ec03c8e7501da281450686170f7203a4508805b00ba064450e87851c3227a438e895d113a153c4fe83ef0622078435d87f11956394c3ae873f0d111e160768a05141a185c477895d0f791c7607688031409064603e807b00f239d40768a05141a185c0748a110b7206444fc852912ba23bc44e8bbb0b162d743cc848903c23b4a0c8c0ed140a28342dc807d00f601e473a861701d228443de895d11de2eec3c9879913ea1a8c70c858b13d212242278dc301fa354c70340e78322287438e807d00f601e40c88a1d192239d43c289e901da281450685b90c2e1ee40748a1100b601641d783e50a5210844ae88ef113a2eec07383110f3207843518e550b15039e03e807b00f239d404d8099012e01641a9835b06da27d44fe82ff08ee039c1a181268f0b1e1464889f08f0b03b45028373018e0d1438ecceb13f10d161f289dc832303b45028a0d0c2e01ec03c807d0322004c00a80ad060602c417c82ff13f239d44fa83e50f8a257444e834513d215be063835906250d160748a110132025c02d812702520e8c3d085dd040e2d3a0c8c0e914221aec50680ed140a185c2b782f513f21ef44b1881b05e627d41a289ed0322286463b859187be3cfa0c8c7fd13fa06444f4857f87362ffa2b7c345141a03b4502861701d2284403d807900fa39d4637856f13d216ec063857f0d161224710834518de03a450889ed0ade27a40768a0500fa)) (q (ReplayFast.packedGroup 6 0xe3c1c680489a7317342d54d298dba175c68ac38d0f450d9e1b38a2b06c2289a1b3c37906ce29ca689c455045a304c3c783489a231c9c35d8ded0d3630bc0ec86fe99ff2e845ba4cfb85be3b32679c277001d0ff61ff83fd00d5039e35e80e68817102c204806a88271404418428d85220a3202cc05908252fce02c8bf2990f01646434cef80b234e2675c0591a95339602c8d44800f016400349cd80b227324cec0591339266602c8998932b01644ca498980b226224c1c0591305003e02c800e801b0164006401180b20042670c0591ba125ce02c89728e77016439d472180b21c8247fc05911fd2d3602c8b4c91bb016446e404980b20122025c05900952cf602c8b3c80d70164035482180b220823e3c0590f8d337e18883150cf2059c295805699b3016402d800d0022003c01d869e99af0164314862500d5334e2e7859c999b037c664c17b0b3532ee1c58dfe99630a8c1974cad80b200447374cab8f661bd2651c0591946194c328800c994701643298651001e374447c4c9d80b225cc39f4c918a7e15042cf4c8f80b2080c78b868b0a7e34e2645c2df048a220c45d8590880b01642024c89854a0a8c1984c839ea63d5a640c0db0726369a63ec6171a410c6618c8799149e1ac473f8a4693fb0f7c3c98a4106f217043a989fd11be293430b81b90f8225844b188151036199c71a8e7691bf01643a9879314821ebc72b8a4b148e18347a5895d11de2eec2c6858b0f3202dc244849b0d46293c34d86990d0e08ac11684cf13121cec46f810518f3050405a49fd82120bcc4fe8a3e98ef01643e386f698eb16ac2d985d3020d280602c834d0d3a280434d4c718e0a204c6ae877698df158c636c60116ee17e4633c17516c9317e054810698a7069c6bf4bd78d461adc3598abb17ae2bc2628c69d0d32313e165822e98931bf437a82c704f9311e162827c987b01642578e650d0e1a2c6cd8541054601aa617c55f090a1472415c6c90d3504de4138805017e04dc4154b638d962d8a611c10306a1304e3b487e896cb06745b24c0f8e0a29a25fac1a717e9301635c869a98031af434d4bf5833e2e6a5f8c4c50b5504ae06980f702552f461b38a5890f321e44384bcf87e20b742314bcd8bde17a40c78eb8976b12f402f4bb1820201fa462c1b11d45222e3538e2e906f088412b4507845a1a6a142c6171a42257c4948b491686255c4578d0112ba246c4b0870b1c5e1c3433b87770ef212540e782870ae60aac7518b0b1116231440282850a0e04f405f8e8f07d2196c41b4baf8a66147a5c8ca9103de290a5c2c1a308b12dee30085f902ea05525b9c0650c752dae54a871315212d96057815496b7297452c8a2514b62cde1af84271ced2c7e353849b0b6e33fa581c059001a2732510cd75157e18345654a1d8aae14bc2c14a19883a18042fc81750a7a18ea50ac5bb17e12846063836b1f0928361ec8a98920f01640078011001a241a504ce4d1479281638086f51b4528060d18b3c93fb29347c78a2293f30b2c02d49f594e63e3c513405b80b2016a4f8cd750f7925ae35d896a93db1e3c6cf49678b8e259a4f4c70f1e45269e17f8ce48c6f01640b8806a8c6718cc0338636934b1a9c724487f8d4e21fa004c0210011002e010800a930f0244745496b9cfe394a4b3c379179924ce1b4896692331cc477a48d38ad236fa463c757175d22ce3d98f7291571ed47af4061812a0182203c7ab080d205e3d98d888f0b0bec78747758586393a38ec1dd0ee9018e0ea80628a9f02bc78140e99a3629d2073cc1300f9026e3ae86f680fb01640068011001e25e203dc22714a901e602c8bd080b7003c4c3405981d2284402c8a010d7a016a02ec2070d19016e04d807d00f601e402e8e751166016c1b6836b1c7e287202dc05914023e1c02d854f1409016e02d8a2118be28342dc807d00f601e402e8e7501ce22cc02c8a010e3a0c445e489470f321acc58189ec8e3b22cc04d807d00f601e402e8e7507b227e417d805b144213de3d5879081cf22cc0748a1100b228040f0868b094622ac02d88c11441025e42c88f480b722cc0738701012e281427b89e900b6370c4f644f7813601f403d807900ba39d47c78a0c81373e644fe809b13da1e4c3c289f4813724646418a2100b7039c380805d046203a4508805b0d12081c0e9871c812f016450080e917c6284202ec05d09ee287404b89ed01360ddc4fe409b812e205c4f6409780ba0d4c02c8a0101d2284404d809704061b5412d481789ee287402e805914020d941bd89f513d2174c64544f781d2284402c8a0100ba0d4c660405d81d2284402c8a01102e27f402e8395198101760748a1100b2280435e805c813b0df4222834880bb28740748a1100b2280402e809d0946323a04ec0591402027404b84f68a9f234c02c8a0101d23ad4508405d81d2284402e868903fa016450086870946231c2a78c4e8e3b01645b18a008a9f205c4fe810317c1017602d805d0e3a153c3e4873e902f205c459c9f51166337a27bc4f70982323a459c0591991226e1cd8cc0902f016450080e91422205c2da889b143a0e0c4d2489b941a171c45989e8902f03a450880591402283440b8a1d12d612bc44d8a2101ce1c0434386a30daa1b343cc89ed1432251c4a882df12662e8440d8a151b7a27e41ef8bab12de2d944f4489b81d2) (q (ReplayFast.packedGroup 6 0x26a426789809b133624008424f9976093a6fac45701fe0d4265dc22716c5283622b80f9069d09de3a98df4849f089c29382fd089a353422a8c4b0a4e089c17e844d1a9a11543b488df0d420d442d48c130f4a1a6c6d0824f03be09dc35f8cbb118e28345668acf1a822a7c5688ad514621c0c1ec80c713b92836293822705fa11346a684550ed21a841a885a918261e9410d8cbb141a2a6c2de8a2b1ca7031c5438f071555149e3c9852705fe26a4727c4cf007526a617f82271e72017c58086a10d8a1d143b387691c962ee44d4807f11c223dc00c8703134a3c32725c1051b3d149e113844d1c8211546e58f3900be392434e86a10d461b143b38d9f0fce00442d888e711c223dc00c85b50a4e310a724c80b0ca20032720c44d06a2308c6cf8e15006d283611382fd089a353422a835119761da434d86a10d4616a46098e410f321e944a38ba11792392410d83ef141939267a58313018e28f2720c5c10b7a28b2226c457089938fe35f869c9c2f20543354e15899e1a8221cc439079d370e6f486831e4927f64928c7f1af2122427f84869017040c2d947578ec21d7c581423b8eaa1d5c58141d581ea0bcc0ea8457020a194c5f08351069608441a9837f047626fc4fd8a2b148a354c4e68b350fd22a1c3d287ad0b5a16cc5558aa50b6a12f426784c90d2a25e454d809f0d6e00fc5b38d0503c2251c4a68ba111aa139c27284890a4a1a2c551880b091e0fa4004423b83aa04145f0823b13fa2ef243ac87500ad2ef63ca87fe93fb0bcc22b810506a2194c3d287e9139b194c0828f708477075422b86530fda0bcc082834b06fe0d4c1a880f50476288c52b8d530ea62cd446f8a43149616b44fe83df149a395c2d985b5149206e43048b75148e133c34a895d12c2258c4bc8bbb102a206c06c87990cda11a405a86ab0ada0b440a08a4f0e761e3211dc1d5020a194c07a8795047616d45de8dac8477075422b86530fda0bcc082834b06a60d4410880f50f2a273411d8a33151e2b7c6a9875307be1fa43d685ad1cae16cc56c85df1562133c34a86b71a0a2d9c03f894703c203645d080b5065e202c0b988dd15ad27360ea86530ea6086a11dc1d508ae194c3f682f3020a0d2c1a98351042203d43ca823b14522a646a9875311be2a342d68e570b662a242ef84cf0d6e34145b3807f128e078406c8ba1065e0f5c5ba423b83aa115c3f682f3020a0d2c1a980f51c2a08ec51e8a310ea60f7c5ba895d1776395c3cc86b7145908ee0ea845705e604141a583530fda385407a81b9139a08ec017802d13c604541ef8dc316e938563a988de939b115c32987ed05e604141a5835306a208443ca8ad51aa61d4c1ef87e90f5a16b472b85b3159e2abc2ef84cf0d2a1adc6828b6700fe251c0f080d9174202d4197880b02e62374566423b8372075422b86530fda0bcc082834b06a60d4410881850f26273431f823b143e2f5c6a987530f3225344a788851782395c2d98abb099e00fc03f8245022a027c16a8e16847706e43c983df0f1618245ba8d530ea610a44ae896112c6214c5dd881510361e64336896f1cae16cc35b80950476133c4738833022a027c70a49cd837207544e684570ca61fb4179810506960d4c5eb8d530ea6259c3cc86030c0a253456488d51cae16cc55d84bd099e00fc272807f09123bfa719c0c51d452e8e3cc8ba316e93886179837f1aad35861ef870505be35826e5c4cf09a2003401d4d4d8456003c3b38d8a83ab353422a81d50fc21f8c03e84d10b65353617981d506a235341168dbf8ca2016a6b2c60912cd353617981d506a233fe11689890b6503ce05080f28ad7142c2b58537090d27361ef8b750c1239aa46fc7af1ac90ace2e386b3056633ea3c5c3df1cee33fc45c426d84b2095c14e82f083ab040c07580f505e61e546cf89cd0d361a842d384cf09a213242d480371606086c689845518260d4c1bf837d0f4a075435c87fe83ab1eb43d787a50d461e5436f878b059e36b413681d50f3235344a3894f016e2e845e0832f07ae107c0c0859b1b7e237c6e5803f022a384456f81b91555384651087c091bf292446f8a569b7f2acc55d880b156927366cf810301d603d4179833f068e08b4113822b139a262401b8f050ca21a643d287af0f5a16ac2da8dbf137a02dc6a683c912db25b407280650411353635187950dbe1fd46a68dcb06f62f0c3cc8ab315762abc55a8ab1128e1c2c6e8cba11add372e51a8a3d146228dc5158a330e160ddc6858d6e97870dec01f87991786044a6a6ca23149e29445268a57149629143858d6f06f235346e1c85912c536fe32885ab0d321e5473f86b90ffe177c6e48de90952142c6c3806a96cf0dec01f8b669b7b28b45238abb155e2ad455b837b0e0a1e644a38ba11ade2ac26dac6cb0d3d03d607e80f49b5f07f41964da1845a11541a44d9f8ece1da458140f581ea0e04179834d069608b41158457007201e46c4c4cd1771361e1028cef0d192ee667085b285672ee43cc40f587020bcc07a834d0696115c03c8455056505be093816f038d0ace4c486510b65086e22787b10fd107360e682b3050e086a6bfc1db03ae0952177c2bd05dd35d6113834c9ae318342f7440d881e103403548799a6a30740be853f00d5144e2fe85f90296144c035421b843621e40fa4d4b88c62f2e5e583109a8b) (ReplayFast.packedGroup 6 0x2f145c08ba1119629dc24d858b0c2e29ea465c2f901721e4c53e80d91b2a29fc6e28c971a411e5e35580b90f2603dc2d685b50b9e1e6453b8a7b128e126c4c841bd8f2602e43a9837714821b1434d80b90f260ddc5208221044a1b141b68a5908b60d9c3cb816514fa1d4c72b869914ea372c7278653166a03ec06882f90fda29c42d680b5150a0f7c2e7814f14ee2884708849b190905963c980b90ea61ae434d8699099e05941a9836d06ee29645208c8f04420be448a416581721ae460587930ea639fc53a89b713e625ec46681bd0c7a194c3248a7b00fa29e42e182a90fda1e645428947129e18245d088150cce1ef43e081b1052205920dec8cd01721ae460587930ea61a6c73f8a750fda2a140de80790fd2237c3d88a7914e229ec1ef85c3174506f605c87930ea61ae434c84cf0d3639fc22d87951196245411081db03a606f452c8ce5169e1a241d58cb70e66173c4ca832e837b02e43c987531cfe1ae434d8699099e232c48a8221006a074c59a8a710fda2a144668a7508b61e5418383a70d1223743808b15068a257405b8bbb1a0a289c07d81bd024d232e3c980b90ea6021435c8699099e1a6c73f80130202232c11748cd81721e4c3a986b90d32133c605869b1cfe29d435b8a41118e08845c989150ca60404465c5ad119a29644658a7a919b1ae467b820305f22d3c46e859518f1232e3c980b90ea61ae460588c717262cd453886530fda2a141ef8699099e1a6c1108915119622744ae87c117a6180c53c87af1861232e3c980b90ea61ae460588c717262cd453886530fda2a141ef8699099e1a6c1108915020216b473f83110626078405b88cd0fd2232c45c8ba10d121c0458a48cd8f1e31e446e48cb884a364c51385cf169d11e606e83ad8fa6060a18cc6bd1879093e77187031aa907567a98dee817307541278b970f5a1ebc3d2878f0f2a1f743ed87d9063202e41168e871a26141c1a884bd0992169c1a986a301fa0eb43fa8dad0f3236f44a3894d17422f2446a84790cf3127c52b44798f5a1ebc3d8867908f2333c1f286031cbe288223cc7ad0f5e29a423c8a62893f28f45788db315bd0c660ea824f172e1f6c3ee87ad0f5e1ec43d2878f020a11346a985ad069616cc10886950b6a0d4c25e84cf0992127c18c8a5717ae2a6455d8799128e25345e488d5119631845b38e311555232e55d8a5703c207bc5738e07169e122470784e5007e28f218cc1d5049e2e5c3d287b10f5e1eb43ee87db020a16b42da878f06960d4c2d984c9093e354c727844d0d2a1f64465895d113a2eec3cc88cd07ca2d7418981e1016e02d40a089c50632291c52986ab11ba293a4e2c6ad0d661adc55b88dd1565233652186b71511232e0ea824f172e1e943d887af0f5a1f743ed81050b5a16d43c7834b06a616cc264849f1196350454988cd1876204c54387f5152923363048a8e919707541278b970f4a1ec43d787ad0fba1f6c08285ad0b6a1e3c1a583530b66132424f844d0d2a1e541f28ccf0a521c044658da30d1207841888bc9128e1e646db88cd1aee182456848cd949a1acc56d48cb8fea0eb47078a20893f28fc5348a5b14c629bc52f86b7093d02e60ea824f172e1f643ed87dd0f5a1ebc3d887a50f1e353403e8dcb1c82151472485b30b561a64108803901d603f42da86a3017228fc5348a5b14c629bc512837b093f1e644a38ba108f311e43048a6488f32eac4098a5d0fea29aa05cc24f01720dc477640b98d4616d41278b970f5e1ec43d28799128e2e8405c8a431496295c1f28b75149902e605c8b968517183461d40b98d4616d43cc894717922dbc4a688d5110a2e845e284790f5a1ebc3d887a5049e1e5414586bd0d7236f42ef84a90172127c33ccd4115262a5444a8a8e8173278c5788adf147a15ec7098b67178623340f180b91009127e1f28ccf0626180c759428b9dba0a2c5668a9115ae2f4c573428b96de07bc18882430cf219dc145852b19be232c24f8a29138a28f224fcc33007e127a5cbcb9717e3194c32887e30fbe01f4329865117e208b461382fd1c9e1a82613c22d06a239042d48dc097e30bfc006822d18452e5e5cb801310162fc422a84571b952fc640582ff0fd21a5c6114b97972e1fa47258d531c9e16ca5cbc45508ae1f846a68dcb00fa020c6c48b01868e1a82506c3e50a5226a644883b49303181470c415d8d660dc43cc8947129e2f244618815126617ac333866502ba061c751493187ca35da483c5cb17e1149e1f286ab06e634144a38bc517422f2438d8f0b18ca2d7477d8dba8447088c1a7424f849e149a472c6cb09862c02471c38b14191f163cc86750b6a32d2293c2270f2a149c22687c51a9a09dc22a87691aa6312c35085a9182623263d287fe8f8b089c293844d1c8211546e586a108aa372c725808a8a4f089c17f82fd1c9e1a843b482fd05fe089c3508b010ece392c3518b9716ee2ee42d985af1262232403f893d0c7a173c47180291e1a3594483424f83aa093c3e288e506a6089c2268cbb14be16f413b8a6b0d62149c3cc8d4d128e1da45e28bdb0d7e299c6ca8c4314d12396113844d1aea36847258d4d1b961a823e2c1d5049e1e4c65d82ff05fa239426789a8849f07543c9824f06a60db41b9822719761f1451580fd069a0bf44d484cf1d391f1665d82270f8a111461389a705fa)))) (q (q (ReplayFast.packedGroup 6 0x1d1c3058f7882bb1e4c05c8769051a1e943f4863d0f7205945408a4105be0ddc53d81190d66237c53c82a9136e27cc4bd870302ba22ec47d890f127234742bc83b10f32251c5e286771dc607b420381b1085611a4333816b070d101e2b98ea300ee3a3c20343b18f2602e40b28a8114f615cc52082df06ee04643b4828d11be29e415489b713e6197433185eb08d206341d88bf6880f22dc21b415d8f2602e40b28a810e061acc48d8bbb0cea3b8c3cc8f9f091229642dc8797144d04663c980b902ca2a0408c8a730fde2a1452086b30ed20a3446f8a79055226dc53d860902ba39fc53a80350af6170c191879906a60dec6e38dd7080e29dc29387ad14fe1c14409895d12be25844778d01102a3d1c3bb8cbd0cda1d1c0c58163130d149e05c87930ed20a3446f8a790c12059454087e90c7a32f44868ba11186204c3de85e91eee29fa203c5cf01be1aac098859b0962070c31c432381721e4c3b4828d11be29e430481651502251c4a78ba1102a204c65e8a7f0c7a06f63d687e882bb1e4c05c87ef150a18240b28a8114821acc53e87131c5e35bc244895d12362eec33b8cb303da079452c815d14ee1aac5138dc71f3d057605c879314fa059454087ef150a1c4c6b7895d123619dc0f08957103a2eec3048e2f136e27cc4bd85b9093a12541918799016e0d4c19883d707f629c45b783b482331e4c05c8165150229043598769051a237c53c82a9136e25ec1bb852714fa1db43d287e914f618f4465811914e206f453b85b90c0a1e640ae894714b2230c2038967058626420dec6b306ee0b7c1dd8a75099237041598a270ba602240de89150d4212841618eb11b36121c2998c770a4104663c980b90ed205945408a410d660ddc16f876d14f6149c3d288cb077629d42648dc10566289c14687e90c7a29f446f8a79055226dc4bd83af023229fc48187990b7229dc0de891511821284355830492070b7c4a3894d12a2230c6808ddf10363a3c68e88c5918a119a08cc7a50ed213242e986a11b820b0c37b86ff18061f4c3968a1d002a120c6ca8beb09ea0c1408f81191b4d232e53e876915021c043818a7f0dee0b0c35084c91195149e3c980b90ed239fc53a816515020b7c1bb86b3051a149c53d83bb8b860eec649476d82ca116c5de452788b62a043ca87ff06ee1acc3d287e914f618f42bd85c30f3225344a789511a02205440d8f15197a180c3b6428d8f2602e43b482a902ca2a044db89f312f61094164844708a20b145398a710fba149c52083770d660b7c3118a750d4212f44818a8514f615ec2e18799129a253c4a88d0111aa205440d8d1d1e2a137c2338f5b051a14ac3b681b118b6180c41785531979240e3c980b902ca2a041ef8b2f11722e847ab8d771861232e3ca86df0d35188e26486a08a4f0b243c980b90ed2149c05c87930ed21094164844708a229c43ee8ba314fa2f5c53d816515021a9453982c5055226dc4f9897b0af6170c619849b09322fa4613879907ba0f641ed894f18b6203c52c88151206232c51381b90cda19ac31186410c7e20ba619c7930172059454086a51866247c46b8c07980e137a619c7930172059454086a50cea31fc618c7010dee29fa613c5c30f2602e40b28a810d4a29cc244849b14ee2fa43cc894712a22f2440d84650372289c4658cd31ae629625f4ca7306da0d9c4658a5897af05943ca87b90ffd2e8e35f869a96df04e46f24b2f86ee380a465c48909361e5e53b86ab81be334a293ca75043313246da41bd8d4a0ddc16f82b3144e03dc5f58a750b86086464941658f2602e40b287f514e505963c980b90ea605940de88cb0d56149c3248b5714f629e416187ed150a395c3cb8a75165e35ba3e2c2c9045d149e293879301721fb454286ab119606f40b287531cae29d43e2822f05920b0c3f487970f6229c453d8f57165f170c68547c58f2602e43a987c50fda2a1435588cb037a059411481db03b2003c3cb84d1119a25747ab8ce314e123365dd8b2f0f311f1605c87930a4e29043f68a850d56232c0de816514fa1d4c0428b35045e29c40ec8e5714ea1e5c1718f5714b2257448d8bbb188a341453b8a2701be1f123cbc70117d23712293c79301721fb454286ab119606f40b28a7d0ea626dc4f9897b0d8a08845b78b3514e20f7c5d181010b6616b425e84c9119a16d453a8a590f321e5c4a3894f144e2e8429387bf091e1c046e288630f5a3a125d1ce4f0d312dbe46582250d8a302c02d46ab81721e4c0b28a7d0ea61a8c3558bd514e92d5e3298dbe938b0f245b686530ca22c0a465c7930172232c52c81bd02ca29f43a98e5704ee1a6c3508a7514821a8c26781ef14f6170c3cc894717920c446ea8a711a560fbc4608a84919702e446587930ea606f40b28a7b132302e43c986a1132229e405c879314fa13247278a7505ee1aac2e18799128e2e844608d95150a37146b749918f5e1a846d48e4e919706f43c980b90ea6233434f86a30d8629d4465863d0c9229ec53c85c30f32251c46189670c121fb4542496785f202e43c989670bd6289c09980d101ee02d2466c2f9017206f43c9816514fa132453a86ab119618f432485a90b4629ec53c85c30f32251c46188cd12ce17ac513813301a202d2466c6030c0a2d5c53b48cb81721e4c0b28a7d0d5606f43f68a850f2e289c2e48d05128e) (ReplayFast.packedGroup 6 0xacc53f86990e8a367c0c2828486db180c3068d0f14f104762da81651502149c3f78a850b0e04643ca85b3023a153c32e836d0cc61c745208dc70d661e644a38ba1124a19143b6c7450eba29fc38288130dce180c30684ff0bf629e238ec2211c7d198e08c87ef150a04740b28a810b0e1e5401b81210e8a1d7453f870514f6177c30b84a31026121c4af84ff12521b9a32ec1071b3e004c090c6990d421afc117411d8b6a05945408119136e27cc4bd812101f604742e98d9f14f629d434c86a10c2e1ac435f822f025e072c6d78a591bae1e644a38b811742162c30f8e5b1afa388c4be46459cfe177a293c09b14f505a605c879314f5026e3c980b902d229d404d86cb17aa02e43c9816914ea132408c87671726194c1b6874501361b2c1598a7f14e605945408b63044224545dc80fb144e0d9c2938a7d1f3e251c5e289fc8a4f1e4c05c811909922ee407581651502149c36582b314fe271453b85b9094633dc2438a5909fe28443738923109d149e36582b314fe1324380870314fa39fc5b1876713f21a1c5ab8221094624541b6c1010b650ace3ae8bd481371e4c05c811902d229d44e28a770b7213240b28a8114e62904359837705be1e644a68d0106da29f4293822f03b20acc38087130e062a1453f87a501350ace3c980b902ca2a0452086b314e604640b48a75138a29dc2dc83770f32253444282df099234041b68a7d0a4e0844122803d16ae251c5e287951a3a1de433a856d0e8a122419184f5084a174c1598a268a4f1e4c05c816515021acc2dc83770f32253468082df00be29fc38182330ef10db62648e7f0d7a1d1434e8779045e1c040e9868884331afc0fc8b4e82d302e43c9821914fa170c0b28a810af604643ca816906da1ffa21ac48919ed0db62688b930ca6133c25e8a810d62134c53987950f4a1e446958a71086a16b42938323084a0db43cc8947129a25445e488d51036137c24486450d7e29046f78a5905f20bdc72746458d361a2c09781e10406318452c436d94e60db41bb836714b229042e782030d7e2d3a293c4cf097a1ac42698a730e8a1a44293894d0f320db41bb836714b229042e78203169d149e68088d50eee302426f44358ca62a04539879501f6068c080836700960c8c72787990e8a1a5c34882f703ae25341d482571a023c5452041698b862a042bd86b114e626dc4f9897b0f2a10d45c981850ca616cc07580fb033a068c5138367064606e43cc87450eba25344a78a7f1a022f0440a85770efe1ddc088866d0cd60b7416c870502d2180c4138a8517362c2c31f8a78886b1d9c32883230d421a642d98b850d7e1ec4203c12f0f21086605c879314e604640b28a8104320d4c1b6837706ce2fa452c8a41080e180c1d88a7710fe18145428a790f4a19242fe85f9086a16cc07d8b03015e367c28a86a10442245221ac4d1099e2e4c62a8da91229101e05c87931482170c0b28a810d6238bc5428407123a0eec53b44078b861e4c05c8165150215ec35889f312f623c45c08b3111aa243433a84e90cda1c5438b818c8777173c35580df0b3614f44b98007051b07fc19842198b861e4c05c8165150215ec3588a7302321e644a6894f1a022f0440a82190912126c24c8a77051a32f4336863d0372289c2e783878b5616b426880fb16050a362bd8603051a324c16e82d90c0626dc4f9897b0b32167c2e780b7144e06e4088866b03263d34417881118b624243058644851b1c043898703150a29fc3d2875d0dee1f5c38e8d9484331e4c05c816515021ac453985c30f32254440d894f102a253446a8947178a19bc2bd84d3023227cc4bd87950cea31fc26f84e90e021c4c38a871714fe12f454287ad0eba017c34c8b570dbe1fa41188425031a1194768866c831b06dc0dc8ebe82331e4c05c816515021e543b4828d11be29e408c8225174629f4352821914ea06345398a7b0af6170c191863d070e1e644a6894f11aa2054332866b0c0618140dc8a77144e173c2cc8489180d0e1e2e1857b14e60db41b38be914b20e1c48786650c06181453b83b18b9e36c21c3c6a51236215c63f84df176a29fa191c8c90fd106363c980b914f602e408c82250f261da435084bd02ca2a045d18a7d0fde2a1438982e5043229d4352828d11be29e43048d6f0af6170c1918b2b12ba1e640f0885706a6139c01e825082bb224c17041198f2602e43b48165150229ec0ae8a730fde2a1408c87130e0a29f453f8e7f0f5a149c53a411981721e4c3b4828d11be29e453d815d14e61fbc542860902ca2a0408c8a410d660aa44db89f31ade257c4ab89611a0222bc40a816b0bd232f40c684ff14ea29fc26487ad00be0b0c37f416b832a3d340b5418d81721e4c3b4828d11be29e453d815d14e61fbc542860902320aa44db89f30bd217ac281818d02d701dc45b843482bb1e4c05c81651502290416f837708b629ec3598769051a237c53c87950ffe1e943f4863d02ba29fc0b587010fa20eec53a84c900be0b0c60186ff090613fc7588a770b7218143cc85e9115e25120b5c7a50ed21bdc37a802705861a6c35084c9185e1b7c2998e7d1b2a2d446a3415d8f2602e43b4828d0f4a1fa431e81651502290416f837714f61acc46f8a79055226dc4f9897b02ba29f473f8a750af6170c1dd87990e0e1c244a6894f1a02205478a8cbd0cd6)) (q (ReplayFast.packedGroup 6 0xafc25c85f104e5198e4c88b288be317c43f38caa8bff1e446d482f900fd09ce15f87b3119212e43c885fb0bfe164c66b85ad034602c413980368bf71ecc00a851b0bf517fe6108b210cc50afe3f182be89df0bdc17c844a857f12e415f8015090613bc3d7860082ff05fc0c0832e88b30dfc57a42bf97860afc22c40b9881a02e222cc7af0972335c31384710d061aec3c887ff088e11bc23582a703ba0a0215fc4b908e22f0c2ff868319ae189c31487f50f5e13b422c8089058a0afc69782a70c02106c67c81548bff1ebc22a85fe978711c425c86bd18411db6179876c8f2f0e0457a45ff8bfe1e5c3c84b538ad20042139c7b304e636340074b2f87ca2ca66678891076526461f283df14b922de6ec8da5155120465488bab154511c640881a7097211c42c9853d1dca191c03c85af16060b3445b4915881a0caa45bcee50d41204625c853d1dca11c42c985aa8f2f0bf417f80828bff13b4697800d0bf713bc30044ed810e067c697860088e312e45a984ed08e2069c4a782c9059a1a82238c4b90a7a13b423884ba89df05d40cf815489731e5c59787b3097213bc46485fb095224542ff8bc3010626422ffc7b30bfa0f1468445fb89de1af42fd81a7165e1ecc27788c9177632ac2b489908bf72cbc27784b90bf61af45dd4527880a0cba277c527122a12e459488b7165e1e5c2ff84ef09422f0c22545ff8f663b2c40885fe965312e459787b30f2e047459985f91d9613bc469c03b006e16c22fdc7b30bf620461e386fc897312e43cb8915165e1ecc464881111a6264635d816a90231ecc46485fd102205540328c470fc23562408c7b31b1e003225cc8b70f2e2cbc25c89150f6624244c8800d165215a4427881117ad264645b8797165e24545f484ef13212fa63d98ecb0bfe05540328c4897af356c37a49098bf217f4765884f102122de4848b2e89731ecc20e88b717ae12e446985f8897310743d98011097201a46244bd7859a1bd25e1c00d0ac21edc7334931952e2bac5798aef126229b25dec6e307652eee298848309652546219803d12a22bac3828aee976b0ed454b4a09941229ba5cdc2f31e4a0d3233cc67915752cbe3f18b2e97230f641da4b5181121162597c7af0f2e1e442fe85f9016634bc241808295f7393c2d74af585e60cb24fecb9114b526463238dcb160616ba4beca95068a29aa48ac0871229254601e8a97141a29b24a3c20b054d149e4a38951083a22dc4be8991129e149a4eac6c91dad26463db841d0bf125f620e88b712fa1edc2fc497d8c8e05ae006816a92f725ec5418355155125ee57a8afa92a3251c3d7895092cf0bcc60a4951883a22dc4b38b1b12a1259e20e85fe92a3004400689d50971253e3238010909f02ac427494785920b3427686a0928b368c3df441f80ce01a420f44ed89da1204026490395460fbc53347978f2e2454481800e922b069c0cf85fd0bf61ecc69749098f662322465cda311962b9a481c7af11921e5c3d78d2f0fc617e2466c45108a6003a465caed0e062bc2464c2cd058a1bda45bc1a7033e17ea44bc45708aa003a427c17102a920de2af856318f51e5e3d7864d0bf2157c2b18796902313bc2cd47978f5e076e35081db0f211e4e22287fe8edb10341be83288cc713b42d545278d8e0132238c4ef0b5510ce01e8af288433e3c51a436d807a29b20b5c03d195905a60338069084105960988d97006904763d98f42823310c42198b0a8173080c1c88330807b02e43c9803c813707dc41b403d936e27cc08c81651502047401e8a77079229d43588169030a0db45428a7b0b86026c2bd845b089206f453f870508e21ec43d78a7114f235bc304895d12be255c4b08bbb1a02207440a879919261ddc332866d06a60b44158874702d606ac23b807707ae225c1da83b30272098c4c3837b05c111c60b28a8106da2a1408c811d02d229ec04d8449037a29fc382803d14ee0f2453a852708e21fa46b78813126e1d1453c8603124a1b9c27f8e8c837b1d740de465d85ea338a322c4ff1af1149e0b481651502046408e803d14ee0f2453a895f1a0229ec238c6b1013615ec2248d6d0eed05a60b28a810232047401e8a77172613440b4809b0fde2a142d985ab0b9e197453e87130b0a153c6ca8a7f08e225746908d6f0c0629e43d78b2888e305945408119023a00f453b8b9309a205a404d87ef150a16cc2d585cf0cba29f43898c5f0b0a289c1e48a750d62246c466867706a60dcc0f0832d14b104763288653172500f608c811d09a22e4c01e84490a4d04063c882f705f200ea01ec101023a132453a85bd02ca2a04358811909a22e4c25e85870f2a0db454285270b5a11c43d687af14fe29e4382860d0f7a2574477885717763d1c3cc80b706a629d453d85df0af60704093803d09cd11c63f487450eba29ec53f86170af631c2080c101150a0db63f785268203046408e84d1172603ec5138101099e169c225819d01d6132453a85bd02ca2a04358879506da346c53e84711786163452088eb11de0884491895d0eda2e8a238ca270b0e02dc0638a5905ee07f410c8daf065e11c41d5411d8b56059454085270fde2a1408e8a7d0cc619142d946638ba629ec43f8a748c8b059454085270fde2a1408e8a7d0e261a942da89b713e625ec2a7836d1a361ef453a895d177629ec3cc8dc70d96) (q (ReplayFast.packedGroup 6 0x3246464df5819216326e1c4831b85198e1838662990317147c9418d812206322e4c6b70b91103e2078c809a571edc6954ccb8f6e332a283c7690a0d0eee1cb83ba98db1ebc6364c2385fe37d243ccbf310f1213e17f8c2282df213c0b74dc38902370a693c36b1c79322e1ae8c8a96cf1ec4693418d803a06322e4c5c916cd05967558164990301946404dd98c9a37626d7c7b71b5d343e0348d0e8433005c10c4a118b7628427bec01718a131b63248c6c9d7f1ecc75f49838eca260a72fc2e71cbd2c863da8b2096371ebc58d45fb8bf6047237dc7ad0df521e61528878993b150464e4c778f4e31da095c5cf0255262611689889e77116c79d4bf78f6e2fda685c7b51a1509ee3da827a92f70c1c4bd496786fa259a3ddc4830f752fce1528bf29ef3024404984689eef1c943444f738362199a3a8c71f0ea13d8e0eb83049ebf2a845528f4915353d3e5448f498e062692469c5ad0f661c7c3c886890162075c4694ce583fa33927a1c53d0d0d3d062bd8ea49e773c841af8a249e5b22244a04f29980e018c37e4f2396a21fa278eca2b084e289a68cc5fd0c0214cc28f8f1d1a313c861aa835914553b464b1881b166d10867c78a28883f1084533417181ca0cac196841f1da10396055817101c93c7600a8ee50c013c6e1f98676893f2bc416f8adf147a127c7a4896e9e2b31842734f0f86ae2782786c5410e8535ce77f82f901b235cc66b4f0b82ea340a400c2f710013c1e61389bc91c300344704f0383a600e265accb518f93bee00a81069deb0d5c5364c678bf2319c3004e4d884e393249ac92312693bb62238449195926a61ef8f57084e26a2772c5630a3d116610184589dc3189c5c64ed395b62b145538a6b142228e25a8c08716a13b46150817382e601aa763c5670ac6121c0414c6f8f5e159c6374ebf8a32263275cc9991d093ade28c89c89023204475ac7bd0f822dac38983df154d3ace1c881f7066124561c88914921324245c64ea78a8217e274ec7af08a6332c03f4e8b8a661802744c74f0e3e3a12743c5fd0b3e067c4274b8d971a17f2742c8c90dee018c3464dd98f5e14647428dd91639144e28c85129d0b1c843a84e7987be2e844568f5707661c0473c4b8d909e167a470c00f002223820aac15500222e3273ecaa31eae2a424c1c4511306020273bc0f7006d39d65508bab151d171e5c08e188b83171c2e08abe8a2726342894e6f9912335a0bcc17702f20caa6b3cd6709dd39ae5148a2b175628f2733c5d91b6109be13783cc9ccb00447864e5f872207fc1284e55812a02443364b0993d22c247854e498106147a289c7b30a2539060a88f191b69260e180898299970c0c665451399ae144a708c2f5080a3842718c0910126119a711c0070fad38463d983cf079a052c13a806a9bf31ecc47f851285b70b6c7a743f9852e0fe26f2c1ef1e21361e0348d8686f30ddc1bc8a229bc32ba456c8df90eed377e06d83309bb305d43004dc79b6a335c7634dc594c20d6c53b4dbf87ca0eca6dec37106f628926ddc57b1dc110e617d84389b6b335c2fe4db395762ab430b8ab097ef0c0c78d4b3385ea054c5fb8b329a5717f42fc814b0a1e01aa665c15316663c641e7860119ae0604299863a857f25a415f8206995b00346564cab85f634aa3a8c5190ea232aa5b9c5150021170e0348b728b7b170c2dc85bc97ef1804299840519960f4c162827e857f0a841e8427384e619240de87af0fd22f0c3b3869118262fdc6368daf057e16aa6d7c01102a218026c7caa907de29b2093c035024d363655f857b155935de44e83409ae707fc1964d0f8a4e0bd414b8d0e9ad7294c5788ae3152a29ac51c81ef06de00aa6b2c3fd07a1192e1ca83288c8f191c32580108b872ab42e18abe9ab729840f78a489aab29a45618aa515b2284451b4d0f880a0f322dec5bd15612be657c836106ca29121dfc3bf0f21342e1808d6a84f70c0413d4159836e0562682c15107a9337e2b285690d41333e114800e967f1c1459f8d76897312e452b4cbd87de35da13dc27b07a932ee17a8948996f07bc0154cb5961219d264bc7f5155132163e0899114b630ec5434c7f9322310c52d4c7b8f821ef469f8705152a2eac5534c798e0a1de2632c0af006d303e6078a6a98c3235c49f4c4b95322a3c30b8a8a989306742d94c45945e29246fd8a9c98870fbc5434bf797ee09cc32481bc97ef09cc3d7864917ed049e1d381269867378450548759a061e420f9c87503e530c65538427150130266048a76984f02a401b4c09884e2a72603c6f5058e1bf21b9c35b06e6289a37dc7650df5300e3b482250d412fde3f48bc30bf12fa60ff832897af25ec1b64bc38ac634ba5adc3e5076d2d4e6798d58929f2b7451d85bb158d13b676584b50a7a17e225cc1ef14dd0556006815488e32d6c532427384e61aec2384273897209cc3db8b5309da120c3db894f07892d4e24187b70dfa232458383c70c02069c5a9494f88a2253a594ca7d06b6299a590c2750df90f1630083c5129113b60d384ec8fcf1e441818301089512e625c8bc30c4e09cc21f87e716421b3c3ff4b2184e6113c3db84b9057e2f0c22987e7095e00d421f8629038e165c29e86830a4e0e9c09886490f2216142d647e789720afc29e8ee50c9216aa293c2f50a4d17c653f870515010afe2c98b2084e7) (ReplayFast.packedGroup 6 0x1e4e01e8ab915ba2bbc7cb8af282ab1ebc19e8e7d0fd21e4c76b812f02aa340c7d386a08cff005c0eb8ee50a6a1a32139c67f04e5400e2fc8089010a34bc5c64ed78f5e021c0cf8457175e180400b84851dad40063a28ffd807a200a73ecc131a7f111c3ff494591962e844928ffd128a34fc5a18e7c9ffb2bc45768d7915cd3fc63d78e870fd13f9668b8f3e9e832a6c53a8f3f148d35967a08a6c880700f42014b0f961e004215fc7af0f220bd4046833d0952004422981510ffe0afc6b2829b0d193f16671830100513c3e5328a6b1926297a4bcc4a9011a25e43c84e418f5e3f242fc440395722bac5728af314aa1b7469086af0806257266dc08302a618042ab855f0d3e08bc174878d054a3f125a9c7af1fbe0ccc10d844f05f61d9c720805a92fb02343438fbf0f223274695897986063f32415c1c119b5200e4658ab915ba2bbc5728af30d4e3e5a36ecaeb15ca1c2c5794647844a2e8a28dc03d155113be01e8aee8807246c33b803d03de29b219ec33d068719241e4433d8fe61ebc32485cd16aa34e426884cf0fd61fc428d851f0eba36540de84ef01620cf42128d4f068601e47e78b5302ee041c41586bb0f3a242438080350262180c05b840315e22aac5428fab1fe1100e2018aa715023eac4be44038d46100c5438a731c3a29147878a5c8807200c7d58c571ffa100c52d8a3f0af639e47f2451f98ce147c5d7806716c9146e3248d39099e13442e687af011a144c4a9844a8a2736543ae87af011a1b74181851312f2191c28d4fff844a1a7a7fecc5714c93fee0db84648807315c52f429785ea149c201829707a53fe63538c9a9fef1ebc3f4819f175e1804242869893ab02143d787e9033e2ebc3008017090a27527fac7671e453fce3cd8fce98af0fbc62b49478502251a41bcb7b16e620dc7244ff19556295c5738a9914de0b7c0f783d91a953fbe22a87e89fdb0da45114cc9950229ac326c3ef1995144e3d7864d0ec6144a0bbc1c702ee332262bcc570035200e53d8a7514b229f4520857b0e263c4c4014e6f8d5238ba57ec5db1b62037c1cd8e6f0bb60e6c57e82730f453fa64ae8963113a206c7f484709fd73b2c37f4fe987de0c425d3c761174d3ade3d9875f1d6d3f9e5a78e07040e01a42594fe1844e0e345008d569fa72a2454a86b5148525b64b689bc9fa31c0434388ca9f5f1d8437f464f8f6e3f4432784530fe606f43f5808d07ab0544229864f010a1edc1ea82f50bfa3f4c2e18fae9fa31fc43248fd099032aac52b8abb15be320451e4fdd87362ff2316c301001e23343b4862c9fa31edc7ef8fd11fba02347f04fe5926e34727f1c179038d3f8636386bb1fa21edc7ef8fe10022399403e893d11c2239c00c87450eba3d2447b4fe18f6e020c58787eb14313f463db8fdf0026054c7ba800d0c02146428687eb1fa13f7e2288c129fbb3f74007876709a21a6224fcaab14ae127c55d4fdd8f6e3f347ed8fcf182600427edc767099a1a626c8c8ff1b213f66042807f06060f527ebcc29001d12ee29e84ba9f2f15ec5f745658aca15a434c43d59f2e0f52160c00d1f990af616082bd0d350b1e16182c70d353eb67d68ae6987330e45604fd584ea1c8c37b49538f6e054c4a98f749fa736442fe4fd18b8618ec13f818117ed3a2e1d08bfc92a73a2c4a94fcf9f9601e459e869a9f9b00e401d869c9efb1edc2fc85fd02a23f2c242803a961f13345874d058112021c5b985f89727130c7be462d8f6e1a6c11481d91a0a3362315c62b081623fc31687b70f8e09d45c94b3b8f6e1e446fc8b3b0e5a1f5a4d2ca7714f629d44d28a7c9f971a744fc86989f93158c2af86989f8f1a6c2b3869c9f073cec7c14fc585362fda7d1cf991f453f0e025825a9f833efc343853500d53efe34582a30d0d332e1aa8c5884f73efc0a88ccb04f601fa7dfc085010e146a509c3a31b2d275e03380650e85265e4cb89d7142620c27dec99313a6283c4184fbb8a821cfa7dcc7b7010e02140a8807f1b5e09fc2998d649e6717447994fa181fa0e3c7d08dfe9ad3112c0838d689f6f3edc55685bb14593ede2db85c5145d14de27d84f90a6e160a7dac3a317fd3ece54e8a2f06be29da7d8cad715b62ac47548ad89f5f09fc1e84baf8c022ebc2fe4fad95da29bc5558af1049e295a7d5c35506ba28fa7afcaa71ebe2a8a7d4ca7d14fe1c0c5404fa78abe18027d2c2010d113e8e15284229f4301e41a64f9f8b5204a25c9cb9316413aae1d08eaa9f3b3d4c4b74f9b81fe2eb27ccc06700ca1cfa691c065040a2372655c2f5080a33ac195820501b601aa5c9c5f707a1016e02d801116062e4c6558d229f2f3c6413f4f9387de37ea7c8c42d05b2119a74ec57b13b21dfa4c1c81f18b6010c0f5824691571fc456d41b5836a199a3bcc2d90ef1177622985dc8dbb260c1818153115517760a8827b010a193c28d8e9c856f177436e82b68a37146c6d749838f6e1d9413c89831f1b146c37f4f8b8f6e193445985190ec62c6c30085c31e1a0f1c37c4f878b863c32111c38b044530e65518c3914693dde3928f7700c6356249ec00d002224f27c2c7eb1531239e0068011001e239a7c1c36b144d24f6007893c9bcf0d540c8831303d2379a7c0c71f11913dfe1ec8c391baa288a182c015002e0c1229dc53b0b0515262a985490ef938f62158b90991b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d345bb4b3b8686177a139c27315c92c6e0ec822e8c5706f43ae845700f909ce3928e8504e63dda13dcb1b195a114c315405b8666113c459827b00b52c6e3b18b1a8c5718ac59d4b1b8a322c6c6fc87d104ea1be25b2cabb1e922b9a588ccdd0fd123167ad88c4926b1c0c3a4826717ca24d45a440c5818a16324accf5b172924f66ed8b8b0e190b5e3a482d691c73ce411388f711c62d3247bc2271745239e549842714fd1ac635886b3148d0066006801891c3063427444bb8602020c01d87af1a0a12ec58745f791922bbc2fb8ae2919336ac7778a548d4b1a946818ab88eb73ea44d244ed9572126c57242c5957e2c4456b4019927a3994008800f11ce238447b8f49003105be324803b0f5e05bc3278c130ed20b143f887eb09da18a446486ff0d761e6c7c385350e8616b42fe806516c913b60b7864900761ebc04287690c9e304c1648b7b0112147c7f985ac874f2bc44d48a80859b2f44547416f8c921ebc0b78447182505be01e8aa9007605bc5638add15e6185c3d78649074e114454b8bab12ae20741ef82cd09da10941da813318921ebc22882c9059a02140448b7b175d0e9e3f4875b0ffd05be3f786490f5e05bc3b48fee82df1ebc0b7876511be0e9c39288c8874f19243f6803d15ba2bbc0b78ae500761d9446f82c90f5e2b1c314805f11921a8c25e84c90e022ae424d8959163d05be01e8c550c921fb456e8c73010a022401d87af18261da463382c90d422dec5d1851f175e04041d380350b5a05bc2ef4c7395de2b94575803b158e021404487af18261da463382c915722dec754851f123e2ddc46b84bd163d319e04280890f5e304c3b484c905922ddc5bd851e98ab19243d78fde989318a43c388c897a32b7c53d8ad915422b5c38589a897872a2c5478a91163e2a224e0ca8f14f6109c55046a58d4a270257bc8ff1a550d861b08af68aef15dc74e4b959c62276441383db08c52e361ed882696f70054350848516f52dce35d8fca849b0f7c1264b538d922e9a4bec4950d520024788495195ba2ae457986dd093632d45754947807a2a5a484c38f17f9234e3f58aec87e70fcc64948b787060bcc6d048759d76119a41bc6cb1ffd1e4e56c8ad714ca3b8c52646ad9b1a2b1233fcfb1157d18a604280891f9e06f2313c177025111be23786008c4b27bc76e89ea8bef1ab452945dd8e2629aa2c9ca8f145231cc543458197e632c2289c7af1d25143e043851916f513b669f87e886e70dcc5e88a2486871af47df403b868600ea237c55f090a2eba137c45104dd0cf6261848685d3351c3eb42bf8bba32b2140c2e903fe096a0fdc1fb0d11088e4ce806b0fae0a843444155872e323a095c455044500ee3d78649007606f428985fb02aa04ac14086b91d12164c469412b807605543fa8dd90c921fb40de85130bf61d7419e87af09da0afc301862919ae189439085811ab238e44648295033601f43c68cf908ae066436283a7025622dc01e8ae515e6295454b8cb714d90afe0de87af1d0d055601d85130c9205546b98281837a1ebc58e85fd1d0e067c1398fce82ab00ec32481bd0a2617ec3d784ed1d7d00ee324803b02aa1d4c35c88df181625447e74155807619243d781550ece1da414082bf19ae189c2378b2b1f7e319c2c985ac88df00ec0aa87670ed20a043d78649057e189c19e8cd70c061d1435182730d2231b42d985f71c963464102868d0e021e4a201c9350eed0afe3c885f90bfa2f0c33f80b3171a393c62442818f5e1e44324808d06060bd4727819b0b6612a46d7850f002203ec4be8dc70d7e2dcc31382be82ab1ebc01d87910c920cf446f8281080618a4312862702aa39f43ff86bf174608842248dcb0d31100e46f87af0c9217e42fe90031d0e067c03e82731f910a06324833d16ce189c5b9403b8c9200ec3a988df050202144a886c51dad0a06140803b0ea6100c31287f508de18b632487af011213447fa880b106d11be46f80790c5219243d786a1099e21d45d7440380760a043a988df0c921ebc2fc8ecb1d0d0a0601d8753067a1fb432487af1fbe2d4c59a807d09a216cc2d585cf15fe153c62f81070bfa36d400986030c4a336c14b86c5080500ee01d8627067a0a04301900080770a0423786490f5e17e42fe8ecb171a31540ce8b950b5a133c01d85cf1dca01a43c882f71b8d0a0623782810c921ebc46f89510c5a3f6c2768e871dc2251c66b462d8c92254419e87af00fa39f4313900288df0a04324833d08de1d143b389530c5a180c3138ffc8c5b1ebc2fe8f7d02a218b2237c6490f5e3f7c19e8b3516ce33643138e4085031a8c19e89090c06189c4658fa705021d143c942818c4e0cf43d786491cfa1ce466b860311be1ffc224846b08de01f426881db05013e9e19e89090c4e1924301900116cd242632487af0bf217f47658b731f4e1a4462489089f4f19247f84b738f5e19242fe85f9067a3f7c7ba815116e6066c7e2800f0ece2d9a75fc1bd0f5e3a1c6b9c7af0eba06f419e8cd70c4e3afc73e87ff089201f2595cfc91a5e1a1c7cc8fc093831ac45594951810e3fda4a3c7af0fd2109419e87391cfa1ffc224846b08da11bc66c8951128e3f245bd4947802627044a349519f922542140c281054e078401e8ab915de2b945958af292a318045bd81331ae625427cbc03d15722bbc681c6a715c9) (ReplayFast.packedGroup 6 0x2a1c5398a5d1e4200aa0a7c14f030a066c7ab8e791fd222e47c1847083372a3c2108a5a830b2a2c7d9802b14c1053e5648adf14122a6203ec4c700f902be02d87af0c9200ec00c875d0fe606f43f880e50c9e05bc0578f2b170a17f42d6814f0f361a6a0a7c5c31f0e1dd46ac40af8f5e18ac28c88171d4e3ada00cc7af0c92016c01d87f101ca193c00c86bb16561e442fc8601015e3c2a0a4cd7712b905165648a8b14ee2b14524811187be16447a987c280fb00ec35d8fdb1f8e01f45a785131e0502be01d805b01ca006435d8b2b0c921ebc2fc86010b863eec0a28f4300d501f601d864f0f5e1fcc7fa401980b6192400c8b7b00fa213c072803b00b6192400c807d0ea6232c3a28b130fe6193c3d780af0076016c324801900fa1d4c07288cb16261d140a787af0fe6193c08888cd1ebe0524213813308de18045bb85ab09fe03ac07d85b50f36251434e88a504220cec1af8a3d145a28d468d8a3882933d7c0a482cc815f180c62585fd1d1a04cc27f82cd015e05247af414f934a2a020a5c42706aa0cea0a4c8cb074e232c3ad89a916ca2bb2088cac9158a2b043568111155901f63d787e908ae021c4ea8ff6803300ec02d864f02de00643f987e118ce01f2088c6a717dd006602d803b02de19243d787e90fe21d143b38019001a004400786c71f9903963f5805a815f2b0c5628ac10d5a2ab435384031af1016e32480e5015e05bc01e805b029232b40888b77034606f20a4c03b0f5e1d8c28c8ba9163a143c0a4863b1d4e1bd2088c0af007a2b7401d8ac701ca2bcc30b805b152e19243d781bd0eba134426484251dda2ae455487ff0b6e2eac1ef895d12ae23bc40e83b304ba1bdc38f891d15c902be088805b029631b4286864918de237c043816f0f5e18b422280af03b60482057c03b007a2b1c0728add15e62bac3d786490222016c0a58c6d0a1a021c31687f515de3b0c4b0881512be24a44ae88ef12361c1463788df088a145427f85ab0b6a2ddc21285450c2e2a5c50d89df133e2b9462a8d7918ea174c3768749013e02bc51d826904c617f431d815b0c2a06bc33686670ede15e40c78f11196a28344be81f282971344088c64902de00f46568b7b11be1d1401d8ac701ca016c3d7811118da13fc5758add15e62c443fa8aef1d861c145a041118c9205bc01e8cad16f6237c3a28aeb15ba00ec56380e515e6185c02d87af16221fd434b86910992133c5778ab91006147c5d78ec30e0a15ec2d6814f12be2fbc2ef8e4f1a021ad43be8a5505a20e740fc825281cb016c07281110a321344636411181ca016c01e8add02de192465687ed15de00ec56387af037a1d740d18bf504e62ddc2d686030cde12f426485b509da2ae45c18b1e81cb016c32480e50fde305a072c03d02de19246568b7b11be039408289cd16ee354c6118e9481cb00f432487af02de32b45bd87ef1552237c3f68aef0e8a2bac02d8add0076039457287a902222ddc2d58c6d01f6153c69785df0bfa0d0c47f411196f6237c01d87af0d2213242678baf169e04040a78f6281cb2a0c0c2803b158e277c4cf87af1e922ae45e184c914762ddc63685bb06be06e4075854f09fe17f46bc860311fe249c495892d0506214c40a881b022219b47c88e3280b700ec01e8ac715ba05bc324814b04361d140728af300b6185c575819b0eb2159c57787ff16ee3b0c38280fd12ba257c51d88ef12521ba412e878507f63864536419b8c9205bc0a5803d15ba039402d819a81cb1ebc227821b00762b1c3f78aa904f6158c2b385f90c022ddc30188ff01d603f451d80e51a1e171a13dc2fb043632b40a8c9cd0899052e01e816f0c9209ec0a581510ea20afa0a8c27b02a21fd414b8759078a237a0a8c27b0c922d9c3b3819a829709ec01e816f0076054415f87630a322ea44598f8b1696052c0a983c717ee23e20a8c7af0c9205bc01e803b158e09ec5728aeb02a21fd414b8c73010e28645878b33002631d460586a312a10a5e01e816f0c9200ec3d783d51959054601d803d158e09ec5798add18fa257c494816f0c921ebc5778b6710fe1d1455c8b4309fe18040a88153195a159c63a427b807a2b740b786490f5e1fb414b808d0b821ebc046864902de00f413d803b195a254c0a88e4f11f218045bb85ab15ee34bc07d8b3a852f09ec5758ae515de1c0c6588b770dd632b407587ef155200ec56387af097628ec2a78c5f0c0217f4286860311fe0a5c2e3ca6d1422171c42846eb81d61fbc554803b158e1ebc2298b3502a203ec3a286010bfa252c51d84ff0faa29b41e88a1104ba214449286ea996309ec3d78c7389a2133c6568151175d1cce399878c98cf021c268862d0a1a31b262ac5ab16ee00ec2ef80f70d42392434c82210dbd1d463b1875116cd0f1632487af078a023428a8b3298931ae434c4bf78e422c92599c16f0c9200ec3d780831eea170c13f8b331b222fda60bc08709a218b42868c168b8313443b38120897713442d58b77010e03dc2e984bb19c516e62e08a2f0b7228ca5e8c22104ed25664ac8b0a978703ec7ac4ba397862a525bdc7af0346067c2378b76909f392c4e68b771aa6213c72748cd951e2a4c54a8f4f15210f560a883d5002e2eba0cdc64902de254c0cd88df00761ebc5888b7b02a22ebc2fe80170b863ee20cdc453119a00440cd4b7b9606)) (q (ReplayFast.packedGroup 6 0x1144007474194d628945328a5d14be1cae2bd82f08d2f05d403540d781ae01fa2efc68b0d1214fc67745b98c123ba46b741f79ab230bc37c41df837a2a9201cc2f703ee00e40ef894304a90b3e007822919e61d8416745818b5e1e142d544bb884216d418c8dac88e7166c2c08c9c887b1a243438205096201aa041c79119f2020a210c5b9129d0d0e007822f19bd0c8635e82eb8aca3f2a172c6bf191d020e25d8082851f1d7450c805e837f14d461781be8503133c243427b8d923ed2129cb391325071611081de833f10f41e640b99c9e1a8402c807881070bdc57d40818b6616b426485de80b3069c6994029872200a401c853f0a6a150477f805908220ca40fb808080b300a401c853f0a823bfc67b839100b2020c11081f7051e077c05c87390de61a6c365804b08e502e636282eb04a5020e01480390a7e14d4040c1c500fd0166014839106560ca406c81f700b201fe03f808080b30e44014832903ee0cac06c80390a7e14d40e2403987223724206842080530e4417b82f900723f3405c802900b212a429f87410686037c190819e80b300a401c80b905f20bdc7e6839119ee1ce417580590a6a150419e859f01be0c847e14059805200e405c8cf70e721d0417c82f71f9a0e441a1806b01be0a0402584c30f0500a601c80b905f20bdc7e683910ff6016467b8d5100521cf41a182a301be020a014c5350051020e39e82e704b6012c19e8fc90032148202cc391095214fc6a8873d06860a8c06f819e80731e3c01c87ef0d961afc29f84b50d8a1ce45b88bb300b21a4c06f804b1cbd00e636582f905ee1e3c01c80690a6a15042cf80df0642012c014827b090e17fc040c0830102003a13dc6bf0d8a1ce41c886950d2209441728b8880530be417b8029038b393c24340398d7e1b1401c87ef0e7100e620686cb05f20bdc1c8805901c2037c035804b05ce397c11286950072121c28b800f089206f40e284768173016419082f701c21f1c06f80d907223f340cf80b900d60b9c12d804b09860cf40dfc6f10d31067e29f84a100d6012c60640b9974e01a429a8b89090e0cf434b804b04ad01665a08ba700b232441c88c89017224543a1874d171101665a0839119121e9c39287c700b21cac4b98c1506623acc13d82f90052018c2cf84a109023fac34e875f049227e40df8183033e11da5a0c7ef0d7e1b141c88c891e1a1d0c29f859e96772b1c3068ad2965b132460189c496231b14117407b96661a8c5ed869b16222cec522844517321fcc03d86b1165a03fc0734b3b96661a8c34c8b110d6a1acc59d8ab915522cb407384c71dda03fc5cc4b3b8fe62a6c59680e708ae3e6a599c6a317b62f5460c4b1d959a1aa45254b118d46141a587c6510ca6132441b800e96070e046ff4afd8ea6395a57bc1d3045d28663ba86fe941322bc4ab4a01872e1b54101815519ca1a2c17c84a31f9927563d6801913aa1bdc37a8c4700d230ba4eac7ad00321c9c3948c2f188e1bfa4dec6530ca2003a4d2c6d31e723f844c8c2ff05fa393a4bec57b0c122fba4b6c6b5110a235461f8d8509c9254e22b800e92a30c1c1ec831118723dfc6ad494b8a7e16624a2c49b145924b62cc859b0a7e18da493c7ab19f9247635d868691ff173426486c7079223e66e7853691bf0fe419448b18e2635ba225c8b11c8638aa178c1b90b8a19b2160c29f05e105ae3e387d68023181470f400f82d60036006879b05810036008800d001e112a160c00f00220b02466cbc517923262052c0a50bd522ce3638ca6909f16741e8c53d1a690f2e1e8878f0795205e29b855d09f5200e1798c8e8f5f14642c540f781f603dc7eb80368f532a6c52f8587145a00643f58aaf157636cc4c08bdd18751e162d481a51f951dbe2b28fcb034a16ba3adc2f3072a3c245cc80a9845602a225dc2f305ee161472784ba8ea317341cd829701be17e409681310ff23d12375c39b05e632e46ff81991fc51926565887f15a9153e364854e8c77320c6e6462d9bda313c34e423b97d6395c07d823a8c570e346cb46018952167c5f9868c8bfb006450340038006028c6b885eb0a9614222fdcd350b3a12c431c4161836e058423445f98bb60a5c57e86ab1b6214f431c45c79bda133c73f86bb12d6074c1258fe68b871eb437a45c180ca18e22c7c2670765159e1ee8b8c8a2b06e428a454f85e63f82054c9bd015225b228fcf470b1e146655d849b15cd14566fb86668a2731243aa8b728a1f0f7c3e14097812e045a286c3451886277225dc1a50b5511c61ec8e3b18c511be3018c1c88432fa403544038c5e12d21eac7151f110f1e0f786a90e2639720dac60b03690f165108ad515be181456443a79f6e2ac42df8a32873b19442d54343881a0a3403542d58f1e355c1138a00859b0b542148ecc857f1af4343429781c20e6c2ed8ccd026109ee17a832b19d60384151806a84e70fbc16f8f6108c507ce22d83071909076e538852914b1066e54b834514d902c62d585af0ca2194c058803716061d944f6418589da2b1a0b7c35f1475053e102868881cb1afc78b40af9f321a2203ec7050e1a25f433a405b948a0dec515403b9322296a00cc03b0f5e19240b7805b0c9e039400c81bd0eba10942fd87f3015e1aec6f68d8100fa18ac7958b85162625ac08085fd0b5a12cc0f086030baa1a1c380814f1556) (q (ReplayFast.packedGroup 6 0x4e4376826304ce05b42a986e682db306c58585b5100a209c2d58491097a11fa03dc7a515e61eb4575801915a6267c4ef8aef1436140428185e702da2d6c1a383b914da01ec5418431076f0edc1f383e880f71f6403d43e988260fa41db416d8bce140c282826304ce2c2c4148413100a24141f480bf0c863d1c32c816c97f30064569864115b9163e0148f168aab140c2aa41199012201441981190b1d2f9e0fd80d28f9f1e3c1018cf71e2e1654258832f0f9e0a9439f462d810e18b45d84b03834a1d5a4d8c0370283050405a49598f622a5a04bc0970b19254656f857b15e124d67b5872b1499057e00f815e91cb1b6c7f440b1803202c2405c45b12a109ce1b4827288e30d5423848018d5224d22e1cb7b1e0d132e3ae8be685ff05347ec42fd85e62c0a0abc75d0b85041e47280d985fa041a03fc0d900fd051e0a3807e8283050403f414d829a01fa081c10300fd033e067807e81a7034c03f40d181a201fa0a9c15300fd02ce059807e815b02b403f40ab815601fa083c2ff00fd027e04f807e802b00540ab40138026055a07ac013020d01e603c87db122501e617980f500f20d2c0828d13001d115e52b85c915750ef61ba83bc82f30dd44d8407988ae01e207ac0f51002021c0448179098a202c4ac4179810e03d440082f3003233340818f2500fe078410184cb122616ac3d287b11b3e3f6c2da8ded18921a8c0bc8ccb016e0cac1eb803d15a62b1c52a8aa914762bbc55c8af31e962fec5fc4ccb807a2aa454b8af307be332a666c08719fd332e5698ac715e63d747a54cc3898a174c2d84c5786be031c62b4cbf8c0a3dca65cc42712750e9e0bd8a3882933edc1d38abe8037298c56a8a79153e052400d4cb7948237ac53a4cb599c216aa658c2df195b35746494ca995be2aac0dc8a3c994f326c5f28a9a825303742ed8128828b051454e4c9d884e1e2a64ccda5145629141b18a7299232bc456d8a9514722a9c618878b15a1320e7a08a8898fb16445114c7595922af45458a2f153a1e2c55f4c739d2632fc03f4ba997522a22181cd0906030c041814be7931a0a3a38ec71d02412cf639a84b10c5e150a591c0b70c992c1601a875093db3b2c5d981970de90e161ae838482bf17ac2f4815f08fa2c8a20bc4171b4d05ee05c8a8118de0064568817b0d761b245718a53006a1fac57887f3154e2b6c1ae860913da2a5475a895d11de22743fd8dd5158a1d4453549ed8f6233f4535838583de0e120bdc7eb1f6a15fc53580b915022bc4637801915a21fcc553835515b618241f789a703c2332c05b85d514a600d40f78ae30a161a243458b4f0a7e159469a85fb02f63e640948d950eba27b473b49a797ce0c42316c4cf0b0116a63018e688a17005c267862c870b0e1461d41a78d8e142c5ea40b9871e17547068b050172269c2d440b98baa2c142688e0d034e3e8459e82fd05fe02e25efc6951e1116a672785a91aa526d630483ef18762f7c4da4c6f8d8e0be261bc60509361abc61b4bf581be3cf236dcbf5144e29641b58a728ad3176c36d42f98ad22f52106c6c9071a0b547998cbf00963bf4616829d04190bde17b82f88833133c34c432582fa0a84192841887e71ad416f870307e63b8a636c0fb0b610f1e58b83c712b9319e5108f68941328242f54c559f6e38642c58945928a28d260acc1514563fb45124c15982a0dbc1b58a44982b29741ba8a3e8b7f2a745158a9b0b7e3052627c90f12ba32146114c4b874e16342c580c70912251475c8a3480770f145318a610e8229bc01d8c4399863d2a61cca3d15be38645644c2395e22aac51e8adf0e562aea5f9cbf315b1305e5558a3d150a29bc56f8ac91c9a2a6260aca9d145629747298a9e8ecb1c144be47638ec61d9400742ef94d60bbc5334c0d8c0a26043fd8a351d5228b25f9cbf315852fde00b80151e661744260838d0b5616bc0d28d6897eb3cec7908a5c97e728dc567898114d12fa61108b6285f30bcc17c8e4f18a12f0e3648a9d1302181452e8d370aba2a8a5d7c7b50fcd104e2818412975328a42e28a8e81ff161c24d8945155e260452f40b5816a01fa01bc0ff006d2dce1cc832a8ad3174436384c9162615a42c0450b8ba21b1c26487df0f4616c47258d9f01f60e92206c2df0ed6297c35a8f0e868f0ee421584291616159c1db42ef94be3aa45304179820a03f408182f3068e08b41158989001e01fc6cf86991892370c6c3848705de142c206806b02f211da4acc07f001e039c2518ec6928b2514517416b8f4e05aa40cc8190e5524ee0dc835f16e524ae49d8b769153109c45488a71a0222ec6498c690e0e2562447c88f125515761cc820301ca096c14f855c96fb036c738455d84062df229bc5d10da232a42648e7f0aba14da5d3c4a70d192e36253806a8fa7080c072899d0fa6377a053c0eb014d2e0e176878c96f70bdc17c807e81ab035403f4b778d6a37f22f1c72b0372178c3354b739e4e1caa181c30300fd2dc67a9846896cf1a1c3448f2912d22d963dd85630ded2d2e3da808d1a12381c18184a900fd03364bc8e068143045408b80a101992d0677487bc89272014249882695f71d7c6c549938dee1bfc29a851c929f0b7c354823e8acb13442b28d389287133c0804817902e1a62225c2df0d6a3474380844a922b0e6479947fb956e34dc571478388a6) (ReplayFast.packedGroup 6 0x1d45458019151a2a3c3f887eb15320d1c54a83d105661eb43ae8a891bda341c4b5800303a618f44ea87e887a301d45458a29151e16ec54387f1152a10c45498c7b0e0a33a44b08c570912205452d8cf70e56012429b8a88868f0d1c2bf8a5a868f3e143f88a950f720f445488b6b07d22a1c1e38a43150e2a441838c6f068e2a3a1e8c3d107d30e845ff43d1860e01d45458431150e31fc1aa87c1134e25740f088ef0d161a24244870107a216d42c543d180ea10c43f8830718fe1f044b1881b12be34045458a870c9a03241aa89a7152a25fc4dd8a13148607ac16f8273151e31a42168ea30b1e069c54442af8b8e341a0f9c72b01f311fc48840758fd6179c54c84310fe62a1c07c8a5b151e07cc4b0881500ea1aec1e88a2907d21cac61e8a8880eb1fcc07c87eb153231fc2aa8a5b15220f445148a8706d610c44bf89bb151e07cc4ae896112c6227440a881b0b26364c15780751a5229c4472842f1af607c43f88a951d4636e431e83c880eb2a64548834700ea2daa2aac0f913fa0f440248a430aaa258c48b86590fee2a543f98a8707a228a42188a8f0e5623fc54443e98fe62a1c1e88a290862175c1f48a8e8cb31fcc54380f914b610c461d8a988aab03e452d83d114521fcc543836b1146155454c8c7f0621155644483d114521fcc54387f7152a3dac2aa8a888c5b0e7c5cf45f58d76175c239c4af08e511d62e68f5087a302e42b48a4301f2296c2188a7106ae0f447458a870fd62a641c28c7f1522269c0f08bbe87a31fcc5448569148603e452d8a7106ae10c45438a8f0fd62a641c28c7f134e30ec54881e112be1aec3f886891a022a547e98d1e81f303e42b482099fba2c12096c42f035a119a07cc12d072a2a1c1cc8c8706a603e453885e714522a3c0dc8a4308621dac16f88ff15123f4c5d4803f0e56243c48b88531106206c08a8839187d04b60968a43038f1734657412d93722a3c54487f1152a28a421886b50fd61fcc54c8a8705be20642e68b9d16d503e621883830fe22a542fa8489025a16544898caf173a290c54880f919421f347378a9881f30e0c2fa812d0b2a2e7454889b90fe232bc7e98a4301f228a42448a89152a0bcc0f08a8f175215ec71588d11b2a23045e28a931e222a62096c5f50b9a0e0c57a82f306560a844dc8caf173a082400b83d1096903e61c189b905e615a42ed80df1e3e00d40968297198e03e423a81c68beb17341c182f30b3a244c2fa807f045618b22facc1d17da244c3e58d9b0cb21a5424385f50a6618e238bc375187d19661c182f30c5b1f741a445e78fe22a52218ca8f003210c4546458f8d6a34722aac76b0462012447f455383a6081a295cb7b0f2111fe1ba803f110a25b46f98f6a800716dc3028c9f121e24344778ba11186000a239c4fd09f2156429d8be2886318247c243e98e562a221f3c5db0f450f5664287bd1022080c38086d30d110d1e5448a5b15322c544ae803d152e258440a885707de19bc3648075152a15ec3538d5f0e8a1a6425e8ba30ad228a400c895b05e10c5e2bd8c9b0f023d34158882e843b16dc353849b0e2e0b7410e893719250a465bd832e82cf17445db80490d8e132440b400392fe18142c687c102ce162c3de852b13ee0a4462d88db10b617a423e800310262a5403ac7f1128d000e2f585e9000604fc03a8508862b076437b42d581820c520e8c6770cea07a424941c58d520b7c6348f5b118a20bc1ea8d1c832b266421e407b81ba267434384b109522f9c035403995de1a8c03d83e702da2ae435a8a55068e097401c81d1032a07142d68ca30fca191a0e2c62d1b3e1a643238dca832b1e3c065c1f9038900e64ac87ad15d60d1c133826904c60ebc3d286a300f62bbc1f3816d15721ad452a80391262255c4ae889d12be2bcc382801915a6374c1d78a6d07ca20740c7866f0b0e0fa4065418f831e06545da40cb903a29b41f28a55075e277c50d8b0b108621cc0fa802b062e0d4c16a8a8306b2032c19a8bb487d324a42a9854b0dcd0d1e4ac87a50f5a1a8c03d8aef07ce05b455c86b514aa00e400c8ad307d20d1a01cc7cf19ee12a401c43e995de2bcc5758705075e29b4498895f12ae24a440e8b5b0bce1bb201cc78f1e2e055467b8473009612c403f822100710f9e7cb8b2d11910d1e3d28af300322b746e98346876f14a44488dbe868f2bbc351807b02da2ae435a8a550f4a2bcc3d68aeb0e0a00645698959075e277c3c7857b068e135c2e28dad11c605545418a6d1262255c4b0881d102a2d6c6df8669027604e42138431130e1d1c2aa43478cca3a944868a6d1742163c2878aa883a32bbc351807b02da2ae435a8a550f4a2bcc3d6801912b216d43e78add1ba635920b6c5cb187901ee57787a515e61eb4575870500322b4c4ac8b3b0f7a257c4ab807b15d622bc2f485030a0214142f5813d0276286c4ef899f186a24a45778af30e0a1a8c0b6880916de20cc14183e705a61d241498b4903c22b9434586890a7e1cfa0b6ca1b13be267c4578c350d4606243a286990d362f5420c8c2504222d3c0f081d080f72bbc3d28af30f5a2bac382801916761ef44ab88af103a257c494895d11de258c5638ad312b2267c4ef8a1b17f201ec13486e90dda1d242f383b680f718f4494801915a62bbc3d28af30f5a2bac382899f13be286c03d8d71027a)))) (q (q (ReplayFast.packedGroup 6 0x13440078fdf0b4602843a284190fcd113e58783c8877b02843a283a700322b4456d87eb15e218241de8a6b089e1fcc55381b9187625744b0891b102a3e3c5628b9f0b9a08e46a2821b0c7a199c6dc85c50ada2adc27e85f50912232c2728ae2889f2ba41de87450fd62bc4535801915a22b6c30483a702f6285c4cd89db15020d643f98aa70a3e33241f781b918761ec406189a70b26255c4b18425085a10bc457881b0fd231ac31e84130bd10ef6050861317da16d41798383074e2b6c3f98aa703721d143f58af100322b443048b9f0ba22b1455b844f18f625744b088ef102a162c2c6847b0cda136c26e80b715ea11640f083bd14a5113e10d844f0b4a2eb2309c3a715d22b6c3f58af100322b4430487f30c26197454a461395022a9c61883df166e22e45d088ad177a1f0a28fca81154e0d7c64844bf9bca294a23dc6050ff502863f580190fe602820d6c03f0af61824409895d12c2215c40a84e71c56378c70d8e5508f6147c25f40a18d76232c36486c70d4602845748aed15c22ad45288acf154a2b6465888b081431aec46586c90d8e1a8c0d680a109b22b7c5268ad715420f1c53244d98862295c5258a47149e291451f86091ade21fc717895f12c229242448d01102a1cac51180b919a62c8c65b44318862184426c82e30c122b341f98a628c232a7c3048aaa886310c45518aab15363b6452e443185be10c426ccae715760fcc537443185c607b66568812835b0e9c5788ab714a62b8c5688aa715b60dd40dc803f0b8a30dc6b78609158a257432c896081431aec46586c70d9200d435187470e92058456f8a4d15622b5c55080a114660a5c1e282c51cdd02863648a4d0d762b5c56589cf131e282c18386a3035a1834309861101421f9432e8430814300fc1ba895d12be246c4298d011e2219d40508d1c835b00fc1ba82df1cde348424c849b12ba257c4b1891b10a6340440d8f111a3a06cc050c1ed09b2203c4138847161606b40504161806a058452b8a4b148e293c522860910fe22c45248961052e20543958a2282c3232c01a80251346287c56a8ae715762aac61b857b0b1e2b2449c893f12820a5c4418857102a206c6408a3d1ed6308c67d865503da182c3038f010cf10096183803502c22884304861d0c36185c14b8a0713162a7c5578acd146215ec2c78375037200fc2e28939126e214c5d08025108a02820b0c03502c22a8c54f8a9b13f626fc61b88b10af62a744ae8961052e215c40a8a2b1c36384c28fc641119d058616f81610a3e0dd440c89c3155e261455988b112ba257c4b1891b1a02206c7888d1d19f625bc0d981e103da0f5c7518ca1085e32da28fca35146228b445882538af635742c7416185be00d41cd829713e225744af895712c6246c4778d01115e206c1298d1d192636345578ab31e2207840f681610a3e02dc3cb832d196e0bd41ae863b0005058616f8c931386347432b80b90bd632dc1ae8c6902c23a8a14bc39b0bb60a5c5fa423984720e0c53546698c8219a2285c6bb0a1508364d2820c8aeb1b2c61644e58cf619d40f786a31a2a294a11cc3a700062a9c56d8f8f158a06e41f783070f72285c4cd817b06a62b446488b750c121e2c1c6895d12c2258c0158c590852294c6b585cd10ae205440d81e103d602dc061896f177e167411b8239156e12242e282f109ca3b042ba8f008c0328dc56c8ab514d226843954205866208144ca859d065612a45bd4331865a180419849318eee1e0414482b1100d146e28d87f115422aac553857b00322a7c30489310e8a1d746388aa492632aac5508019153e1824553857b0d761714522803f0212134c6f684bd09ce234442b8ba1083224c417b8d9519c631ea498caab1542006454f8609189e23261808ce28c0318045bd459792e610543188973133a08142cb832f16f622ce254868c8b2f25cc1028631133a165c3464891948229d45bb8a7290e701a439a805c86432fac2e980fb064216aa42dc7b10fcd189e2ea8b9d0b5a194c4de87df0fb6341c3c885c7045202b4313484386da09561d28a5914ba3eac51f8a2514ba22cc52f803f00321fc45318a6514d606e42e282df0d6a09542e68a610c0a1d04487891710a6220c40d8115187e0cdc67d42558fe229ac532801914c62e7453387eb14de1c4c30488188403080412a483998be3bec25a859c900b05f41e547e58e263d5a0eac1d519791f3e1ba8e028f9b28fc5258a4913a2288a3e5caaf14be2ab44e88a2c8e2328c40638abc8e171b245ed446f978a2e8433a87bd091211ba32cc853102a045433380eb0c7a2d52171cab3148e2a6c1718a5e8bcf0e5c5fa45939d921f022aac1ab0cd1153e3a98b3487d31ee41f487f11b45110e2d785ab01f60baa07bc4cf09a203da220c7110e163ef21f4c03d0db906762208443001d004e1f4819d00250fa6632819d00290f4629e84b4823b18f408e400398de000a1a3c0c718cd08362a7820c80eb11fc4af40039512000c53887f1152a01d45458431151e16dc3f58a9910fe2a4435d80b90fe628a4543872b121a24445d0847f07aa290a001c0030d8e2a243f88a8f0d92290c35d8a9100ea2a2c00c8a8d186e2dac7c240038fe6000a159ccc10a6e0e7c02440038fe21fac54c8a87068e28a454a8075151610c454785bb00062a445b58d1b18ae2a240b38a5a8007) (ReplayFast.packedGroup 6 0x7840d189f30d82285c3ad82f5063e27dc2308ef30912126c501879b0b3911861eb88d111b22e8440d846113f610446b18a1e88c3024c048842708c11d6e35186c703c21b0450b86730f3a0cb2339c9ff0126023c0488095016e1d6c77984e7093619cc25e8a030d422c143a289e70ef62de408b475b816e023c04888d111b22e0442c811713ce037c77c8a028347024c0478091012a0bcc6508f0907062d7c1eb84250346034425e84e711b2206c2308d4913f51d5e250859c8d27133c350834d8b562c0c2d7423384663b7a068c6a10eae0d32031c693045608b4068800f0a2e1bd437c87b50eea018c034876c8e231aec37ec03d14350bbe38082ee8a130a2449882e11126236c4178509026a19042f6467b93be267c58646798f5a1d3c37b4663803219645d083e50f8200f46e94659803219645d085290fe2198c3898ad717a62b3232cc0190cb21ee473985cd0789198e56d8bd315a119665e48ba10d761e8c1a9852919aa2d7232bcba10bfa2f4c50546558ae618fc332461b8d0e3efc39f46138c8232fa23ec80f00ae2184404847d17991806150817d00d506760ce875a8b8f1b4417c45a596ca1bf20a0cbb1028115b61798b9316f5147e06f820481bb1e9c3fc85d5175e02342678d39182231440d2879d02ee0d0c098802701ba1f1a286c5d5173913761f28c5889b31aec0f9411583720dd408a44318b9a34e42d781a5107110362548302877b1bdc37e85630a390d2e1cc8d9682471b442578b9f0246334a18cc11b127d0bbe244891c84a7012429b41ed8fe62a820edc7eb15a907262eb831882c31c140f6411b86ea00fc35a81b90b8a15ec5e088d7102a045c715872b016e325206ac6b50d321a6c25e821103b5028634581d31c0d00963f987eb004a03545ce85b501422ffc3a28e7f00962e7c20c83bd00320f14464811b15be2aac51e8c231576243c0f988ef14ae30e42ae803a823702843a28419004a03544648003173e00641e2869b12d6074c0f08bff1cfe012c1de8c7b12ba258447788150232058438281c91fce2dec03c811a839323dc2ae88e482c300640258a9f15422a6c5158bc30819046e4b1881b12be340447283df191e094c6418a33144615ec2c74119954a2ad456c872b146d0356050802501aa1e8a080c69909a216b43f481a31f9d035605087450d32169c2ea8e9f004a2e7c20c83bd01aa00643f5811911960f1406c830102c2146c36d8c17020200ea08cc791077a1e9467187dd11960f1401d834b02c2146c36d8c17020319fc5f9850d09b2303438840d5804a02843a286990b4e3a7c20c85a30baa16d434d8b9f16f61e4408d87a519c605c405a80b701aa072400c87a519c61f741e288cb069606a428d8dcb044a16340a24025804a02843a281010232171c34d411982021fac00c8025078a046426e83bd0e8a232c0b0843108b20bbc28d867f18aa136228dcb8111de24344ae87bd184513660a48ac9145e2a746c68f3688b32c3c589443182321fac00c80250202232c0b084dd077a02843a28049074a2ccc3c984d90992174447c8b1282c30f1448f8b31171e257c3de8ad515be29bc51e8981159104063f58019004a0f1408c83bd09ba1d1c3a480a10e8a0e6408088cb02ce10c460c8b3102c2257c3de8ade820300641e284191bda25ac08081e10fb61a6c108841916f6338c0018e7f07320e0c1a9879f04a616b4075845888630e6401280190fd604641de84dd0e8e1d240b3867f18320582012c0a102321d1420c86990d3600945aa87db0ca626f43c88989044a2dec1d240258b9a02843a2841910b6000c34d82111d3e1fac00c8119077a13743a3874906a603ac19f8431184e08841d2845909ca2aac5508a9b148a103438286b5004913962728a571496291c5268a4107be182465c44e585be122c5428a790be229ec53a86090d6a2062245c2df084e0cec45388bb1b9a33ec56f44599466279c5158971135628b45138a231e3a0b7c35a88a9067510c62e680a10e8a106442d80031d3e1a6c3f58019023213741de8d350b3a180c29e8639096a3e6434481e10496094c51e8a2b144e288c382811084a710341298adf1576295c2e281f284a71c14129440d9536291435a851a84a70f7c287895d12c2258c4418815103624d464141db89ce2da461f41198fd604620eac7910f921a2208cc7451d3e0e8c01a839b09ba028420c83bd003204645558aa11536291438286b503aa10c208cc7451d3e0e8c01a839b09ba028420c83bd02322b7c55d8a6f14ae0fcc57381d59bda1a6c268862701f6333c73b41198baa0e8c3a280b909ba0d4c0508419077a1c1408c8a7b149a0b7c31d885b0005046626e83bd0e0a00641cd83a30e8a3a7c05c874706a611640018c7f03b607544ba89eb135e292c5238a41147e18242bd8cbd0cc628342c9863b12be255c3728269030e04f409c89d9103a0464245852c83ab1c1416f81d508c6345c20641db8006109c52081db04a629d226ec3bd154a006426e80b907460e6c5288a690fd62bb46db845911ce09ca26ec3bd014213744698019154a1d146db8bd50c01137651b83bd15b22a941c1839914a20b7c26e8ecd0cba239a26eca3715b200645678aa5077a1d1445c88bf174220543f58aed1b6e22c43958ae11cfe2ad226dcc3b197a36da22cc74501421a643a28b350f62)) (q (ReplayFast.packedGroup 6 0x8441a987a30b6a0144029806d00de01c402781531f7a03440f08063132e08c404780950d3a1a6c7e384bd0e8a067c27389ff13722ff44f3836f06c60dd44f789f3033a27ea0cfc093012a234442b8bc512723c443bf8a1f0fee285a0a9c0d103c2018c049808f012a054c4ff803d14361aec0cf8a17004a1ad40a68e4704820d4c10887a30d3a16d425e8f151dbd067e01e87f11435054e2e386fc829b3cb476f40d181a21bf20a1c07100de01b4029804f00a23ef476e8bd91dc503460a18a1f0fee285c03180d113de0144038805300de013c036899702a624e448d8ee3141e1aec0ea414380c603444f7805100e2014c037804f00da265c06e810d13f6282c3fe806300a201c4029806f009e01b44cb8093012a285c012877d126e2e8432b889513ee2524503410f86ae0dbc17d89f2821b0fbc1b48f651ef10376038806f00da014c02787011d9e1102068c063007a286c068832d065e0d4c1ca83d713f63de445e8d01033d034601e8a1b046202dc0a689e70092043c2da80d101ba0e543d184610d8e27fa06ec0630fe2285c0a98941103624e444188530126023c04889fb06ea04347bc8e3107ae32844f9833702860912068c03d1436018c3fb89270346285c4fb89fb02a60dd44a0881b1c62034406e41a38822192a087c03d1436018c087819f82a606563f88a1682a70144038805300de013c03689970ed600940a9410f829a279c05b808f012224e44298117021e0d4c1b1837501d60ca44f989fb08d62e620a9c093012a1df476f87010e061a8c3448a0e829b018c01e8a1b00a201c4029806f009e01b44cb8093012a0e6c5fe80df0fe227fc5018a17004a1ad43bf893912363aa450786bb0bbd03461eb84111ef227ea031c06301431fcc37e40638dfa27ec08e80a1143e024c038806f00da014c027809500a2282c3f88a1702a6018c7de87130f0224dc5d087e5116227dc65d8a0680c7054c08e8a1f0142018c3f88a17141627ec118814d13fe00d4230819f1406065414b806713ce0dd40f980d11ef238c430483df084a281c70889f6833f08c4031811d143e02840a6803513fe11843f88a17141627ec30b81f30afe279a0a6c7f10299054e05087f1142e08c435486b5141e27fc0a6cfdd04a5050e3b586a90d6a283c29b89fe8143047450f809300e201bc0368053009e025402881a3142e02847de87130d521e0408e8a1f13de068c50b805100a601b40378071009e02847de86a90e26067a050c0a1023a287c4f78063012602440a183d7007a286c0a98689029a0a6438089990d361dd41ff89fb0f7e0da45b8414382861bf40a9c1a3142e028408e8a1f00c6024c04a81530d121d143808019140e1df449b8ba11ade282a0a9c1a3142e02844f7811d143e018c04980950d121c0400c81bf0dfe1ed44fb8663126e1e0435a8e9f13fd050e0d18a1713de047450f8063012602440a6869b028627ec1f7836908d2034435986b51436171c4ff414d8142018c37986888287018c16380a10462076411781d30f6a09d421c81530ebe1bcc4fc868f029a050c5c641538d32054c4cc81470286133400741538f6a1a3c37a84810a62054c61741d383b209f43948688834702840d18e2d141d068e4f7811d143e018c77b821103a6068c4fd83ef03ed068e01e81a283ef221445e83691ef1074e0f78093011e08f41b4837113f6068e3fe8a1a814327bc031823100e201bc0368053009e01444b480a11f7a082c10781d300d20a8c0d18a170e9a07dc34f41a3823a287c0318093012a1c4c354869b0e8a1dec0cfcf13127102860f0811d143e27bc0498091014227ec1f78369179611a2050c23112d2018c0d180a11d2e285a050c9ef046225a40d1811d143e018c0498095007a286c703891d0142075c380869b1f8e1d143b086ef001a1df449b8ba10cb21efc4fb83d7033d068e34280190f5a169208ec03d0fd6286a068c0630126023c45d88bd1106340406840dd884e17e2068cedf12ee0912031c0630346286a031c11d01ba0d4c388823106ee0dec1b2837113f6279c4f989ef0822259c20782f306521f1c6a183f900c603443488c768347047406e81a313e61fe44fd837505f702e44f341a386ba1fe44fd411d81ba0144029806d00de01c402787111f7a1a8c1188093143e282c01e8a1b0d821b1c50b89ff006a1c4c6498937127e2e8440a88b1140e1ecc3de86030f2204744f783570cb227cc17d89f6823b11845bd811d18650376118803d14361b1c4ff80350346037418f84608bf332844f94461941616dc2e28a030bf2279a18fc7f9141616dc2e28a03052e279a06ec1a3046200f450d86c7006a27fc3608a1700a2014c036806f00e2013c3888fbd0d4627bc312888111062f2449c831f143e08c450585b70b8a280c4f387f9017227ec06e8dd513ed068e01e8a1b0d82285c028805300da01bc038804f0e223ef43518231034618944418939063e08ce3f58a1e834700f450d86c1142e0144029806d00de01c402787111f7a1a8c049808f012a068c1088245110624e43f58eeb143d068e01e8a1b0d8e27fc3608a170d46023c04a81a3110e220c46b893909ce12f411941a3807a286c36386c1142e0144029806d00de01c402787111f7a1a8c1188e47034611840f08673065d11865bd879b0d250c7e04980951dd5068e35186c713fe) (q (ReplayFast.packedGroup 6 0xc860a98100809f0494080402d805a013c284431f809e19ea18bc04f1bb90bee016804f08f90ace016804f062d0a66027802d08250746027802d03a10716027802d0389057e016804f02bd0a460278566851f013c0168492850b013c0168e6284fb013c016866084a700b40278f30848b00b45ca4243805a013c30a4241805a231211ec02d009e15da03ec02d009e01f2119c02d1bcd083e02788068417013c4c141f7805a013c4ec41d5805a013c5b741d3809e00b41424137805a013c09b4189805a013c0c44009805a013c004400b805a013c0054061805a01820d1c02d130d067e016804f183506760168ea2800b00b40024183805a20320aac02d1011054e0168b26829b00b40278b0a828700b40278832824b013c016882e823b00b4027882880ef00b402780768227013c407410f809e20b202bc04f00ad043602788268203013c62d40e9805a013c61a40a1912e0d2204ac6ff0ac2264a049c0130b5d023e5bd85d9011d02465bd808f81be1d5a038c4c91cfe1af43b3869d139a3f2a016c02d011d00ce36584c90ba6110a018c90d0cc900be1cd8b9d0d761fc40aa855d19ee3c5c10187d30f1e0bd40928bbb0a7e3224728828f0e7d00b63f589cf005a274c01785cd0ba2270c4f189c710fe0252017c095005e26bc3648019139600c44e184c9088616bc5a38bf71762367c22c403193c6273c01689d30e261dac353897d00c60092017c091005a274c35489e30e26273c16f8019139635bc4af8d0117ca324c3a28e9f138500b64e780330f3e00c41c489bf070626cc05c89ab134a26bc35d82f9138600b401785c5022a214442a8ba108fe276c60587f70b02278c2678c3b0cb2036430480031292272a018c0310fd6278a018c7f10fe601c44db8019012626cc3dc803306a61aec4df8c3b07de19344ae89a7016e220c44e81e10d121e7c01889af1f6a018c4d58f990ade17ec4e34031937e276c0198353006200b41188c3f034e1ad44e140938f7200cc1a98031005e1fc41cd83950732276c4d589bf135e197424589ba806700cc00c89ca80672e744e786bb17fe26ac5cf89c70b6a33044e1802d005e024c05088f111ea235442c80331366031c089835906de26dc4d289ae806700b401987f113b61ad42bd89af086a1382050c6051302162c4d984890fe233dc4ed86b5135d024e35d8b9f138e2e744e7860517fe26ac2da8cc1006200b404989b70142234446c8b81111226042c589b3091233dc34589af03c20d8c12140a1939e2e742da80a081272e744e785b51982024c050cde3012b1fc44ed4093934a26bc35d8b9d139e2ffc4d585b5005a00bc46c8859022a02463f989be811f00f44ef40718032272c30489ce80df30bc4e4406d950a03a453e40638d921d745a987f30e161a6c110875d0d321eb400c87eb08323a7c4de8dcb037a1fc40808b35084a3cac0cc8d4f0baa1e442ff8633078a1b6c056803b189e106c0c18c7511de312a029c9bd070d0146027801d005a20c2027c03d143608cc05089fb007a286c50585fd0c1201443f8804e80a300f450d806313d60d4c1cc89ef1ec2023a027ca170bfa00f450d8a0b0c12018c4f586c9009e01445ea89fe80a317f401e8a1b141618240288a03014227ec03189eb012202542db866d121a2e8461d83d50cba27ba028c03d1436018c23a89ea809f00f450d8a0b00c627ac049807100de01b4029804f012a01443a2875d132e1c143be893f102a39542da8f5081bb132419040078b2e167c25884a9000e0a42068c22704ed0276179809c811f0fbc7bc406380e201bc0368053009e0144031899701a2023c4f7810f13f600f450d811d0fee287c1f7810d1ef2037445d81e11b05047601e8a1b142e08cc031810f13f6023c4f7805100e2014c037804f00da265c382810c821f1bf404789ef01a20144038805300de013c0368063132e024c04a810f13ce04743fe8a17004a050c35d82f9141627fc0a685c51c8e0784345868909121c047798c610ef504763fe810f142e1ad435489ff0566283a087c3a11d1627fc3fe8a170d6a023c4f780d100a201c4029806f009e01b403189970a1a050a047c0d1011e0144038805300de013c0368063132e08c417a82f313ee27cc087803d14363f7458287f113fe280c50b80250d6a04740a989fa823b024c04884271dbe345c233410f821e047450f410f80a201c4029806f009e01b403189970126025437e87f1142e0094382877d021e1fcc4fd419589421662087c08f05ea27dc17989f3084e279c4a0881b19f6282a068c08f021e27bc17989f301a20d8c4f340d1811e043c4f782f313e60d744fd80d114360d4c3f88a1700c60144038805300de013c036899704622ff44ff8b0514061ad40a9ca0b01261fe450f861702c1043e04780d1021e286a068c37106ca27bc17989f2811f1bf4031805100a601b40378071009e054c7de80d103c2023c0ca805100e2014c037804f00da265c04980951c8e22044418bc512723c4450f87f7142e0094381877a811f0144038805300de013c0368063132e054c7de80d103c2024c04a808f0d461b0450b80250e063c6c3bd408f80a2014c036806f00e2013c0a98fbd01a207840318997011e22045e281951e2208ca047c05100a601b40378071009e054c7de808f032b1aa40ca408f81a20784049808f0482) (ReplayFast.packedGroup 6 0x1c047d242198c363f4403380e2812f3aac0d3404586d608c42698adf0032006c1e28ac90b76285406389810c7e190404b88f51e66011440d838d103e2a147c8812481c72bc400c8a6f0d462aec35a8a570fe62cac07183c504f6146c61c40e381c60c9c00c84390b9a17ec77880ad16aa1f6c3c840e38032086419385cd01c617ea166c017099a048215cc4830d0d033604686bb01990a763d686bb0eba06f43148ded1a0e360461786f5131a1bfc6888c47043608ba12cc4af0bae117212bc2030d922dfc2ae868b070213c401741298182032419040f3807e0b3409480f283b7329c64d8a468367011c1cb8b7d0bcd04a642681428123095c14e825880c3006c01e8ad28037076c3f987f115a2006c5258a9f05be04a456687130f720e7c565898b01222af41e289f112be25844b18d01102a206c5f28d1d0af201841968a3080c30dd4652847303663b341f8810d05720182196cacb0fe22b440948acd01222af443f8aaf0036292c54f83c71fba298a048c01b149604a45668a9f0fe22b441e38a6308de1eb43dc84f9052e037c1cd85db006a0f9c04884f31e3e0cb42d083f916b113e600d8a4b02522b343f88ad1078e298c16f846f0e262b2c518847307be136e43d800288e73e743df446f8fe22b440948acd0e260e7c565801b149600943f98a9f17ca24dc5d0846f13e10e7e094801b163a11ca120c7131ecd067e3da808c825b090468e401b8fd604b41e2801a82cb208c0a1412d825a071c531412d8036180c3f585cd1a6a2b5405b8f5106a60e7c54f8c41113a1fc4031895d09b62b4200dc7f103b62b2c0b28abd0d92006c3168a9e8037059455e819f14c604a409689631036258440a895f1252257444e856914622b4456687130f72262c22d83ef06d606e43958d9308d22abc03182d905ba34a4567802514f2006c59f8b43166e10bc0f4826b1af606744468db90a9601da26ccd9b0c71067e0b281c7157905960b2827b146105960ed816514c6067c48a8aae833f067c239c7f115a1067e0948acd0f7219220b2c1650b762b2a0b2c1db018e1634477895d025a1ff461d8a9e825b04a4566892f15a104a609487f3153d04a63ca87f10236298c0948aaf0da2226c0b28049025a34b4239412d8fe2059408d8a6302522abc44d80490da21fac0cf879f025a122422e412d93161fac56a8acb0fe22b4408d8a6302522abc44d8a3102ca292c1e28abd0b76067c1c18a790b160dd416f81b911ea2e0440d890d1bf606cc0968f910cda0fc40ce445d9f7e1a1c27e845d18561cfa22ec68709fa13e43938e98833f04a46608aae82cb046c5318129155e1b443f8845b176e080c2b384f10d1504a6565811b14c604a42988a310b8a134c02587f115a215ec22d86bb0aba292c01f816186ea03543ec80828253134c08d8a630fe22b4456587eb08b62af41e285b7005e292c09484d9146104a635d87f115a2116c3f5811b14c6134c0178a4b05be2b541e28acb0d6a058456781290d0e2eec0ab412987361eb43948727037e1d746838cab143100be2b3802f0095048e75e866c82371fac56a83ef0fe22b4408d8a7906aa15bc51885d51426292c16f8165077a048c4ae895f12c62abc44e8d0110361174620859108d21eb405b8003035604a20b2c5770fe22b442b78a310baa284c52582df023629e41aa87eb15aa0fbc565898b157a0f1461d89a70c9a09cc4ae895f12c2258c0f081e303d602dc06480c1085a10bc4778d01102a206c0cf819d08d219940d5854902ca1c043ce86888aef2b2c3f587f1060e15bc518811b14f22b5456883550baa284c52582df0aee193405b8273084e000c6a083ef1876258c40d8469035604a455e85b7155e116c0d341298baa284c0918cd30bf6023401a84a91cee04a22bbc3ef078a197c5b883bc8adf2b2c3f58ad5023629e47c78abd06aa0fbc3f88ad10b9a15bc40a83bd12ba22746208191016e07842cd8bbf0c061cac55743bd8b9a0fbc3e084db162a180c3d687010b3234d4730879109620ef40ee80ac8adf0d541f7896111421f042d48c4082372b2c3f58ad5017228c408d8f8f1579046e05c8a310fe22b4456587eb15aa17343158a4b00923e4c2fa88bf02362aba2b3c6d30ab911765678acb15a2009435a870519350dde2438300836b0bd422e41179d1e3a6c0da41159cae0f245b686c30eaa1e12079c1b906ea04540798116843f0ddc10f44e584ce098c14c41df8ace32640ef84e518fa28f20efca451556077c3828ca68acf32645138a8109ca29ca29bcbb116a914c62ed839b0a3d14364488a808a13037c4b987d50519124e2bd85e289171944483447f81121d645c1447d80d21702230cd0116ed0a361cb828c88b301fc2cd40838ea2173404142a78fae0a9c4b944438b9e014a220c26903a910d621a8a448247048c2fa4439899e37a2198c0df072e080c19843d589620f5221aca9b0d6a2a9a14fcab1149a1ad456d4201853e080220dc0650e660a7446e4381840632bc1cc8cf70b2a0cc2102c0df0702173c102441388aa254a192c3250d1910460d28584881f06c40fb43ff89563ac21eac7310d1d0e5625b87390a850e265758a6906b629fa1c3c3e90f7904ae07e812b194505063c7814086f71e3c4d8898886ef21f40a143719bae295477a8a8286cb39dc2d6436391be1bda19bc3ed1ff5))))) (q (q (q (ReplayFast.packedGroup 6 0x185c04a82298f5a1dac2ea87f300a6092c3b4869b08321f6c1148364812b00bc3b582b702be006400d86170fe6025435186bb0d921e7412581a50eba06f40f1863d12ba255c4b088ef115e205403a85e9193e13fc5238a050222136c1714095856e0064157875d037a10644de82c701290abe7da876b004a1fcc01780190036161c18a857f17fe0abc17743158ed2175402942b78fc23a7c15b8fb5056e1f8434d87f10b0e057c3ee87e10fc60adc162802502f61fcc00c801b005e0b2457b896b0afe0bbe60c83e912fa0b8a162c629080e1a6a15bc7f102f61f8c3f087dd0fe6057c00c801b005e185c35d86c90f3a1e6c0d2824b03c625744b188ef103601d415b800307be16446418d37149d0ade7ef805283c7185c7a587bd1022078c1eb870105ea0d8a145c1db0e262acc5bb8a4e84971b2435d8025070e357435186bb0495057e05c815e84970fa40ed415f97e21fcc2c380a902920ccc00c801b005e08f410d80031d3e3edc0af423d8ece1da4725800f139a11344c885b2815322dc4de80a908261d9c10c40a987060bcc0a48bad1e1201e40544219882608362688b010b6507b630b8c43193d07ae3f8817a83c735bc3e08c3b0bba240a0d2caa7154621fc54d415f982a161c3e687cb0f7216fc63f8617190a25744b0896311de214c40a881b02be2e942c5861f0c2618fc24680f3144a00ac72d8c8d0509057e30b815f1cb233120afc6170b0e0a2c1f78a1518ce25744ab89a7144628b406088ef115e07ac0f1861f02be162a0a4c0b9041901d653a8d3714f900be63787f300ea00bc455411b8032006a03ac019003601d4455402f954229940178ad7162e257448d8148805f2994550802f0032046a017caa100ea2994145895d1236052444e88ef005e18340d28a4d04e6175405c850b10b627020d2c6bb1426238c2da858b14f612246f8834082931dac2c38ad70cfe0f1c0318a4c80eb1834558858703da00bc35d857e805f18345588587146605240d2802f1a36293456b8aa10cba1aec03a8e7483db2b5c162888a834b0064565858702920694519402f80322b2c2c38a211562346c56b876b007a2b743f98aa1005e0d1c53241a594ca0d1c0f6418b9df6362207ac6050666116c21380f519320694213845b075e288c0c58a25043200441268e6a84330ccc2858b7b1181062e5118273025103d6213845b0ed60ebc30283330b0e052402581f912e228b42b3857b0db628941ec88f301921fac0088c4f1d4a198c2c988ef031618fc45c861f01e907e61af8427034b1e2c094c7eb002103d60fb846281c728dc5178ea91469025e282850104c60c82022c5ab0b5e06940714011802201147ee87f30fe204a448482b703f2025c07a41f980321d743d6869b0d32131c261899303e70b0c58d40458fe200440b387f3195228f455587f115e200445378161008a069a0b0c4c90fe234e44e288ff0fbe20dc02441298d8e004207ac0251f5900463f8801081c703d477d85c280232bc455d801103e62b9c3538adf147a17144a8801900361fcc55580e315da00944658777126e24fc4928815092635e2071c1290c06038c00881f30eba1eb44f68c1c82532bc455d801103e62b9c3538adf025200944658dbb00220582094c01103e628f455d812902c324443f98c228253018c52b803f15e22b9c3538adf0b8a254444288d509ce12f402f82110fe61c5c55540e395e22aec00881f315ce1a9c56f8a3d0b8a254400c83c515921ebc28c88f1166223547548e2b15da018c52b401183f22b7c578845b15762544008856902c2176c52b803515ce307c14b8a6f09720fcc576875d0f5a27b40718d1d0e02055c60e80190a661362071caf106d224e4441889d129e37541088a991c2a1f9a008cadf15e22aec56480e314ae00440318ae715da00947a440e395762b7c56485b700320f14578895104621ad410c86650c7a02e40718ae70f5e14644788b311a0223547548d1d16ee137c57687010e8a12f402f81bd0f5a0c543e240e39576254456f8af100320f1456485b70432199431e866d036e006c30986550d6a08c44d186bb01c60a742858a6f15da00947f3823d039624e4477889d0b1a162c4998497091a04a210ccabb0d6a243c48888ef1a02162c3d782ef1a3907ce578801114ae2aec56f8019147a17143f98aab0d7605841e281f283f31fcc555416181c629bc35d8011006a17342b287f30b022aac25e84cf10b6000c1ec81610c4e014c73b82290ed2341a0b0ca5715762bc435a8adf147a171424f40e38d76004401a8a5715762b7c3f987f115562bc44a880e30a6228f401f85c502c1038e3f88af10d761fcc555801114ae2aec56f8019078a2b242db81f30afe28f2008c7f301c6004453787f1005d00463698fb5147a1fcc55589a5150a0d7c00c801b01c62b2455d8adf0b6e0f144c080c717020044479890d03c20f646118e511532153c28940e395be2aec3698327147a17143f98ca9173e17341cc87f112a2038c3358c230c7a180c5aa8c1d0b363bc40318f9903f1038e55d86d30fe225445788b9f073229bc1c68a850fe60c9c6548aab1222245c680881b18c62a6403180e3004a1ddc380891d0f6225e20fcc6d3095207e2071c6d3043212a425880e31f3207e634485cd03f21b4c3d1824b1a0e38fc3ef85371699038e36980e300d6) (ReplayFast.packedGroup 6 0xbc55f87f1004a2b14382889512fa257c5568d0117ca03d4524402f8fe20ab403a802f14c20be452486a30f721fcc54e80131586193c5628cbd12ba258444e881506822afc1e281e106062b04344868b1f323e8c29f806b0536057c556872b04f628ba0afc7b102be128c18083cc805f0be452487f30fe200bc5628ac106071a9c07a8aac85f31fc456286b50d522ab42e38ac080271fcc00942f18d76341c6c081f3185e1bfa13ac7b504f2009c0df8fae802721ec00987eb0022006c54e864f078a0ab403a8a6107de0d544d381e100c61d746ad896b1581004e3da801304ea0c0c2e68d9b090612046038cb484eb0c0c3da827500d61e442528511064109d600987b50b9a09d42cc87910602120c590427585e217340098093081209d403487b505f23c641808b250c710be617885cd0026024c3da83be812709d43da83cd07960c045908b25090a024a009c7b50b9a004c17883090de61bc443c879106060f2c17c806b0f8e0c5418c8321899e0dda18cc5cd090216ac2f9847c862b17342cc848106990be603284011259004e3da801304ea09e468483010b9a0be4184806b1b36120465a43098a82252a17cc6f5160e14446cd806a80df16646ce85410a661bd2009c7b5002634247c6830080271ed43c8801305f20bc43da82f506021bfc24185990bb63e54741880480270be417887b508020c540358d99054a1f1c3908999079a0f2c17a80131d0601bc60842f986120be418ac5410a661be217cc2f10f6a0c2420082f886131ed42cd859f0bae10347f542f98f6a01ac1818c771faa2ecc31c859e85e31ed418187910786353c3b186ff0a2e0bbe229845100190b8e2e6884e8303060421142c79ade1efc53283ef1541093e56d8aa115ae299456c824f14990b160fb835508d23e441f5804e856f000c54b42af884e318c7408b9085171414280832081ab25cc06a42858e921de2003c59f000e12c43428e2284ff1c7c04c42599cee304212bcb7b063a2e9a12ac43f037907e608e890483d70fd418b419586fa0bcc1a440d5832a03520f1c19508b1077e0f7894e8393019c258859f1f2a3a0c05683ce836717640d98e66834b19dc18487be830710bc0a64171830621a20b6c01900c1057e3f08e7e823713242d940ff8d7a05b207cc2c704fd03562cc859b0956035c03540a380ea00f4541409587b6067433640758fe61fc407c8a7b01fe028c64c8a73150201245208a270f72006c53b80750d76096453a803f0b8a15ec06a87450632224203aca7b1502028c53e8075012903fe53d80a3144e006403180f50fe629e453a87f114e6171454081b90af61fac542801b0be2182404a8a771e6a29f42e6834b14b1028e0518a5902361fcc53940a381fe082407f853114fa037c05186a30bb61b645408db10b3a180c28484891c5e2a1208dc0a30f3a03fc2ed8f5101461e7407f85db173a29040518a7d0fd62a141e386c11501028e07f85db01461e8a07fca77003603e63f58a848147006405140e38f6e0332051c3a314820e6c52c83a114e61fac54287f115020f1c53e8a7907de29ec30487c112be34040e48a7314822a0416f8a7511221ad464980250e021eb45a58b6680f701ec2cd409b8bd617a405185050a020a1204aca75023615ec35387130ed629cc458897d12be0094680858f00c6290203ac01b02c229da02dc35306ce200c1bc805a803b0074010824680db1abc33a404d8a8e15345f7403b94463274522402f8fe2095a00dc09500321ee42c38633005e185c03686c900c600ec1f480f51f6e012c00d84d1099e013429187f30fe2146c03a83950b1a0e64657809b16f602dc2d38b73016a10140b8401b80da03d4031803b07d2025400c802f01f21d4c00d87f300eb161c7db86170f72146c0d2858b01fe107a00dc0f900da1d4c07a806300760fa404a815f0032006c01786170b0e1ee43f9851b0fb206941c3847b00ea33f44ae8003123607e40718a2c81f301b4364869881eb174426485ab0fbe2c3a01dc06d0d920be403687f300c61b2404a802f0c2e161c3dc8fb700961fc42ae8b2b0076232420c84cf090e1da42448bb90b1603ac47a88ef10b225747698ec31aa900ee0af86db0032006c01785870f72000c2df8c91007603d44fa406d8fe6025402481a70032006c01787f100da00940f586bb01f101b60af80950092069c3f88019003600bc3d6875d03be1e7435d81a500da078c5ee847a80db1b843dc8c990b0e3edc30b8c19034a01b40f1895d12be25844b188ef1a02205440d858b05161954309827d1f2206e44a241df8eba1eb40af81df0d32168c16240f983be006412a80f90eba0a742d1869884ab1ee40af80950092069c3f88c99005e161c7db801900362a9c51c8c91068e197412a40f982be025402481a70fe2009400c801b005e092c07c8a750f5203d432e800281f3161c7db86170af603e4761870512c225f440a86b505e2288a07cc119146e03e4528424b953610d43b28aa483bf057c04a87a3074a0bdc6ca815f012a01240d387f10f460e9417b87b91932006400d802f0c2e00940f5865d000631ec648879112be258c3ee87d90fb616b4680881b0d3603ac286821101ea10d40ef41eb8f72185c1f48c19070e146c4af847b1a02076a0d3c6c70ba213243f88816812b02547ee87f30066069a04ac1eb005e)) (q (ReplayFast.packedGroup 6 0x6455c8add0fda2bcc6e980250fd2086c7078a97158e0f7c3e0895d11de162c2448e890309009600187ed15e60ccc3fa8aa9133e18f44de87e302560aa417e8a5514da363c3e08cc506d200944ae81b7036222e4486889d1c1619942b88125023a040445a83e1086e0b6a012c00300322e846e987c08037033c05a40139b960482008c00308650036001899f152e2bac09e81390515000e3f9800d0006006403087eb0022006c0508a9c801b000c00680190fd609ec071400398de00ec009800d0fe2020c00185cd01562974553802f0fd61b2413d80110db631fc331801900c2018c4868611004a046462c89a70e0a02dc0f0829b015e17ea017c0ab0fe22a9c01d8a5d18de003403a8013000629141ab801900c21fac00889e1005e2a8c70e829d0f5a1d7432982f105d502ae05c80ab0cde006403081290026000c006807506aa0f6421387f10106198c3048c9d0b26229445c864d134e2cbc1d381b11e7e2f3c0e781cd03ea052c43888491d5d02e605587eb02da00ec35d80b9147e00344218c6f006a17342b28581099e07243f88a6b00ea020c00980030022182402986270222021415e8e77059e303a05ccc6f0076297c3f88a6b001a01d40098003084e020c3f5827b0022289400c806118fe182449d40ab801a01d401d80830026000c05c80f50fd609ec00886db0156289207ac03b14ce1fc4535800d00ea3eac51f8129001a01d40098003084e00ec63f8240817331bc009800d00ea000c1ec8355017203d40a38a4f02c20c4c05b814905dd05860098003113a25743f281288293020c2e68c6f001a00ec009859b05c6167430184b5060a1e443d282290021051e041800d00ea31bc3f5801100320184304864d016e15a417740f598de003403a87f10106004c07a8002817331bc00680750fe2020c0098003017203d60bd83a705de06e405b84708173003403a80130006109c6f788b90cc604a2050c00d00ea004c00184270fe200ec041801b0c122b1453082731491003607a87f10076020c0098003001a02845308a9d07b202e40a48c6f145e3edc60a8c4514922ab435688bb117a220c44e88571a02112c40540a197e208f469c8b5504321fa426884cf020a040c3c78d4d131202843ce8506801b1fc456287f1002600645f88d3916aa1fac26884cf020a004400680d904723682071c01101c6006c7d9414596f6359c260841116c103360db840e8153019406d841680771fac01d40458dd21394373403b819a051c364803500761bac0548bf10b9a244c2d587dd17bd00ee06681470d9200d435d87f10022006c041801300320184304803b052e05ec5608713028900ee0a3879d0032051c3648c9901c6173403086bb0fe203340088045128600ec3d6802e828f004400d80830026000c2bf8161028e0e645cf8a9d145e30247d980190f1601820b0c57f07062e7c05441478afe1fc406680110032018401d802f05ee3652017caa7005e020a01dc0110106182464c80750026000c648803b049a2eaa071c0110036004c0018c0918e903367ee87f102cd02ae00c8c9d00c1020e0b080cd0156042404183a50fe22fc411e8219037a1e7c2d68025049e0cfc683408382c20e0c03a87f115b602ac08480cd0092293455080130006069c558829f007e051c04182110fd6322c0084083834e038c35d80830fb21a6a071c38305de0c6c6ca88c101c600420b0c0ab1542033452683750026000c0a38b9f0d461fc43f58adb00220f7c0b08ad7078e09040718a650e9627020b0cea1028f03d455f40e395b6004c0018ad9004a3582066c7eb019a004400d8475157d033609487f100362afc0098003073229941c68353019a2b5c055810915b61c4c1a280b702c20bba066c231015604245508013000619bc3f586d30022006c1ef8abf0b9a2e7c3158b7f06a601d44e08a650cc6229445c8c6300321fc456d83bd12ba255c472889d103a0c4c1d9810b039a052a055c7eb14662a8400980030022006c55f85db019a293405588b9041229941b480e300ea0e3c76a8b9d074e278456b40e3949a004c0018591115503365198011003615a455f40ab9466006c55f85db1542004c0018ba10cc629941cd82970a621e8c01a8ad70dae1f941d3402f804a092a009c02f038e197406687010302004c35d891d0d1212c44b485cd03920f2c05581fb0c6e1a5c2cd40ab8302071c32e80cd0e02004c01786bb0d1225a448e84a903920f2c18084f701c6051c05541c98aca353c7e740ab8b9a02ac2fd4013819a004c0e44181802603340c081c987d204a20c0c0cd0e02197401786bb123a1a24258860105420ff420581811a6903363d881c9005e19740e380cc81c719740e380e3005d07263f8816d0026009432e81c70fd61fcc00882c712ba257c48d8d0118de093c60c81db1bc229ac25f8ae2838f00bc0e381c885372a8c54d8aa1154e1a9c4be41c98d9200bc31681c88283035c0a041c9805e1fac0088569055a1b6c0098075003201843d887f102c2023401281c907d20b1c4ae895f12c22274680881505360bbc05b82f918822a8217cc6090c9a2a8c54d8ff9154d0bbe2e682e30b3a12d4240843085372994304874083931fac364802f0ad2004c3d888c912f23f6c48e861b05de15047d181c8805f00bc07ac01b025100be09487f3153a004c561864f00c2) (q (ReplayFast.packedGroup 6 0xf643eb81cd056d048e028823d0292046417680e30f4a03d4057805b00de04840b681470e0202e409187ef025208bc15b80150fae102c20484b10d1a21cc2a98017032a1d9c350855f0ab2150a0cac4b704162cf200ac7ef02da18c431787d511920a5c45984a90f060b1c4b483cb19ce00540d081848247052407a80af02da02d414d87ef028e18142bd87070e1204ac09482df045e0994217842d02461d1c495865482471c1c384804f024a048c1f6819484cb0b7c30286b50af609945bb82d70e8e013c43a866c84cb0b7c3028939126e24fc4a088ef1186205440d8c8d1cb6162c2c686130caa118c080801f061e04941098265107508be16f842707b237bc4d688bd0dc61182028c05b00de05b40908701060e039401d811902f20bb407a82eb01c61c24383878f16f61fbc14b812905920144346831d0fae133c2438533058d0146072814905be051c24484a9094e128c05a829b1c460b2c05c860502b615ec35a858b11e223d45c08d0111aa206c48682d709d231a432a805082f3039435c8e2904e61d4c34381fd045e31240bc82bd0f1a0bbe2758e0485d70bb446080e2853702d40a382090b6e08b606e80b8839b1eac344868712d214f43ea82cb00ca05d410381d707a506c635f8fa4832b1c2438381008103161c0a380ab010203ac508408b8156022c0a4410586de02aa062c6190189013e0db81b1009d040e1d983b9052204ec0a6405b8cde0bc43f681cc80770604175803b0f4a1f64177820d1c421c0473f805b04e61ae40bc87f5045a348c7028b8280b739fc1068bf10206016c0ca818480b7083417e82191c422fc43808211045a003c0828be10b661a5434481e100b60bb414d4103841a0bf45f882f3010e02242688d4d0d421a642d9833f020601e46e1856b1b0e01ac6e4818482f31d9c17c8c4880b70bec02d879905362534442817885f71ac452986b7156d05e60bc8a53156e172451c41798e0a2a945288179146d0be62ac87f505f10836209876717e20832178c12101ea1c0c037403b85e21f8401d42f981ca1ae4691847e8077115420984d100761a82178c18105e605465f88f050fd2304c0a8800e85df0fa4008429b853628f2176c1210e0a03d2175c74b03010b3e30382ce85c718345d088c31ef50b3e30581f685930d8408c835d02910ae63d082c905f900860108780835b17140d6422b84560ae20a2c5cb02890a5e3b38296851f191c14742cd8bc218e2165c5e10c6900562f08014858f178429042c38bc21472105c5e10a4500b600b84cf18a10086010802c835b1ad40d641c586ba071200fc01f05f5026e00f809a803b007410542bb8b8a124a15cc4cf06f50a7e3578d2483a32ce40e8407d8d5201f20a2c08f02890a761af8c9c8537115c07140078b2e001a14bc08905990a3e47b871c8047008c1474295872e1f4a129c02304a509fe3d684ca84f70b2c5ab42778c0a34da137c7b104dd022e1c5808a84eb1ed44f242738ea63012127c62f07fd053e394814e849b00f4095424b965201ba083cdc50169022e07e808a8123011c36580908117089c6ba834f01b2133c0458e148123089c083857501223db46ab401b9cee006a001c003071109060018bd6847b000c1b84239800617da040c003010108a6001831e831f000c0c74039800600e210dc0031f2d086600184ba8413000c210419b8006066a0fdc00309d9076e00186a483b3000c27741cd80061b720e4c0031dd9049e0018126838f000c6c741bf800625ea0d3c0031769061600183228303000c1b6417b80063b6a0b7c0031b59059e0018c2482c3000c1d54149800629520a3c00315b904ae001899e8253000c554412180062baa08ec003075104660018a8281eb000c57740e380062bca067c0030ffd02e60018ab8816b000c56340af800629b2055c003147501be0018ae480c7000c36f402580fe11641e8859c8033018c3a787ad003200944f28027166a26f46e5806f04362c4402f402580c6055c3a787ad0dee00640128775058607640348c2f1c4a1b14117803b937a3dbc3f440258006018c0ab87ed007600943d6801900be09dc242803d15e62b9454b8dd314aa2eac4ae889d1baa14ac53640638f5a006439180630f0e06fc77b8775168902862cd859f0b96065a041c00315ba2bcc54b878b147501d67ab8d6f151d01be13a8c0b001d018e3a78019166a1e1c605827519b100ee001803d192d00be0018367150605bc5544025807a000c3d6874f0e3e1bd400c8add004a28ec3fa8aa90fda06e45798dd3007600bc35c878c80c30fbc2c98e35198900be001874f0fda2bcc3d687f5155200bc15d8295137a0bb43f4827f084a29b46c7836b0b2500ee00c852f0aae1e2403040258f5a1d3c38f86f5005e009436680190fea00ec297855700c30ae428e403b8ba61e3415d829505da011c27d84fd098a1eea012c00315ba1eb43a7871f0dea006455c87ed004a16d42db8ac700de25942af839c804b000c3a78add005e006401287ed15e6374c01d89bd0586301201dc7ad0e9e1c7c37a87e900763e0415b845313ca003c28b855f1cee16ca01dc0030f5a1d3c3f487f5075e1fb45798aa907be2a0c2128ab90f8225744ab88ef103a0ecc12e802f15ca3fac69b8ac70b9e1aac2d68a6d170a0e144638a54805f1c7c33c402580061eb43fa8aa90e9e) (ReplayFast.packedGroup 6 0x222440d8937048e31a468e8285008615cc0b2402d80c636a42e7802d0049061e3d28187028b05143c8418f84de27120c3c0ab02fe25cc1418603028e1fb407a812102da00dc003806f023204a4095815f0172086c2bd872b03062064487890d12221d243a3891b115a230c32e82b7084e24ec0c383dd0c820a640fb84990a59061e3a387490cea126408181870dca17b20bfc3b102fd061e09d8139029a07dc1228d170f0105fe05581470fda03d4090816d0f4a00dc003806f025205fc05c821b03061d143c882f516f6106426781871806018a0c3c9bd17722e143f44183993624dc49f8925102a0aec6bc417f8f4a05f62e58da903c5001e2cb87a5000e249c070899d1c461f5c258832482bf23b401783bb01d9041e20a828c81db0b2457c812881cf19040a640a3885a060a04bc73d00d625cc2cd817d0fad021e370803702561b9c04b86e880ff038407286bf19ee12c4254806b00fe088410040478ede16aa001c2410fea03b411e803302fe00f407180f5008e0904051843f01ce092c0ed871300061ec40b680e3017203d40a3897d0e8a1fa401389bc800700f407180f501ce092c38981db01461ec4120843f02da02e4057812b047a08c422d80031612021c49b81470af61824458897d192638bc4ab87450e921d1c1708499115e1fa4449820f0c7a04940af81870bd5039e12080a3087e00f411e808901ce00dc4de81bc81cf05b401e80e30482051c304823d011202e407a80af025603b4084845b1ade110c4b081070536205407340a3807a03d407180a300de09040b4818f0e3208f404480af056e198c486816d017204ac076810908b6051c3048443020e0a6c073c65501cd05a607180af056e0f940b4816c831f00f40ca823d0112051c01e816d017203b4084824108b6110c08386090af6255c40e895d113a23bc05782b70cc624341f2812b0b6e0f8c30f81ed0cda063c18b4195847a1afc0238e0882d32dd40a340a3807a038c07a871301721a9c0b680a301f725f40a340a3807a02bc15b80e301ea1c4c294895d123602e4353816d0256011c07680a3047a09041a9874501f6000c788867516121c6c0f4848f03aa0cd450640fb815e0adc07180f50e2614a44ae88ef01721a9c3318937121a05b43d681570dee051c12e857b0c1209dc64983b7016a0b4421285cf01f63c14029816918061214161415f9afa1874762407b8b9e06c435f897300f5011e0768195008d03b6051837302be02ba065c12b024a08a405e8100806318246e88030808f011c065821b007a02e4125824106a603b408387ef01ea038c0b9c87f028d03b60a385cf0fde1ce43d680e302da03d4380857b116218244be895f12c21d14680881519260b4407680fb088e014a07dc7e908ee18f42aa40ed854a0c243a140cb806608f2043cbc517420692023c03d04821fbc12087f5047a011c04489bc808f1c0407a8241047a021c05180af06b202ac0e4814701c605b46b7895f1a0214ec06582d105ce03b429f8047017215ec649877d007235b2076c1bd0e7d032e120823d010e028c05783590156072406580ed0112003a076c1c1105603ec15281730351032e120823d010e028c05783590156072439385350a7e0224140800f038220ac07d816903521ec417f83010782032a044c7690c8d011e02386d501d9021e3808241032a1fbc051818106b6038c1ac80ab01ea04ac120816d0a8a022422d8147010e02e407384430169039e2bd86091ade258440a895d11de257c2db8c9f191a3d1c2c58e5b0c3e19b4320830d061612340d181bb062e219c169815304be0a4a043c089010e1d9c07341958fea09020bfc7ef048101262e58eb10d5613241e4804909ea14e42ad858282c300f401b415f86b202aa0a8c66b0bca0ed2091c147194a04a207cc5e91d36199a06cc6ab09522dec2e786ab1b6214f4166817f02ea07f400d405b86560cbc101816080a305b4302863d137a17ac2f48e8f055204ec14c403780b601bc3808051006e1ae471482730ea61a1c62480d90ab20bba06cc41b0f1a09242a9403780a2016c037816d02421c0417680f501c61c2438387a501f200dc091868d02a203640eb8873040e019415087d7059610e41068f05058d05463d28150824700dc0a487a501ea051c09081230d461af434180b90af6057c6394151841a05420afc48902da051c45980b5053618142c588f117023404486816d02561fbc16b86550cda013c0944123806e1e940b68689118203640eb84a9094e081c03282cb044500de35f8d3b11ee089c79c86870ece12045a6841301b200dc1a840f985da038c3d280f500a202bc02d806f02da051c09087010232048c35f8d3b03621a2434380f903c212243f781290482057c15b83d91a62065407f80b505360c443028b86832b1c0435f8d3b015e1e9434387ef02520adc21384890d1207840d882310e0e1c2405c819512e623043eb80ad132a16d40d041cd83723a4449d82af117e179470b41a18af60f646a583110ee6227c5e488d5117213a40c68464832b12cc61082e882bf1afc3d286870362057c0ca87d712e6308429e829700d61e0c20041958816129c18088c082bf12b4205815e8247046417680e30f4a0144057805b00de05b40a38701024603fc35e82bf016a0a6c34484890c0a07842c587ef11ea04a4451819107ae)))) (q (q (ReplayFast.packedGroup 6 0x1fb40a482b7084e048401b806f025605b407a823900460b7c40083dd07b6002445c8937025900262da816d178a230c33a86770e1a01442c4849503ca00242d881d5014d005e3d28913002e1e94017872501ad00be01e801701aa03d432e811902da001c05a81470c0a04a402c88eb11e223d45c0802f1246340440d890d01da052430982b7084e02cc09080371e7e0f6c095804500e61d140ce8e7f0b1e02e2017c007007a02d400b8129028e05b45c0890d0c2623d440d81190cba0adc21386050256039414a87ed133a02ac01780f502b606e42328f910129005e3d28913007a04640b68007016a051c302806f025204ac3d280f3003221ec3ae80f5056e109c07c80ed029208e416f810300c61324311827f042207cc27f8c770dee019c3808017037a18f44de85e9055223ec47e89011106340440d8cd10259005e5a887c5002e0b0a081c2f70f2103e63ae823101f2132462e40f9803203d40b6860500de02e40fd821b04ee15ec10e88f1170223bc46a890d163e13a433684bd031a09fc38a84ff10d503ce3f6803d024200dc08c816d000e02d40a3860500de04a409580f50cba0adc21380f9029208e4400893d00460f6c14880e701e6244448589171a02062440d87470389039e31f80e680470b7c15b842702423cfc4d688b904d2098c0118e6c81f3046409482b7084e05b409e80b90c0a04ac01980ab0372046c28a8117194a03e424e890d0a0622b4461892501d201cc081411b806600bc264816d0c7a190408d80eb18ba2d8c3a28211067622945c08925018a011209ec27717163aa209dca010d7a15b43c8413986fe080c03c87a117350476179837f05c9035e3ae815701ca1bdc0f9805f090a14aa06ac72f02f1016632e87a50b1612243c88b7b0502016439a853304ae1f5a059c1b707ba1192056c70f12a9028639287a70dee1bd44b48bbb1cf501ee3078df480cb04a41b581bf02f602ac0488148804f33c44394015807a0482003c06501fe00f403287ed01ea04a40038015004e05b415b87250f4a02bc3ae86f7172e1e440ee81191a62035405685cf1d5a014c1388972804f1c943d28013804e1d7459a8275172e004a00ac007007a02bc0948015056e0f640b68037028e01943f680f5017215ec3d280a1172e046406a807b0165035621383d9028e02e42bd80ab02de0732050c007007a02bc0948015056e0f6401b81470fda03d405c857b0f4a2e5c3c88119060a0284059c1491fca163a050c7a500ca1e445cb87ed000e022435f80b3137a0b042218767009604740078d7f04da2ec47b8401580ca1fb43d280070142035406b8bc70029035e3d280d51eaa102c258808d10e5035635f897919e1028603287a50e6a0282059c73712e626743d280890d7e0a3c4de8d0d1b961fa406b80b303320eb2050c16d178e23242548297058e0a0204bc13b1c79019600387a500ca024e5cb800280cb1fb401e87a501ea2e5c032408788523b9a032c03d028e001c0c0812900ca0adc04388b91c6e0f640b687a50232109c79f8c631b26118c19b81ab0156025c3ae8d310126226440e81a7076604cc12e86f718ee1f4423c40938156052418980b70066024a04bc2d905ba0adc08c842707b201bc09580370242025c44f8899166224a440e8045034e1d1c3b8813d03a2053204bc149056e0f6418980b7006634c404940878f4a2e5c043407380e61d240224087800e060401e806f00ca0adc09483d917920c440f481f1062602dc3f680f5115a001c0c0803d0252019415b83d902da046421383b304ba069c0a3806f0f4a008c3ae8d310dee1f440504023856e04e409e813b124a04ac01b8121001a099c043819d0e8e0534011810d0c0e21ba049ccd308063ab2032c145049e172c245809708161e0c0cf80d500ca1cb4049414582be0542027c04f0cda19ac305814482bf1fb43d28bc71b2a1d741808b3508323854031822502be062a0a8c03d028e1fb407a806f000e060409480b902420fcc0a4803704361e940af816f02a1057e2e780530ed2089470a885a82a32f1c0c0812901720fcc0a4857b025605b402580ab023a06e40c187450e8e2cd40a8891f178a205449b872b0cd6324c32082ce82a305b40c187470e9206e42bd80df0cee27a40f081511222340464982d104a2096c1128695137a16cc2c2879082a304243358145821a039a04bc24f0816122c2e587ed0f4a05b404b82c7031e0c0425084c106ed04263058d3c820f07e432140f38cce199432a8579009d037e38a882481170da41b5808a81230e2c048408f85861bfa02cc16d058e15842b18f22800f00f4003402d8c8218fc079400791da00b40038059076225cc31787d101be023c6ca40df8d56173c76584b509021bec65a40598fda00b40a387a70252057c06f860312e61f543e88145023202ac07a887b056e109c0dc87a701721cac48b881b19f6119c0a482d103fe0a9c13889bd0f222dec0de8aff099e016206fc7ed005a1e9c003812902be037c0be816d056e04642138147015606e407a80b902de15ec08383d708ca24ec45c88bf115a20540a841078f4e05ac3eb80e10b3e065c765848104fd037e3d38cfc805b1fb407a87a5006e0484003806f023204a40af814702fe25cc20a81870212037c083814904720b7c01684d3011e1764420859d03c2122433e8921178a) (ReplayFast.packedGroup 6 0x6040b681470c121fd40e389a703c2008400b8e5080432fc47078e50802f00343a98c490d7203dc20c8afd0b9e014c0428089185205dc0698126801b00f40a3802f02da1824057806f0256005c01086a3012a00dc090838712ba257c4ab896112c624a4457881b012204a40e389b5134e31640a481f103d219c459680b904361d4c5e88419013e034408c800d075e0154282804f0dce0ad4376405582da024c0aa80550a02017a027c8150a0a218c373855109ae1354436804e801b027c44e8037028e00bc0958587056e109c59b89a9066e0204006823304b212f443240918fea024204ac019012308e4596821a804300f401780af00de005c0108129038e0244017814702da182461d895d123600dc33a812112c6206c4b0881512be34044d381e903e226d40a48c5902562cb405c871b091e024c07a804d050a15ec64980cd0cd2032a049c76b0ea62f443628419013e054c44981590201024600c8026804300f40a3802f02da1824037801700420e1c4ae895f123634040578021006e19dc0f48cb3029219d401781211612116c09587f501ea2cb405c8c9b1926037c2478749041e0b841fb889313ba02f40a9402188b600bc0b680af0dc2006407a8713116225744af891b1a0232cc0a4804d00422cb405c40218e2622c44ae891b0cee255c457895f1a0218247178c9b19260ac4010404d8c123d3402685b8804315ec06f848f0041000600080d8810f00040b4408380020b32040c001010501ee00089d680cf00044f6405780022caa021c0011f3100460008010808300045c4402f8002038a013c001019d008e1f2861d0186316200bc001007a051c05a806f01c6008c07a87130c2e1ef44ae88ef015e05b44c080ab10fe02e4017800101c602ac38981470c2e1ef44ae887f01723c4c00b4023800200f407180b5028e185c057806f0fea04a461d895d11de05b413b801f95fa02e200ec3f70c42032462c400b84222bea000c7ef000100261c981c301b604c2003c289041d0006000800b000e0a6c000800b000e16f410485b509921af473f869d0ece27e413d8c6c80031fb400087a5172d000600e8009030205b4003803d016a046409480030086181401180f50256002c0908001056e0f6421388f31a4e0304055801f114a22e4468890d1c6e3cfc04384630caa05240a182dd03ee208c426819d008203c40a58211006638fc05c84bd092e138200fc3d90c0a2e0445688c3012e0ecc131826904ce03a431f8242800300f40908037001206040b68007016a046409480030086181401180f50256002c1d7805711e6031c06080ab003e229445c890d126e184c32a800105ba118c21683390146050c42e80270a0a05540f38261107620fa013cbcd11f623f444e892903220a1c3764001824200dc30280230256009c00080dd0af2140405c84970102162a00fc009030200f408c8007016a04a40058b811792019c00f4057800e05b40048181001600f409480b50006010c30287a507d6007c45288b9121a24dc309812901ea05b4302865507d604641d78037004604ac013879106020a5c3c180010af219b4332845f0c7a1df43a281848003000408682c51096028c0a681b901e2085c19d4027824200dc30280230256015c145802700f615e42488e45010323bc435407b821a044c0a688610e9204fc373888f0bdd015e09080370c0a008c095866f1cb623ac47888f5124622bc45182d500ae15e4280852d0dce125c3a280659cfe02e202bc10d021e044c0fb82c50146053443b88610e920a140fa877d046a196c052833a804f048401b812b02aa08a402b82d90e9215e43be401f80160ebc01e8121001206040b68007016a04a4001802302561e945c0858b0912007c0e5879106020a5c14082c70e6a009a00fcb810b1a162c72d88c300ca391400f40678b160644499848903c233d40a440659702230c72d858d02aa0a2c02fc85f1799010e01e8146803b002c00480070e4a1d740ab8e7f177633c4050400b80121e94003803d00161fb40a380b50412060407a85b7017216ec0378129172e019401984c90232052411c81ef05be007444088b9126e08fc1238c6904220854021805f103e00dc09285731a3900760f788cc801700243d28093007a001c00481810f4a1fb405a800b10a2220445c88d1121a24dc5cb80f502da051c05a86050252008c00e81db047200cc05580810c7a048a011c0c907da23ca00ec119028e03d40b680b50c0a1954309806f003a1b843ae80230af21c54713878100b30ac413e402382560b140dc80ab004602e431180330422077c0a4402389360a7c2bd821d11c100760958037024224f409e828503ee0b1405c812503720074055801780660522005c16d028e1814037812917022f2403d898104ee396c2c580ab0172002c04881491baa2f1c15b400b80de002c5e48bc50232005c12980230cee00be019823880471c0401b875d0dee097441e821104261a6c3658148802f07c41f58190801300f43d28017000e002410480b5028e16dc09d80b88013005c003803d016a0024104814701fa0bf415c85b7082626f466180b8801300f400b8007016a00240a385b70172082400c85b510f61d7426480330c4609fc2d781f3143a107463b84f5023e02a2004c03d0232005c00380b50252082432e81470b6e02e4264803301da)) (q (ReplayFast.packedGroup 6 0x122400340238002008611c844f0435001e034801f015602e438d814702de15ec0d68c930212001a00fc001089e012200ec03d002600440b6806f1162051a00ac0090029002e0b08009810e004c01e8011003a0524004812905be002c3d682b7172e0464076863a8017007c380800b00550026009803d003e008c05c81470af6007401a875d0f5a05b45cb809300421c0439389990e521a0400480250c7a06f4223846d00820192012c03100210086015801f80021eb45cb8027003e01543d6801d00a6023421f825518a6342c1a1401f8042000400e80630f5a007a010c0130022000401e806f0e2605b40a38609056e00740a4802102320444094875d0f5a1324311827f03e613fc37b85b900f614d431e806b104206f4151844708da04bc02d40218f5a2e5a00fc093003b1eb43ae801d00c20a3c2408090803b0044009803d00de007405a802102e602e200ec001007a0044009875d0f5a0084033821b017201bc0b6801d0dc2051c458857b12fa1824034895f12c202ac0b78d01102a19b46498655035e016200ec013002200f4380871300ea01ba00dc03d00261f3c09440198cda058c32081a280270764000c03d0022093400987531892000405a816d04e61fd40948019006e051c30b87bd12c6206c4ab881d12ba23bc09086b915fa106405c804b00fe16dc30f808502921e442c58f47056e122424680b707be33b439d822b023203b421389a905b611041d94013807a05b40008019006e01bc00f803d002202d40a3805f17ba09da000c011007a1fd4094801b12321ae400e806b0026051c0b68753008609cc3048c49004a046401d80010102338c016403b802200f400d86b90026246400e806b0fea04a40b6804304e61d4c62480250232051c304808f007600b6055805d056d00961158b968037004401e801b004a1fd4094811902da02ac0a3829d010a0ada00dc03d0022006415682b7004a1fd409483df066600dc0b680ab01a204540a3801b029202e40b78609037225744b18cc510a6206c0164025810a004401e8019006e05b43fa806f0036257448d8025029208ec03480b9091201b2012c7f50ea61b145e8808b0b9e1064012405d80223b44287401380ba004a01dc04d0d9e00ec1ea873b00ba01ca046c7b5087609e404640038272000a049c1030005012602480028077026400140018002000a005c00b007500960128002812314ac001408f8662000a046c1b50005022e0d9800281130814001408790f6000a042c65d0005020e58c800281030bdc001407f96f6000a03cc2fd000501d6072800280e7149c00140698d56000a020c04100050196677800280c333dc001405d81c2000a02dc3290005015e195800280ab0bd4001405387f6000a026c203000500be001839105c900a600180e5005200ba025c0030ea61ae420c8b7b189203941018bd101121cec72887910282372a022cb2d00660822021c00b00061c0401d8178805f000c08e80e519ee0cc4021853f0952012c0358b7b00fe0a9402d402b80061eb406b4009800616d400482188047000c0b686bd0eba1eb40a78d8118021a643ba84c70986023a010c0030eba1eb462e84c30a5500766918002803701d46b78aa0802f000c1be80790139004e001873b0879003600183930b9e147a005c3070007005c013800b000600f402a8b9700421e3c6268148801705b400b803d01ea02bc095802f08b6051c006860900160bb46b7895d12c223bc44e8815003602d414d8e19015608b43048e5b1c3200742bd8c9f0c3e004c336864103d60c4200dc017007a00bc0b6814700160bb46b78961102a257c680895d10ae0484304800d01ea02bc22d80ff017215ec02b82b7033600ac05b80230f1e00e464d8c93009a1d143a48289003602ac70d81ad0c820acc0ae401b81fe02e40b685cf19a63ab40298489096212a40448083029205d411b801b09c612f46e04023805e05b40a38609005603fc05c8d6f12c220544ab88af12be24a4095805d015605bc0118e1b0caa01cc31e8641035a01140a487450d7e191c68687e9051e11246e5405d816e05b401781470c12173c6698ead00a612c404484471826020c0a4863d02b6026a02bc16d002e002c006843f0f6202344648f05095210e402b82c70d7e01a429a805c801700340b6803d005e051c304801701ea1d743d6800b016a018412a863d05c6243464f806480c300f40178017015e002c05a801d0eba00340b681470c1203d4095845b056e021c33183e5005613744ae890d1e5e03044778065002718242bd85b7193e187c336858b0c820c5c0dd848d03ce05c2005c7ad02da00f401781470c1200340058255002618f438088c9168213fc21c400b807a051c00b80f5001a03fc05c857b0f5a05b40178609015e0adc33184dd114a243405b8b97023234c403080ab02de386c336863d021606f421281c900160cea030c7ad0f2203fc0b685cf19a63ab402984b10112111c6098083016200d40e18f9e80bf35bc3de860d157d01562228e01172d013e3068a090f7900866de8105015d005e00b80030fea00f4094808b015d005e01e80170156003457e8753189209cc35c8019006e00bc0c0816d028e05bc3fa86090252071c0dc8c3b13ba269c0308963016e07843d8881b11ba0adc59b822b0231005e006875318921ae401e8afd005e) (q (ReplayFast.packedGroup 5 0x1ad40a4802900c2013405a84891ca2183467485b5008d000e01e82b70016004c008816d007a001c05c80fb002a00440058013007a003c4098007000a1d143a38749001a000c08c8017025204440a486bf009a10645a74017807a003c002845b002e052401e8015002600440b680b51026258440a895d11de001c05c8005028e0a6c2bd8c9f035a00647a34017805e1afc20c807e80070044009803d12c6206c4ae8883000e02e40028333002e000c1068129029201e41ef82df0156006c01f83750856087a006c0090016000401e801502da004c00887490e8e003c00380b9000a00a40a4801f02320444094800d0039007e0008009002a05b40098011007a001c002802902921d243a380b90112007605581ad028d003e008816d007a18240a34007807a05b400a80130022001407f80b50c1a1af403880dd1cfe132410c87690d3a33a4244806115ee1a2a002c00b0022004c01e816d0002001c00280b9043603ea002c001007a05b40048011002a004c003806f0992001401c823900422cb45f480450ece1da405a89bd001e18342d9838719d22ec44af8489067a24a43224005801600440098015001200f4126816d000e01bc00e80b50c1a0e1c5f78e2f12ba257c2928495123634044948f1118f22d246bc82ab0512007c0e78503075e0ab41358119111a01dc087800501de04d405f8834803f0024008816d0026002c00a824d007a01bc00e80b50c1a0e1c4ae891b1e22001c4af8d0118f20a244948b49055638bc24a8bef0a4a258c4ab84d3056e06247a68269003e15f408388e9032604da00fc01500220934009816d0c82074a00ec9c50ed20072003c009002600540008011007a05b40378745000e02d4306838712ba246c75480b9003e00e4010c013007a000411c86a31a1a059c20c8b0f0b6601fc61387e9004e11ac2368056803f00f40008007016a1d1401082b7003e009a010c03d028e00240b680110026005401e8007016a01bc306838712ba246c75480b9099223bc3a28021015608247a380c5017601f462e814880430024009803d002a002c008816d049a001c05a806f0c1a0e1c4ae891b1d5202e42648e2f092a3c443868957115e258c3a480330ba6052405681e503aa014402785b101ce03ac09b401f82da002c00887b1010610fc09987e90c7a013a003c0010e8a008401e80070252007c3a2801c803f00f405c8147002a05b40088013007a01bc44a860912c238bc40a84890e5601a4055401d807a004c008816d00de007c24481470c1238ba003c03d002a0044009800b02da09343a487470e8a01bc22d801d12ba257c4b0891b1a0220540118f110cea) (ReplayFast.packedGroup 0 0x808500050006004800102da00540098011007a001c05c80050d46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477647 : (runProg 6 (evenMask 217) (s2477647,get4 s2477647 0) p2477647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h105 h107 h112 h113 h115 h122 h127 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477647 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3317,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3992,Z884,Z884⟩,Z1511,(R Z2328 u105 105)⟩,⟨⟨(R u71 Z309 71),Z3509,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z4073,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),Z2580⟩,⟨⟨(R u107 Z513 107),Z3741,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1260 121),Z1860,Z2753⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1404,(R Z2059 u112 112),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3352,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u115 Z928 115),Z4012,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1532,Z2348⟩,⟨⟨(R u1 Z370 1),Z3569,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),(R Z4094 u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1721,(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z563,Z3783,Z563,Z563⟩,Z1303,(R Z1902 u69 69),Z2782⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1420,(R Z2169 u122 122),Z3098⟩⟩,⟨⟨⟨Z162,Z3412,Z162,Z162⟩,⟨Z974,Z4033,Z974,Z974⟩,Z1565,Z2386⟩,⟨⟨Z431,Z3619,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u107 Z1774 107),(R u115 Z2678 115)⟩,⟨⟨Z607,Z3832,Z607,Z607⟩,Z1359,(R u70 Z1951 70),Z2804⟩,⟨⟨Z771,Z3954,Z771,Z771⟩,Z1462,Z2239,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3446,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1011,Z4052,Z1011,Z1011⟩,Z1608,Z2450⟩,⟨⟨Z466,Z3674,Z466,Z466⟩,⟨Z1184,Z4148,Z1184,Z1184⟩,Z1821,Z2700⟩,⟨⟨(R u6 Z641 6),Z3878,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1382,(R u71 Z1999 71),(R u115 Z2845 115)⟩,⟨⟨Z845,Z3974,Z845,Z845⟩,Z1486,Z2276,(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3998,Z894,Z894⟩,Z1516,Z2332⟩,⟨⟨(R u71 Z313 71),Z3515,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4078,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z527,Z3757,Z527,Z527⟩,Z1280,(R Z1875 u5 5),Z2757⟩,⟨⟨(R u7 Z691 7),Z3918,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1408,Z2132,(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u115 Z937 115),Z4018,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1536,Z2362⟩,⟨⟨(R u65 Z396 65),Z3577,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4099,Z1110,Z1110⟩,Z1727,Z2660⟩,⟨⟨Z575,Z3806,Z575,Z575⟩,(R Z1317 u122 122),(R u6 Z1923 6),Z2786⟩,⟨⟨Z735,Z3942,Z735,Z735⟩,Z1424,(R u107 Z2214 107),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z188,Z3422,Z188,Z188⟩,⟨Z978,Z4037,Z978,Z978⟩,(R u127 Z1570 127),(R u127 (R u107 Z2420 107) 127)⟩,⟨⟨Z440,Z3629,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u115 (R u107 Z1780 107) 115),(R u115 Z2682 115)⟩,⟨⟨Z613,Z3860,Z613,Z613⟩,(R Z1370 u123 123),(R u7 Z1967 7),Z2810⟩,⟨⟨(R Z791 u112 112),Z3958,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1471,Z2243,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4058,Z1022,Z1022⟩,(R Z1613 u64 64),(R Z2459 u64 64)⟩,⟨⟨Z473,Z3690,Z473,Z473⟩,⟨Z1202,Z4158,Z1202,Z1202⟩,Z1825,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u6 Z651 6),Z3898,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u71 Z2004 71),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z854,Z3980,Z854,Z854⟩,Z1491,(R (R Z2297 u41 41) u61 61),(R u127 (R Z3263 u123 123) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4002,Z898,Z898⟩,Z1520,Z2337⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3531,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z4083,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,(R u115 Z2626 115)⟩,⟨⟨Z550,Z3761,Z550,Z550⟩,(R (R Z1291 u25 25) u58 58),Z1884,Z2762⟩,⟨⟨(R u7 Z703 7),(R Z3924 u112 112),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1412,(R Z2143 u58 58),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4023,Z951,Z951⟩,Z1545,Z2374⟩,⟨⟨(R u65 Z408 65),Z3602,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),(R Z4105 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1736,Z2664⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,(R Z1321 u122 122),(R u70 Z1938 70),Z2791⟩,⟨⟨Z749,Z3946,Z749,Z749⟩,Z1431,(R (R u107 Z2221 107) u123 123),(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3433,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4043,Z998,Z998⟩,(R u127 Z1575 127),(R u127 (R u107 Z2425 107) 127)⟩,⟨⟨Z450,Z3653,Z450,Z450⟩,⟨Z1163,Z4136,Z1163,Z1163⟩,(R u115 (R u107 Z1789 107) 115),Z2687⟩,⟨⟨Z622,Z3864,Z622,Z622⟩,(R Z1374 u123 123),(R u7 Z1977 7),Z2835⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z3964 u112 112),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1478,(R u107 Z2257 107),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4063,Z1034,Z1034⟩,(R u128 Z1626 128),Z2557⟩,⟨⟨(R Z496 u43 43),Z3712,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1213,Z4163,Z1213,Z1213⟩,Z1840,Z2729⟩,⟨⟨(R u70 Z664 70),Z3903,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,Z2016,Z2866⟩,⟨⟨Z863,Z3984,Z863,Z863⟩,Z1496,Z2304,(R u128 (R u127 Z3295 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3337,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z4008,Z919,Z919⟩,Z1528,Z2342⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3563,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z4088,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1705,(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨Z555,Z3776,Z555,Z555⟩,(R Z1295 u58 58),Z1892,Z2768⟩,⟨⟨(R u71 Z720 71),Z3930,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,(R (R Z2164 u105 105) u122 122),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,Z4028,Z964,Z964⟩,Z1561,(R Z2379 u112 112)⟩,⟨⟨Z424,Z3615,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4110,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1744,(R u115 Z2674 115)⟩,⟨⟨Z590,Z3828,Z590,Z590⟩,(R u59 Z1340 59),(R u70 Z1946 70),Z2800⟩,⟨⟨Z758,Z3950,Z758,Z758⟩,(R (R Z1454 u25 25) u61 61),Z2235,Z3158⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3439,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z4048,Z1002,Z1002⟩,Z1581,Z2442⟩,⟨⟨Z457,Z3660,Z457,Z457⟩,⟨Z1172,(R Z4142 u112 112),Z1172,Z1172⟩,Z1810,Z2691⟩,⟨⟨(R Z630 u69 69),Z3874,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1378,(R u71 Z1991 71),(R u127 Z2840 127)⟩,⟨⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1482,Z2264,(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3498,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4068,Z1045,Z1045⟩,Z1640,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z506,Z3735,Z506,Z506⟩,(R u121 Z1252 121),Z1849,(R Z2749 u113 113)⟩,⟨⟨(R u70 Z673 70),Z3908,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,Z2025,(R Z2881 u64 64)⟩,⟨⟨Z875,Z3988,Z875,Z875⟩,Z1506,(R Z2323 u105 105),(R u128 Z3303 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3318,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z3993,Z886,Z886⟩,Z1512,Z2329⟩,⟨⟨(R u71 Z310 71),Z3510,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4074,Z1057,Z1057⟩,(R u65 Z1673 65),Z2583⟩,⟨⟨(R u107 Z516 107),Z3746,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1261 121),Z1866,Z2754⟩,⟨⟨Z682,Z3914,Z682,Z682⟩,Z1405,(R Z2061 u112 112),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3353,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z4015,Z929,Z929⟩,Z1533,Z2354⟩,⟨⟨(R u1 Z373 1),Z3570,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z4095,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1722,Z2647⟩,⟨⟨Z567,Z3801,Z567,Z567⟩,Z1307,(R Z1904 u69 69),Z2783⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,(R u107 Z2201 107),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3413,Z163,Z163⟩,⟨Z975,Z4034,Z975,Z975⟩,Z1566,(R (R Z2407 u43 43) u63 63)⟩,⟨⟨Z433,Z3620,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u115 Z1775 115),(R u115 Z2679 115)⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,Z1360,Z1952,Z2805⟩,⟨⟨Z777,Z3955,Z777,Z777⟩,Z1465,Z2240,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3456,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,Z4054,Z1013,Z1013⟩,(R Z1609 u64 64),Z2453⟩,⟨⟨Z468,Z3675,Z468,Z468⟩,⟨Z1186,Z4149,Z1186,Z1186⟩,Z1822,Z2704⟩,⟨⟨(R u6 Z644 6),Z3879,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1383,(R u71 Z2000 71),(R u127 Z2846 127)⟩,⟨⟨Z847,Z3975,Z847,Z847⟩,Z1487,Z2278,(R u128 (R u127 Z3247 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R Z3999 u112 112),Z895,Z895⟩,Z1517,Z2333⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3519,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z4079,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1694,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z528,Z3758,Z528,Z528⟩,Z1281,Z1879,Z2758⟩,⟨⟨(R u7 Z695 7),Z3921,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,(R (R Z2138 u41 41) u58 58),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u115 Z939 115),Z4019,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1537,Z2363⟩,⟨⟨(R u65 Z399 65),Z3589,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4100,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1730,Z2661⟩,⟨⟨Z576,Z3808,Z576,Z576⟩,(R Z1318 u122 122),(R u6 Z1924 6),Z2787⟩,⟨⟨Z739,Z3943,Z739,Z739⟩,Z1426,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z189,Z3424,Z189,Z189⟩,⟨Z979,Z4039,Z979,Z979⟩,Z1571,(R u107 Z2421 107)⟩,⟨⟨Z443,Z3635,Z443,Z443⟩,⟨(R u71 Z1155 71),(R Z4132 u112 112),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u107 Z1783 107),(R u115 Z2683 115)⟩,⟨⟨Z616,Z3861,Z616,Z616⟩,(R Z1371 u123 123),(R u7 Z1973 7),(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z792,Z3961,Z792,Z792⟩,Z1475,(R u107 Z2251 107),(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3479,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4059,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1617 128),(R Z2460 u64 64)⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,⟨Z1207,Z4159,Z1207,Z1207⟩,Z1826,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3900,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,Z2005,Z2859⟩,⟨⟨Z856,Z3981,Z856,Z856⟩,Z1492,(R (R Z2299 u41 41) u61 61),(R u128 (R u127 Z3291 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z4005,Z900,Z900⟩,Z1523,Z2339⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3545,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1079,Z4085,Z1079,Z1079⟩,Z1699,(R u115 Z2627 115)⟩,⟨⟨Z551,Z3762,Z551,Z551⟩,(R (R Z1292 u25 25) u58 58),Z1886,Z2764⟩,⟨⟨(R u7 Z704 7),Z3925,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1413,Z2154,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,(R Z4024 u112 112),Z952,Z952⟩,Z1546,(R Z2376 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3609,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,Z2665⟩,⟨⟨Z580,Z3825,Z580,Z580⟩,Z1322,(R u70 Z1940 70),Z2792⟩,⟨⟨Z751,Z3947,Z751,Z751⟩,(R (R Z1450 u25 25) u61 61),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3434,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4044,Z999,Z999⟩,(R u127 Z1576 127),(R u127 (R u107 Z2427 107) 127)⟩,⟨⟨Z451,Z3654,Z451,Z451⟩,⟨Z1167,Z4137,Z1167,Z1167⟩,Z1799,Z2688⟩,⟨⟨Z625,Z3866,Z625,Z625⟩,Z1375,(R u7 Z1978 7),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R u65 Z821 65),Z3965,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1479,(R u107 Z2258 107),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3489,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4064,Z1037,Z1037⟩,(R u128 Z1628 128),Z2560⟩,⟨⟨(R Z500 u43 43),Z3713,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u121 Z1246 121),Z4165,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1841,Z2730⟩,⟨⟨(R u70 Z667 70),Z3904,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,Z2019,Z2872⟩,⟨⟨Z866,Z3985,Z866,Z866⟩,Z1497,Z2306,(R u128 (R u127 Z3297 127) 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨(R Z921 u51 51),Z4009,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1529,Z2343⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3564,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z4090,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1707,(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨Z556,Z3778,Z556,Z556⟩,Z1298,Z1895,Z2770⟩,⟨⟨(R u71 Z721 71),Z3931,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,(R (R Z2166 u105 105) u122 122),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3403,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z970,Z4029,Z970,Z970⟩,Z1562,(R Z2381 u112 112)⟩,⟨⟨Z425,Z3616,Z425,Z425⟩,⟨(R u71 Z1139 71),Z4111,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1745,(R u115 Z2675 115)⟩,⟨⟨Z596,Z3829,Z596,Z596⟩,(R Z1343 u25 25),(R u70 Z1947 70),Z2801⟩,⟨⟨Z760,Z3951,Z760,Z760⟩,Z1458,Z2236,Z3178⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3441,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z4049,Z1003,Z1003⟩,Z1587,Z2444⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨Z1174,(R Z4143 u112 112),Z1174,Z1174⟩,Z1811,Z2692⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,Z1379,(R u71 Z1993 71),(R u127 Z2841 127)⟩,⟨⟨(R u65 Z832 65),Z3971,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1483,Z2265,(R u128 (R u127 Z3240 127) 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3500,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,(R Z4069 u112 112),Z1048,Z1048⟩,(R u1 Z1644 1),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u107 Z507 107),Z3737,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1255 121),Z1850,Z2750⟩,⟨⟨(R u70 Z674 70),Z3909,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,Z2028,Z2882⟩,⟨⟨Z878,Z3989,Z878,Z878⟩,Z1508,(R Z2324 u105 105),(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3994,Z889,Z889⟩,Z1513,Z2330⟩,⟨⟨(R u71 Z311 71),Z3512,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4075,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2586⟩,⟨⟨(R u107 Z519 107),Z3754,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1263,Z1869,Z2755⟩,⟨⟨Z686,Z3915,Z686,Z686⟩,Z1406,(R Z2062 u112 112),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u115 Z931 115),Z4016,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1534,Z2360⟩,⟨⟨(R u1 Z379 1),Z3574,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4097,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,Z2658⟩,⟨⟨Z568,Z3803,Z568,Z568⟩,Z1312,(R u6 Z1918 6),Z2784⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1422,(R u107 Z2203 107),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨Z164,Z3415,Z164,Z164⟩,⟨Z976,Z4035,Z976,Z976⟩,(R u127 Z1567 127),(R (R Z2408 u43 43) u63 63)⟩,⟨⟨Z434,Z3625,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4119,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u107 Z1777 107),(R u115 Z2680 115)⟩,⟨⟨Z610,Z3858,Z610,Z610⟩,Z1362,Z1958,Z2806⟩,⟨⟨(R Z787 u112 112),Z3956,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1466,Z2241,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3458,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1017,(R Z4055 u112 112),Z1017,Z1017⟩,(R Z1610 u64 64),(R Z2456 u64 64)⟩,⟨⟨Z469,Z3677,Z469,Z469⟩,⟨Z1194,Z4150,Z1194,Z1194⟩,Z1823,Z2716⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1384,(R u71 Z2002 71),(R u127 Z2847 127)⟩,⟨⟨Z849,Z3976,Z849,Z849⟩,Z1488,Z2280,(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,(R Z4000 u112 112),Z896,Z896⟩,Z1518,Z2335⟩,⟨⟨Z315,Z3524,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4081,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1695,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z548,Z3759,Z548,Z548⟩,Z1283,Z1880,Z2759⟩,⟨⟨(R u7 Z700 7),Z3922,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,(R (R Z2140 u41 41) u58 58),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u115 Z942 115),Z4020,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1539,Z2365⟩,⟨⟨(R u65 Z402 65),Z3591,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4102,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1731,Z2662⟩,⟨⟨Z577,Z3809,Z577,Z577⟩,(R Z1319 u122 122),Z1926,Z2788⟩,⟨⟨Z745,Z3944,Z745,Z745⟩,Z1427,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u127 (R u121 Z3142 121) 127)⟩⟩,⟨⟨⟨Z190,Z3425,Z190,Z190⟩,⟨Z986,(R Z4040 u112 112),Z986,Z986⟩,Z1572,(R u127 Z2422 127)⟩,⟨⟨Z446,Z3644,Z446,Z446⟩,⟨(R u71 Z1156 71),Z4133,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u115 Z1784 115),Z2685⟩,⟨⟨Z618,Z3862,Z618,Z618⟩,(R Z1372 u123 123),(R u7 Z1974 7),(R u115 Z2833 115)⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1476,(R u107 Z2252 107),(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3481,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1031,Z4060,Z1031,Z1031⟩,(R u128 Z1620 128),(R Z2461 u64 64)⟩,⟨⟨Z477,Z3708,Z477,Z477⟩,⟨Z1210,Z4160,Z1210,Z1210⟩,Z1828,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z656,Z3901,Z656,Z656⟩,Z1388,Z2011,Z2863⟩,⟨⟨Z858,Z3982,Z858,Z858⟩,Z1493,(R Z2300 u61 61),(R u128 (R u127 Z3292 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3333,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z4006,Z903,Z903⟩,Z1525,Z2340⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3546,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z4086,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R u115 Z2630 115)⟩,⟨⟨Z552,Z3763,Z552,Z552⟩,(R (R Z1293 u25 25) u58 58),Z1889,Z2765⟩,⟨⟨(R u7 Z706 7),Z3926,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1414,Z2158,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z955,Z4025,Z955,Z955⟩,(R Z1559 u63 63),(R Z2377 u112 112)⟩,⟨⟨(R Z417 u105 105),Z3610,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1126 7),Z4108,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1742,Z2666⟩,⟨⟨Z584,Z3826,Z584,Z584⟩,(R u59 Z1329 59),(R u70 Z1941 70),Z2796⟩,⟨⟨Z752,Z3948,Z752,Z752⟩,(R (R Z1451 u25 25) u61 61),Z2223,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3436,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4045,Z1000,Z1000⟩,(R u127 Z1578 127),Z2436⟩,⟨⟨Z453,Z3656,Z453,Z453⟩,⟨Z1168,Z4138,Z1168,Z1168⟩,Z1805,Z2689⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1376,Z1979,(R u115 Z2838 115)⟩,⟨⟨(R u65 Z824 65),Z3966,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1480,(R u107 Z2259 107),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3491,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4065,Z1039,Z1039⟩,(R u128 Z1629 128),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z503,Z3715,Z503,Z503⟩,(R u121 Z1249 121),Z1847,(R Z2747 u113 113)⟩,⟨⟨(R u70 Z668 70),Z3905,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1392,Z2022,Z2875⟩,⟨⟨Z868,Z3986,Z868,Z868⟩,Z1499,Z2310,(R u128 (R u127 Z3299 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3341,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z923 u51 51),Z4010,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1530,Z2345⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3566,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z4091,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨Z557,Z3780,Z557,Z557⟩,Z1300,(R Z1900 u69 69),Z2771⟩,⟨⟨(R u71 Z723 71),Z3932,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,(R (R Z2167 u105 105) u122 122),(R u128 Z3096 128)⟩⟩,⟨⟨⟨Z141,Z3405,Z141,Z141⟩,⟨Z972,Z4030,Z972,Z972⟩,Z1563,Z2382⟩,⟨⟨Z427,Z3617,Z427,Z427⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,(R u115 Z2676 115)⟩,⟨⟨Z599,Z3830,Z599,Z599⟩,Z1349,(R u70 Z1949 70),Z2802⟩,⟨⟨Z766,Z3952,Z766,Z766⟩,Z1459,Z2237,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3443,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4050,Z1004,Z1004⟩,Z1589,Z2446⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,⟨Z1178,(R Z4144 u112 112),Z1178,Z1178⟩,Z1812,Z2693⟩,⟨⟨(R u6 Z635 6),Z3876,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1380,(R u71 Z1994 71),(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨(R u65 Z835 65),Z3972,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1484,Z2269,(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3501,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4070,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),(R Z2567 u58 58)⟩,⟨⟨(R u107 Z510 107),Z3738,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1257 121),Z1851,(R Z2751 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3910,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1402,Z2033,(R Z2883 u64 64)⟩,⟨⟨Z880,Z3990,Z880,Z880⟩,Z1509,(R Z2325 u105 105),(R u128 Z3308 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3997,Z892,Z892⟩,Z1514,Z2331⟩,⟨⟨(R u71 Z312 71),Z3514,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4077,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z521,Z3756,Z521,Z521⟩,Z1269,(R Z1874 u5 5),Z2756⟩,⟨⟨(R u7 Z688 7),Z3916,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1407,Z2117,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u115 Z933 115),Z4017,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1535,Z2361⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3575,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1105,Z4098,Z1105,Z1105⟩,Z1725,Z2659⟩,⟨⟨Z574,Z3805,Z574,Z574⟩,Z1316,(R u6 Z1920 6),Z2785⟩,⟨⟨(R u71 Z732 71),Z3940,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1423,(R u107 Z2205 107),(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z187,Z3417,Z187,Z187⟩,⟨Z977,Z4036,Z977,Z977⟩,(R u127 Z1569 127),(R u107 Z2419 107)⟩,⟨⟨Z437,Z3627,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4120,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u115 Z1778 115),(R u115 Z2681 115)⟩,⟨⟨Z612,Z3859,Z612,Z612⟩,Z1365,(R u7 Z1962 7),Z2809⟩,⟨⟨(R Z789 u112 112),Z3957,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1468,Z2242,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3469,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4056,Z1019,Z1019⟩,(R Z1612 u64 64),(R Z2458 u64 64)⟩,⟨⟨Z472,Z3686,Z472,Z472⟩,⟨Z1200,Z4151,Z1200,Z1200⟩,Z1824,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u6 Z650 6),Z3897,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R u71 Z2003 71),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z850,Z3979,Z850,Z850⟩,Z1490,Z2291,(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z4001,Z897,Z897⟩,Z1519,Z2336⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3530,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4082 u112 112),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,(R Z2593 u122 122)⟩,⟨⟨Z549,Z3760,Z549,Z549⟩,Z1286,Z1883,Z2760⟩,⟨⟨(R u7 Z701 7),(R Z3923 u112 112),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,(R (R Z2141 u41 41) u58 58),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z4021,Z945,Z945⟩,Z1540,Z2372⟩,⟨⟨(R u65 Z405 65),Z3596,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4104,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1733,Z2663⟩,⟨⟨Z578,Z3820,Z578,Z578⟩,(R Z1320 u122 122),(R u70 Z1935 70),Z2790⟩,⟨⟨Z746,Z3945,Z746,Z746⟩,Z1428,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3432,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z4041,Z992,Z992⟩,(R u127 Z1573 127),(R u127 Z2424 127)⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,⟨Z1158,Z4135,Z1158,Z1158⟩,(R u115 (R u107 Z1786 107) 115),Z2686⟩,⟨⟨Z619,Z3863,Z619,Z619⟩,(R Z1373 u123 123),(R u7 Z1976 7),(R u127 Z2834 127)⟩,⟨⟨(R u1 Z798 1),(R Z3963 u112 112),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1477,(R u107 Z2253 107),Z3193⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3483,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4061,Z1032,Z1032⟩,(R u128 Z1622 128),Z2541⟩,⟨⟨Z486,Z3710,Z486,Z486⟩,⟨Z1212,Z4162,Z1212,Z1212⟩,Z1839,Z2728⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,Z2013,Z2865⟩,⟨⟨Z860,Z3983,Z860,Z860⟩,Z1494,(R (R Z2301 u41 41) u61 61),(R u128 (R u127 Z3294 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3335,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z4007,Z909,Z909⟩,Z1526,Z2341⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3550,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4087,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1704,(R u115 Z2639 115)⟩,⟨⟨Z553,Z3764,Z553,Z553⟩,(R (R Z1294 u25 25) u58 58),Z1890,Z2766⟩,⟨⟨(R u71 Z717 71),Z3929,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,Z2161,(R u59 Z3062 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z4027,Z963,Z963⟩,(R Z1560 u63 63),(R Z2378 u112 112)⟩,⟨⟨Z421,Z3611,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4109,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1743,Z2667⟩,⟨⟨Z586,Z3827,Z586,Z586⟩,Z1339,(R u70 Z1944 70),Z2797⟩,⟨⟨Z755,Z3949,Z755,Z755⟩,(R (R Z1453 u25 25) u61 61),Z2234,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3437,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z4046,Z1001,Z1001⟩,(R u127 Z1579 127),Z2440⟩,⟨⟨Z454,Z3658,Z454,Z454⟩,⟨Z1170,(R Z4140 u112 112),Z1170,Z1170⟩,Z1807,Z2690⟩,⟨⟨(R Z628 u69 69),Z3873,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,(R u71 Z1988 71),(R u115 Z2839 115)⟩,⟨⟨(R u65 Z826 65),Z3969,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,Z2263,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3495,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z4066,Z1043,Z1043⟩,Z1634,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u107 Z504 107),Z3733,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1251 121),Z1848,(R Z2748 u113 113)⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,Z2023,(R Z2880 u64 64)⟩,⟨⟨Z873,Z3987,Z873,Z873⟩,Z1500,Z2311,(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3351,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z924 u51 51),Z4011,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1531,Z2346⟩,⟨⟨Z368,Z3568,Z368,Z368⟩,⟨(R u70 Z1099 70),Z4093,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1715,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z561,Z3782,Z561,Z561⟩,Z1301,(R Z1901 u69 69),Z2780⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,(R (R Z2168 u105 105) u122 122),(R u128 Z3097 128)⟩⟩,⟨⟨⟨Z161,Z3410,Z161,Z161⟩,⟨Z973,Z4032,Z973,Z973⟩,(R u127 Z1564 127),Z2384⟩,⟨⟨Z428,Z3618,Z428,Z428⟩,⟨(R u71 Z1144 71),(R Z4115 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1772 u43 43) u51 51),(R u115 Z2677 115)⟩,⟨⟨(R Z601 u5 5),Z3831,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,(R u70 Z1950 70),Z2803⟩,⟨⟨Z768,Z3953,Z768,Z768⟩,Z1460,Z2238,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3445,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1005,Z4051,Z1005,Z1005⟩,Z1601,Z2448⟩,⟨⟨Z463,Z3672,Z463,Z463⟩,⟨Z1181,(R Z4145 u112 112),Z1181,Z1181⟩,Z1820,Z2699⟩,⟨⟨(R u6 Z638 6),Z3877,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1381,(R u71 Z1997 71),(R u115 Z2844 115)⟩,⟨⟨(R Z840 u113 113),Z3973,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1485,(R Z2275 u112 112),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3505,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4072,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1661 u41 41) u49 49),Z2579⟩,⟨⟨Z512,Z3739,Z512,Z512⟩,(R u121 Z1258 121),Z1852,(R Z2752 u113 113)⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1403,Z2043,(R Z2884 u64 64)⟩,⟨⟨Z882,Z3991,Z882,Z882⟩,Z1510,(R Z2327 u105 105),(R u128 (R Z3316 u112 112) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477647 ok2477647)
