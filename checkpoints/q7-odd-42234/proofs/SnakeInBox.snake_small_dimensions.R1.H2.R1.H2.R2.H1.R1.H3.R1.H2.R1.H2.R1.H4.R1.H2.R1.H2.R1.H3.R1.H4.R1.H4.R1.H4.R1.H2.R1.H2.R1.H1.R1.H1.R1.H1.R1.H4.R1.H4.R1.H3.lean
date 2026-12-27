import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2303457 : Store4 := (node (node (node (node (node (lf 1335443) (lf 104466222637210) (lf 8302034753247350751392) (lf 100066832859176)) (node (lf 12684894365) (lf 9445602264933595545776) (lf 61030076801067) (lf 138554169589866)) (node (lf 1035923583082487970) (lf 14832771277) (lf 9372026984762366017742) (lf 1035923583082487970)) (node (lf 1369155862660497448) (lf 423388948615282762) (lf 141304358904001) (lf 1369155862660497448))) (node (node (lf 13825851550) (lf 864795044787617948) (lf 15369543845) (lf 126456051843126)) (node (lf 10671579287) (lf 125358017413317) (lf 68727060930661) (lf 10671579287)) (node (lf 8560118009301034123400) (lf 16040714443) (lf 132507057856721) (lf 8560118009301034123400)) (node (lf 4026990642) (lf 123709890977997) (lf 3227927) (lf 4026990642))) (node (node (lf 819742003801809042) (lf 106115691405495) (lf 1908841) (lf 125357211287616)) (node (lf 864779649745649816) (lf 57180510822470) (lf 8855504637150434525356) (lf 864779649745649816)) (node (lf 11611234469) (lf 132506252353741) (lf 6577340466) (lf 11611234469)) (node (lf 104465886920854) (lf 69825364451359) (lf 3318163) (lf 104465886920854))) (node (node (lf 102815008792731) (lf 7084410014100092207262) (lf 7047028777) (lf 125359358771296)) (node (lf 56628003282983) (lf 120410416455883) (lf 132507192090855) (lf 56628003282983)) (node (lf 7449468967) (lf 14899789974) (lf 8523726910) (lf 7449468967)) (node (lf 3825541145) (lf 17114587343) (lf 1917034) (lf 3825541145)))) (node (node (node (lf 110512261243017) (lf 1548349) (lf 9445746396616225063072) (lf 123156577386536)) (node (lf 14832607389) (lf 9445602263833815416992) (lf 131407546245323) (lf 139654889193596)) (node (lf 468405150793670694) (lf 1695823) (lf 9372022478413690945710) (lf 468405150793670694)) (node (lf 106114751783081) (lf 121510733373595) (lf 141304224555201) (lf 106114751783081))) (node (node (lf 86321931657363) (lf 1564735) (lf 61029808365607) (lf 139650191573046)) (node (lf 14966579351) (lf 113812943986883) (lf 132507057873069) (lf 14966579351)) (node (lf 102816082665643) (lf 8781650092566125297862) (lf 141303419314385) (lf 102816082665643)) (node (lf 1499191) (lf 139103053766813) (lf 3309863) (lf 1499191))) (node (node (lf 48382269980697) (lf 106115691372719) (lf 7584161895) (lf 138551351017536)) (node (lf 11208532131) (lf 119311039013063) (lf 62129856929895) (lf 11208532131)) (node (lf 15906250925) (lf 1080987069898670284) (lf 8389492796) (lf 15906250925)) (node (lf 35737953558569) (lf 140202833862875) (lf 3187075) (lf 35737953558569))) (node (node (lf 120409073885339) (lf 1581121) (lf 132506789404841) (lf 138553498501216)) (node (lf 1324114369164197927) (lf 129207314784459) (lf 140203907735783) (lf 1324114369164197927)) (node (lf 12819243183) (lf 6510288921) (lf 141304358887615) (lf 12819243183)) (node (lf 106115288604825) (lf 436900847076180048) (lf 92369177608216) (lf 106115288604825)))) (node (node (node (lf 1417373) (lf 8389140541) (lf 59380608049250) (lf 131952670539816)) (node (lf 6375612447) (lf 111063963566275) (lf 130857723322538) (lf 6375612447)) (node (lf 101716168335525) (lf 6375989319) (lf 508967238012370992) (lf 101716168335525)) (node (lf 132504104607917) (lf 999920078253801626) (lf 1157563658807279808) (lf 132504104607917))) (node (node (lf 152834129723415) (lf 69823350956079) (lf 468430992672604198) (lf 125356808634426)) (node (lf 53330676293657) (lf 15503794375) (lf 139104127639725) (lf 53330676293657)) (node (lf 102816082649251) (lf 1513262256791076936) (lf 9445818464107210014896) (lf 102816082649251)) (node (lf 279253966913945622) (lf 1135030266232520860) (lf 3309873) (lf 279253966913945622))) (node (node (lf 119307280507017) (lf 140200686117023) (lf 7584161893) (lf 126457259802696)) (node (lf 95119098552483) (lf 128107132035269) (lf 69826572574767) (lf 95119098552483)) (node (lf 8707709976289488486564) (lf 720978) (lf 17249050813) (lf 8707709976289488486564)) (node (lf 4362543145) (lf 15101321375) (lf 1490998) (lf 4362543145))) (node (node (lf 120409073868947) (lf 106115691421873) (lf 128108474212521) (lf 131956697071716)) (node (lf 100617059377319) (lf 129207314768067) (lf 140203907735727) (lf 100617059377319)) (node (lf 16040452267) (lf 6510288921) (lf 140754603065534) (lf 16040452267)) (node (lf 105565532782744) (lf 123710025212065) (lf 109961363914776) (lf 105565532782744)))) (node (node (node (lf 148439304618014) (lf 139100906021037) (lf 15906709733) (lf 105565330604086)) (node (lf 10805829787) (lf 112163609419970) (lf 1941613) (lf 10805829787)) (node (lf 128105521225897) (lf 14966989007) (lf 132507192107185) (lf 128105521225897)) (node (lf 450611) (lf 6510321755) (lf 3244303) (lf 450611))) (node (node (lf 12282175639) (lf 69823216705567) (lf 130857454854310) (lf 138550948364346)) (node (lf 106113677893785) (lf 15503843527) (lf 139104396091597) (lf 106113677893785)) (node (lf 837765199746654370) (lf 132505178595529) (lf 9445818463007429755056) (lf 837765199746654370)) (node (lf 104465954168998) (lf 69825498701915) (lf 3195211) (lf 104465954168998))) (node (node (lf 7969822186296669536392) (lf 140200551866543) (lf 7047258153) (lf 139651399532616)) (node (lf 94569275629730) (lf 8560262142083443769480) (lf 69826438324271) (lf 94569275629730)) (node (lf 7449485359) (lf 14899937478) (lf 16980353213) (lf 7449485359)) (node (lf 466985) (lf 17114587355) (lf 1785946) (lf 466985))) (node (node (lf 10805813403) (lf 106115557105825) (lf 1049465172316979368) (lf 131956831289446)) (node (lf 127005338427555) (lf 13758980293) (lf 140203773485263) (lf 127005338427555)) (node (lf 8781505959783715651750) (lf 123709622395033) (lf 141304359002353) (lf 8781505959783715651750)) (node (lf 105016045559979) (lf 141302345474265) (lf 128653061865496) (lf 105016045559979))))) (node (node (node (node (lf 1597587) (lf 855787295844155546) (lf 9445746397716005191840) (lf 102265856147496)) (node (lf 14832378013) (lf 9445602264933595545760) (lf 495455339820105802) (lf 139653681234026)) (node (lf 1035927981531660455) (lf 15906513101) (lf 9372026984762366017710) (lf 1035927981531660455)) (node (lf 1369155863667154984) (lf 423388948615282714) (lf 141304358772929) (lf 1369155863667154984))) (node (node (lf 10134659219) (lf 1135012671898730668) (lf 1062977070777794724) (lf 128655075131446)) (node (lf 12819095707) (lf 1630279) (lf 132507057873125) (lf 12819095707)) (node (lf 8560118009301034107016) (lf 14966972615) (lf 132507057856689) (lf 8560118009301034107016)) (node (lf 458802) (lf 139103322218715) (lf 3277079) (lf 458802))) (node (node (lf 1253401) (lf 106115691405487) (lf 62129454243941) (lf 126456722931776)) (node (lf 1008894837821505688) (lf 57180510879817) (lf 9298226494919463764140) (lf 1008894837821505688)) (node (lf 12684992683) (lf 132506252353737) (lf 2072805) (lf 12684992683)) (node (lf 1515577) (lf 12913153249393756454942) (lf 3285391) (lf 1515577))) (node (node (lf 120407194837147) (lf 9371810785588751483038) (lf 132506789404901) (lf 126458870415456)) (node (lf 56628540153895) (lf 129206509478091) (lf 140203907735787) (lf 56628540153895)) (node (lf 7449600047) (lf 1777753) (lf 8523595838) (lf 7449600047)) (node (lf 106115288719529) (lf 17114587295) (lf 1966192) (lf 106115288719529)))) (node (node (node (lf 11275534473) (lf 4362575931) (lf 6913040483) (lf 125355600674856)) (node (lf 8117414157133615939732) (lf 13356277955) (lf 131407546245291) (lf 8117414157133615939732)) (node (lf 57178363076646) (lf 5436465223) (lf 1974385) (lf 57178363076646)) (node (lf 132503030849705) (lf 122610245001371) (lf 141303419248833) (lf 132503030849705))) (node (node (lf 10201768082) (lf 35738356244535) (lf 61029808136231) (lf 105565599039546)) (node (lf 14966841503) (lf 13490512067) (lf 130307900350669) (lf 14966841503)) (node (lf 129204361732267) (lf 1712209) (lf 141303419314353) (lf 129204361732267)) (node (lf 30239992635415) (lf 139103322218701) (lf 3195179) (lf 30239992635415))) (node (node (lf 101715094462613) (lf 106115691372703) (lf 62129454243913) (lf 139650862661696)) (node (lf 11476967587) (lf 128107132035271) (lf 69826572574827) (lf 11476967587)) (node (lf 12684992677) (lf 745555) (lf 8389361724) (lf 12684992677)) (node (lf 4362543159) (lf 123710025195679) (lf 3219847) (lf 4362543159))) (node (node (lf 102815008776339) (lf 292768064666533936) (lf 128108608430249) (lf 139653010145376)) (node (lf 96218610196643) (lf 120410416439491) (lf 132507192058063) (lf 96218610196643)) (node (lf 16040468655) (lf 729161) (lf 141304358756543) (lf 16040468655)) (node (lf 105565532897448) (lf 436900847076180000) (lf 100065759117336) (lf 105565532897448)))) (node (node (node (lf 1679517) (lf 106115557187757) (lf 59380608049250) (lf 138549740404776)) (node (lf 4228112407) (lf 112713432342723) (lf 1071986469458493610) (lf 4228112407)) (node (lf 128104984289447) (lf 7449862223) (lf 132507192107241) (lf 128104984289447)) (node (lf 132504104607913) (lf 120960977551514) (lf 3350935) (lf 132504104607913))) (node (node (lf 87421443301523) (lf 69823350956063) (lf 495453140528185382) (lf 126456320278586)) (node (lf 106113677910169) (lf 13893165251) (lf 139104396091621) (lf 106113677910169)) (node (lf 129204361715875) (lf 1513271052884099144) (lf 8892402629997261095088) (lf 129204361715875)) (node (lf 252231819058266134) (lf 1135028616763637916) (lf 3277119) (lf 252231819058266134))) (node (node (lf 119309428007063) (lf 105015911309487) (lf 62129454227529) (lf 128656283091016)) (node (lf 125905424130211) (lf 128107668906181) (lf 69826438324327) (lf 125905424130211)) (node (lf 1433647) (lf 753746) (lf 141304224653533) (lf 1433647)) (node (lf 4362543129) (lf 140202833862863) (lf 1523770) (lf 4362543129))) (node (node (lf 837756402579759250) (lf 141300197744829) (lf 132506789159081) (lf 138553766936676)) (node (lf 127005338443943) (lf 981897982156300482) (lf 140203773485287) (lf 127005338443943)) (node (lf 12819226791) (lf 15101272265) (lf 140754602934462) (lf 12819226791)) (node (lf 1531963) (lf 123710025113761) (lf 123155503644696) (lf 1531963)))) (node (node (node (lf 1433759) (lf 139100906021021) (lf 130307766132933) (lf 109963377180726)) (node (lf 10805829783) (lf 1026932878649893058) (lf 62129722712165) (lf 10805829783)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 141303419363561) (lf 6789194545579406164104)) (node (lf 483379) (lf 68725987057755) (lf 3260687) (lf 483379))) (node (node (lf 10671546515) (lf 69823216672815) (lf 1071984270166769830) (lf 139650460008506)) (node (lf 123705863938201) (lf 1035941177416278210) (lf 139104396091565) (lf 123705863938201)) (node (lf 1053937981860438178) (lf 132506252353743) (lf 811091) (lf 1053937981860438178)) (node (lf 104465954168982) (lf 69825498701903) (lf 3342667) (lf 104465954168982))) (node (node (lf 7969822190145161576584) (lf 140200551866527) (lf 57731139051561) (lf 123159932829786)) (node (lf 125355869642914) (lf 8560262142083443753096) (lf 69826438291535) (lf 125355869642914)) (node (lf 3154468903) (lf 14899937430) (lf 1153060608667254972) (lf 3154468903)) (node (lf 466969) (lf 14967070879) (lf 1835104) (lf 466969))) (node (node (lf 12684861595) (lf 141300197728417) (lf 1080992019110232232) (lf 138553901154406)) (node (lf 127005875298467) (lf 14832738507) (lf 140203773485231) (lf 127005875298467)) (node (lf 1450033) (lf 123159866572952) (lf 141304359002337) (lf 1450033)) (node (lf 103916399583387) (lf 123709890961569) (lf 131951596797976) (lf 103916399583387))))) (node (node (node (node (lf 1597603) (lf 103366643761306) (lf 9445746397716005126304) (lf 105564391079976)) (node (lf 12684861589) (lf 9445602264933595480224) (lf 495455339820105770) (lf 138554572243056)) (node (lf 1035927981531652258) (lf 14832738501) (lf 8855513644349823500462) (lf 1035927981531652258)) (node (lf 106114751783085) (lf 122610379350219) (lf 141304224686305) (lf 106114751783085))) (node (node (lf 10403111059) (lf 1135012671898730652) (lf 1892455) (lf 131953610063926)) (node (lf 14966579355) (lf 56630151028807) (lf 139104396091627) (lf 14966579355)) (node (lf 1400875) (lf 16040714439) (lf 141303419347121) (lf 1400875)) (node (lf 491570) (lf 123709890977949) (lf 3162407) (lf 491570))) (node (node (lf 396347555681869846) (lf 106115691405471) (lf 7047274597) (lf 128655746220096)) (node (lf 1008911880453079196) (lf 119310502125765) (lf 9298240007367613317292) (lf 1008911880453079196)) (node (lf 15906218155) (lf 1008921229322191048) (lf 2064612) (lf 15906218155)) (node (lf 4362543159) (lf 15101321435) (lf 3309935) (lf 4362543159))) (node (node (lf 102814874558611) (lf 9371810785588483047582) (lf 128108608659625) (lf 128657893703776)) (node (lf 1324087980348211239) (lf 120410282221763) (lf 132507192090831) (lf 1324087980348211239)) (node (lf 11879702699) (lf 6510288969) (lf 69826371108926) (lf 11879702699)) (node (lf 106115288719513) (lf 1843297) (lf 2064508) (lf 106115288719513)))) (node (node (node (lf 13423018121) (lf 68723839311931) (lf 7181475939) (lf 126455112319016)) (node (lf 1302559) (lf 13624713411) (lf 131407411765419) (lf 1302559)) (node (lf 57178363133993) (lf 6376005711) (lf 508967238281003088) (lf 57178363133993)) (node (lf 132504104607919) (lf 122060556427466) (lf 1157564759124345056) (lf 132504104607919))) (node (node (lf 10470203538) (lf 69823350956091) (lf 495453140528414790) (lf 109963645616186)) (node (lf 8191210140627843104918) (lf 127007083520195) (lf 130307900350637) (lf 8191210140627843104918)) (node (lf 102815948431523) (lf 62127843434569) (lf 132506789224625) (lf 102815948431523)) (node (lf 34638307581975) (lf 139103322218653) (lf 3309867) (lf 34638307581975))) (node (node (lf 101715631349911) (lf 140200686117047) (lf 7047274569) (lf 123158724870216)) (node (lf 11476983971) (lf 128107668906183) (lf 69826572574823) (lf 11476983971)) (node (lf 15906218149) (lf 6174736466) (lf 17249050861) (lf 15906218149)) (node (lf 3825655849) (lf 15101321423) (lf 1245208) (lf 3825655849))) (node (node (lf 120407194820755) (lf 292768064666533920) (lf 132506789388489) (lf 126459138850916)) (node (lf 100616656707747) (lf 129206509461699) (lf 132507192058031) (lf 100616656707747)) (node (lf 11745452199) (lf 729113) (lf 140203773386943) (lf 11745452199)) (node (lf 105565532897432) (lf 436899747296051232) (lf 102264782405656) (lf 105565532897432)))) (node (node (node (lf 1679533) (lf 106115557187741) (lf 6980149346) (lf 139649252048936)) (node (lf 6375596055) (lf 125907571876035) (lf 129758144315562) (lf 6375596055)) (node (lf 128105521160359) (lf 14027448523) (lf 141303419363565) (lf 128105521160359)) (node (lf 864788446912544936) (lf 122060489179290) (lf 3162383) (lf 864788446912544936))) (node (node (lf 10268893331) (lf 69823216705591) (lf 131407143297191) (lf 128655343566906)) (node (lf 123705863954585) (lf 127007486173379) (lf 132507057823949) (lf 123705863954585)) (node (lf 129205167055019) (lf 114912858317001) (lf 9445818464107209818288) (lf 129205167055019)) (node (lf 101717107859607) (lf 1135030266232406172) (lf 3227975) (lf 101717107859607))) (node (node (lf 119309428007061) (lf 105015911309471) (lf 62129454227497) (lf 131954818023496)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 61030076833839) (lf 125905692565667)) (node (lf 3288719399) (lf 753752) (lf 16980484317) (lf 3288719399)) (node (lf 532537) (lf 140202833862815) (lf 1572928) (lf 532537))) (node (node (lf 981871590655615122) (lf 141300197744801) (lf 1080992019110461640) (lf 139653278580836)) (node (lf 127005875314855) (lf 1053955576194228418) (lf 131407411994831) (lf 127005875314855)) (node (lf 16040452263) (lf 15101272217) (lf 1153061708313116862) (lf 16040452263)) (node (lf 279256166205636650) (lf 141302345490593) (lf 125354526933016) (lf 279256166205636650)))) (node (node (node (lf 1695903) (lf 139101174472877) (lf 15638241477) (lf 123157516910646)) (node (lf 12819112095) (lf 125357748953282) (lf 68727060930667) (lf 12819112095)) (node (lf 8560118009301034123428) (lf 13893198023) (lf 141303419363537) (lf 8560118009301034123428)) (node (lf 3959873587) (lf 8389369947) (lf 3293455) (lf 3959873587))) (node (node (lf 12282159251) (lf 69823216672799) (lf 127558852591782) (lf 109964048269376)) (node (lf 123708011454621) (lf 1646665) (lf 9298240007368016167116) (lf 123708011454621)) (node (lf 1053944579064430763) (lf 123709085556937) (lf 811059) (lf 1053944579064430763)) (node (lf 101167352037526) (lf 69825498701855) (lf 3178833) (lf 101167352037526))) (node (node (lf 7969822190145161560200) (lf 140200551833775) (lf 7584161865) (lf 128657491050586)) (node (lf 125355869667493) (lf 1663051) (lf 69826438291503) (lf 125355869667493)) (node (lf 4228243499) (lf 14497136790) (lf 69826438225983) (lf 4228243499)) (node (lf 4362543145) (lf 140202699612367) (lf 1867876) (lf 4362543145))) (node (node (lf 14832345243) (lf 141300197695649) (lf 1080992018976014504) (lf 139653412798566)) (node (lf 127005875364007) (lf 15906480331) (lf 140203773452495) (lf 127005875364007)) (node (lf 62126769446953) (lf 1794139) (lf 141304359002305) (lf 62126769446953)) (node (lf 105015911211163) (lf 123709890896033) (lf 138548666662936) (lf 105015911211163))))) (node (node (node (node (lf 13020446866) (lf 104466155389082) (lf 9445746397715736690848) (lf 109962437656616)) (node (lf 14832345237) (lf 9445602264933327044768) (lf 495454789460115498) (lf 139654083887216)) (node (lf 1384489) (lf 15906611405) (lf 9372026984762097385646) (lf 1384489)) (node (lf 132503030849709) (lf 122610379350171) (lf 141304224686273) (lf 132503030849709))) (node (node (lf 84672462880915) (lf 1135012671898615964) (lf 61029942616103) (lf 138550679928886)) (node (lf 12819095703) (lf 179225630408775) (lf 132507057873101) (lf 12819095703)) (node (lf 163831125229611) (lf 16040845519) (lf 132507057660081) (lf 163831125229611)) (node (lf 491576) (lf 139103053766861) (lf 3227943) (lf 491576))) (node (node (lf 48382269923350) (lf 140200686117051) (lf 57731273498665) (lf 131954281152576)) (node (lf 1008911880453079192) (lf 128106595147973) (lf 1957999) (lf 1008911880453079192)) (node (lf 12685025453) (lf 1080978823360118984) (lf 8389492828) (lf 12685025453)) (node (lf 466999) (lf 123710025195727) (lf 3252619) (lf 466999))) (node (node (lf 120407060603027) (lf 9371806279240076607646) (lf 132506789404873) (lf 131956428636256)) (node (lf 1324114368627277863) (lf 129206375243971) (lf 132507192090799) (lf 1324114368627277863)) (node (lf 11879702695) (lf 794713) (lf 141304358887647) (lf 11879702695)) (node (lf 101717107875993) (lf 53332690051153) (lf 2080894) (lf 101717107875993)))) (node (node (node (lf 13423149193) (lf 8389107771) (lf 7181492323) (lf 128654135607336)) (node (lf 4228128799) (lf 13624729795) (lf 130857723322570) (lf 4228128799)) (node (lf 97318121824421) (lf 7449747535) (lf 508967238281003056) (lf 97318121824421)) (node (lf 106114751766697) (lf 122060556427418) (lf 1157564759124213952) (lf 106114751766697))) (node (node (lf 1237015) (lf 69823350956087) (lf 495453140528414758) (lf 123157785346106)) (node (lf 1318945) (lf 13893181639) (lf 139104127639757) (lf 1318945)) (node (lf 129205167038635) (lf 62128917192777) (lf 9445818464107210014928) (lf 129205167038635)) (node (lf 279253966913945638) (lf 1135030266232520908) (lf 3178801) (lf 279253966913945638))) (node (node (lf 119307817394327) (lf 140200686117039) (lf 7047274537) (lf 125357748158536)) (node (lf 93469629776035) (lf 119310502125705) (lf 69826572574799) (lf 93469629776035)) (node (lf 15906349229) (lf 6174736466) (lf 17249050845) (lf 15906349229)) (node (lf 3825655833) (lf 17114603743) (lf 1376296) (lf 3825655833))) (node (node (lf 120409073901723) (lf 292768064398032928) (lf 132506789388457) (lf 128658162139236)) (node (lf 127004935774371) (lf 129207314800843) (lf 140203907735759) (lf 127004935774371)) (node (lf 12819226795) (lf 6510288969) (lf 140754603065566) (lf 12819226795)) (node (lf 101717040758936) (lf 123710025212113) (lf 105563317338136) (lf 101717040758936)))) (node (node (node (lf 13691617436) (lf 139101174472891) (lf 7248609381) (lf 102266795671606)) (node (lf 6375858207) (lf 125907840344261) (lf 130857655943338) (lf 6375858207)) (node (lf 101716705222821) (lf 14027448519) (lf 132507192107217) (lf 101716705222821)) (node (lf 1080961229026328744) (lf 1810525) (lf 3211535) (lf 1080961229026328744))) (node (node (lf 10671562903) (lf 69823216705583) (lf 130857454854342) (lf 131953878499386)) (node (lf 123708011454623) (lf 15503777987) (lf 132507057823917) (lf 123708011454623)) (node (lf 129205167022243) (lf 123709085573321) (lf 9445818464106941382832) (lf 129205167022243)) (node (lf 105015642742935) (lf 1826911) (lf 3293511) (lf 105015642742935))) (node (node (lf 6789122479188201341064) (lf 140200551866551) (lf 7047258185) (lf 138551887888456)) (node (lf 125905692598437) (lf 8560262138234951729288) (lf 69826438324303) (lf 125905692598437)) (node (lf 4228259887) (lf 14966907031) (lf 16980484285) (lf 4228259887)) (node (lf 3825541145) (lf 14967070927) (lf 1638472) (lf 3825541145))) (node (node (lf 981886983952621714) (lf 141300197728441) (lf 1080992019110461608) (lf 128658296356966)) (node (lf 100617059360931) (lf 14027432139) (lf 131407411994799) (lf 100617059360931)) (node (lf 16040583343) (lf 14564270233) (lf 140203706269886) (lf 16040583343)) (node (lf 279256166205636634) (lf 123709890961617) (lf 126454038577176) (lf 279256166205636634)))) (node (node (node (lf 1695919) (lf 139101174472861) (lf 15638241445) (lf 125356540198966)) (node (lf 14966595743) (lf 125358017388738) (lf 68726792478821) (lf 14966595743)) (node (lf 8560081976655523119240) (lf 14966972619) (lf 141303419347177) (lf 8560081976655523119240)) (node (lf 4026990642) (lf 8389402717) (lf 3326223) (lf 4026990642))) (node (node (lf 12282224791) (lf 96111964126363120197550110) (lf 130857387475110) (lf 123158187999296)) (node (lf 123708011454617) (lf 468422745127460934) (lf 9298240007368016167084) (lf 123708011454617)) (node (lf 11879686315) (lf 132505178579145) (lf 679987) (lf 11879686315)) (node (lf 855785096552431766) (lf 69825364451407) (lf 3277151) (lf 855785096552431766))) (node (node (lf 1269787) (lf 140200551833759) (lf 7584161833) (lf 138553095848026)) (node (lf 1368103) (lf 181425459019851) (lf 110620845065368920025317422) (lf 1368103)) (node (lf 4228243495) (lf 122060287819926) (lf 8523726942) (lf 4228243495)) (node (lf 4362543129) (lf 140202699612319) (lf 1884262) (lf 4362543129))) (node (node (lf 10805813397) (lf 7121298999747529801888) (lf 1925227) (lf 131957099724906)) (node (lf 819750800968704162) (lf 14027432133) (lf 140203773452463) (lf 819750800968704162)) (node (lf 1369129474381430824) (lf 52233044189259) (lf 141304358904033) (lf 1369129474381430824)) (node (lf 104466222637226) (lf 9445746397716005191888) (lf 139648178307096) (lf 104466222637226))))))
set_option maxRecDepth 524288 in
private def p2303457 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c21747878072079402d478586da0d3a3c1c03900b51e0610581f68eff06642a04745881a1d123bec17d0a1d1dee26385328ef3132c2af4777881a1b0a3bac45708291dce07d843e8ee303ec21e476f86960d3a3b6c2f507291dae269842c8ed306740d84767865e14323b2c4d3085d1d8e11581b08d57103424d86aa8ec3066c369475f833206c2243c2df090d1d76269873c8eb707543acc19b0416067a3a2c49b0e891d5607a81c08ea708242a5474f841e152a3a3c39f0a8d1d1622b84108e7f08a410482848e77127c2a347398932151a397c2110a951bee0cd81a08b8b12742a344df8032137c2ce85c10b89089614682f9053d088e112801104451bd60f186f381ea0482372c21f0de51b5e27680f908711b360f181b88d6f02f41d6840289870ae439f4461860e005c1d684c287e70c1414c4275856e09d421b836106a713b427582c1807e008213ac005056e10dc21e84ed01fd0776182829e835b0e541c68361004a0ea4039410d86b60b241b0409b8136029c142410b87521ada074c2b3052102be12685728127024c05785cf03b21cba049c6e5015e173c0ec83f306c607742ea80af0b9e09d439885cd005e0d9c2ed870f017e17641a58353021604341cb81550812100c1a183b7079e178c2f3855f0ac613342678093035a03a20eec6f5015e173c36685d708c20774017810b021a1b5c160815505461b642ec8361076e0f642f385630abe1cdc049842b01d11bd636686e586d6175a366c0af0b9e0774397802f0e6217341bb83670bb61c3c2ec834b0d9a02bc2e781dd04d209d43a3873b03d6178c1a186f106a6042c2e9839701be1b941e683fe8d9b02bc2e781dd07e61cba34ac2b106b90fce39885cd06ee02bc2e7802f0882117c22785e30bbe0d9c15885db086e0d7c161c4ed09d61bd2057c0af0bae1cc42e683f306c60dd42ed82c30d2a07540e385d50ba21b3439483510bca14ec20a85430bb91a561f983630e5d0fce01783f30e1e176405785d707eb0dac36c43f38bb602bc2eb836f058600bc1ae82a307e607540e385d50ba21b3416043f3815e175c1b782c3054602bc2eb802f0df61d3c3a985d0815f1cc42e68009005e0ddc161805b06ba0d6c157809f004202bc2ea869504df071c37d40af805e1cc42e6837700120b0c02d805900fe0d74157835b013e008415885df015e09d413481d5018a0fcc1e785e707ea09bc114822f037617421fac4410892178c0c5853702ea0482161c7310b9a070c3a242758e721d341fa87390e62173401781d50baa09d42eb875506ba0dd416185da8eaf03b40de475587ea1ce40e385d1005e070c13a85d705461d3c3a9c5df0ea303d40de46cd805e110422e844d0bc6177c07a8439037e092c36642758e6217341bb827485871ca416185e50b0e178a3a7c44d058109d639c81c70ba207542ea81c30e621734017800900b609d40dd43f58e720fd43a6c1d90b9d1d2e1e682af06bd0fd61b585d706ce176c1b1873903861cc42e6802f00120fd234ac5d104921a540df47398e721cba39fc4eb086d1ce61b187310b9a00bc1b3836b0bb6175c38785d90e7e0fd400485cf0e8e117c2f185850e711d1e01781a30216066406f81bd0ba10fd602d83f506b51cfe017870f0bb21d1c2e7834b0e6217340d1835303320e742e885e503ca161439f4749898e157a3a3c7310b9a1d160f387438df617423a0c0df035d1cfe2f1873b0ba91cf611785608e731ce42f2473b88be16ca39cc34b073a0d4a39bc22f0ac516ce0be810c8b3f167c2ef423f803208fc2cd85c30b651cd637885d28e6708b42b1473186da076c397c6e103450c3e186830e85871174161459f8dda17722c9c0190b26167a396c20f03ed1cae14582ba8e530e7c1aa42c3865e0b0a25ac4b5002d09be2b084cd0bc60d0c137472789b6157a137c5610dda09bc26384d30bba05ec2f0846d094614ca392c4b90a711c3625c870c8e471334390c40b08591c7e12081ba8e3b03d421c471b84ae080238cc3e10e2f13f42b74715856210da26ec4dd0ac11c4e0b98020861f0c3c2af471186e60d6a387c3c506b51c3625d80168e1706740d747098ac60c4c2b04707842e0802382c193050d1c0e207842e8e0308342a546ff87ae0bbc1ca46fd876e157a37dc19903451be61ed83608def082c0fa46f587a20082379c21d002d1bc60cd81a28ddf13342b046ed88161052375c3d906c11ba61cd854a8dcf103c36940e9803203a42cc85a78b8e169a372c1c10dc7095412980208dc314fc1a846df856210f22dac5990b8e16d236ec40f0a811b6e26985608db30d2c1a846d785820c2c16146d58816104a369c34b0a811b4619286ca8d9f04dc24b4485881a126c24246cd82ee13ac01046cb82ee0082364c12904051b1e27786c58af215ba361c49b08211b0612d83e30aed1afe038838e8d7b091410046bb81c606ba35cc307091d1ade1d380168d6b086c35446b38922125c0a782fd002d1ac61bb835c8d5f132421746ad85e21252355c45108251aa625884af002d1a9e17786a587ba0e32351c2350ac11a8610885488d3f0ac41ac42a985521a7617582908d3707f41c745978b2e006234cc19d0a811a5e146848e8d2b03c4010469383ce016a348c03906b91a3e07a843c8d1b071c0ea86188d171a2c33684490ce11a2e22284510cf1) (ReplayFast.packedGroup 6 0x13cc2b8445b88b62492494c03f0381246e177891a924f0934466452b850609fc295858c924b068c29e841492470f141c6492189ea205229fc39f11de14fc1b4491f8422207248ec5790ae5246e272848e92330e3448bc327091d023e04780910ac524560db8360922715dc28d85729223079401c871e921f00e41ba870e921b095c2bb490b8372070401c81f092130e7c2a54907873a152a482c25903fd240e2718590920311a421c48ff826a081a47ec311085923ee1cf872e91f305dc13248f7826a096410348f5873a1cba479c5630e120f0a478c22f0ddd23be10881a091db135c2ca48eb847a06c404a856291d307fc0b6813a87070ee42b183830452017c10048e7873e1e4a3bbc06f072a1234103445588aa1dda472c21703fd238e0ed81a091c315ec2b748df86ee0d6a45cc0bf080610141bc88b891bb03c412481be82c308ec0b0856091b704d424847af8f5e158246cc4590825235e252848e895b02841c744ab895a12ac00b48d58402050c103415b82b6049a469c25703fd23461c7839501120bec00b44438886102c2508410919f0f8427e8576919b160c3fb48cb8142010216bc47100120b5a357c40f0d5d231e10788c69193138421c48c7833607640d043bf877e157a462c4590f3d230e1a084089183064414248bf88a2182a45ec28302ce051c0cb41a5841e066c0d248bb872e1d3a45cc315068d22de163828b053522d6201840906320d1a459c53b08590cc62de833091630f441e68020915f126420b48ad89a215823b5c40f0ed522ae1ba8858915302fc0f283750f05229e1db88a586e61a7a451c37710b1228614682f90535227e24785530719227618e82f491370e340528392913303f421f489781ee06e22dfc0e30e150f0e2cd85bf0785225643d8600912721ec2e74891824a1242447c54f071d21460ce8850911b08a442b488b85ee0d12444c20d016209b2443c20f0df5221613785d086ab0d542ed8883873e1d3a38ac4670e290d561aa887b0c110d561aa85e49103033409c435586aa179a43fc20b103921f6325822b0c510d56378887b108e150c43e83550ac50f9e01c869486ab182c0ed85e906ce0edc01c836106b60a8c1bb860708ae0afc1f3835490fb076c2f481c30452215243dc1d90de11a561bb869490f30ae4010487780be0e3a2d0c1b102c216840184875865e193a439c671099619ba438c6450996191a437c0df0ec921b604f82848213037c084486b856e10fa434c685099a19ea433c31f0f8121960a580d890c70ac423384e1086d218626586a290bf198c266866690bb150c33a485b82f614421b4c369069d216601c835a90af079442ac0390375214e33f832f0ca5214611a81b0833f08240cf484f881a1502426c19b0a8116862d085989097102c2a0484983aa0764302484783b2071c30041d184160742422c3e110870f8c010484186320c8c16c483f826e12fa41ec6350c8a08ac0fb483b8c46127c30f4839813e030a41bc0f9087d20963fe848e8ecb103c3b247d58faa209241ac22d046a18623eac5630f361f52415c82b10671a0c24f867490631e6c31287790c4520be2648482905b0294039482b8d061e7c33a48298f86209e24f8410904b18ac39b86169047208c33f849f0ce1208e24e84a10cdd1c8e01e81ba8e0f083c2a445cb827e12422e4c01300e5131624785c70989170e06585c283a3066c0e8819e8b8f123c0a284968b87050406c41c9833a08ac0e486ba8b83110c39145b984821c1a00cc5c1003116de2e085b68b37170c2cd45a18b8e16822d5c5cb0b7116962e585aa8b3b17242d240198b3a00622cdc59b0031208620686d28fb7110c3ed481f888e1b5235bc5890d6d1fb60a087ec8f830be43e0481d8162074c136481b81120ed400a82269033002402d48178996158240ac2b9087d204e177848e817302e414448118a620c6c29c480f80120b62406c2ef0651202e1b98358901308ec2b04807864e0c941b0480580f20a0a401c2950521200605282008fff0d0420247fd894e12a400b47fb825e07fa2cac59500311fe60a2813a8fef0f3c2b9416182c605840d747f5893a15223f9c0bd05091f96219802f0fc91fc609a81fe8fdf08240ff47ed8196036a3f5c00900ad1fa606681fe8fcf13cc2bb47e585461bf41b047e3826e07fa3f0c3d90aed1f7e04c807901851f761cd85468d67162c1a18536897f081c0ff807b0d6512d625b84b4897b12f400a84be8fb7102c266842e8fb303d40dc47d78d4615843eac22d0c311f4e07d81c08fa30eac1d6801684e709dc13981b88443004c00a822088970cbc264844b093a14323e7c635041a19123e6c22b035d1f2e27882590ae11f261b2876e8f8f066c0cc86168f8b097c1f185728f87102c20686768b2b17242ca47c1851a0bd23dfc1cb03611ef62bb856f048e16423ddc40b088e10523dcc40f09a61e223dbc199038e06c23dac003004a1db239fc73f0ac11ece00182b700820d823d8c4f30add1ebe26384908f5b08a42b047ab8162077c02247a9865e0afa3d3c3b90abd1e9615183588f4708b42b047a188da14e23cfc40d082516662cc80188f3b134c2af479b846a158a3ccc57d015d1e5e24c83970a8d1e561cb854a8f2712842a347918992103c216478f8332067a3c6c499082116d615385b500311e2e266855e8f13)) (q (ReplayFast.packedGroup 6 0x19cc34086c30d0929ce14e82a100061722538c2d105fe0a822b2c56514bd29be163828b053929b60be864094cb208c532867294d704c40674a6984b2299e12d802094cb1a0424d86848acb1f0c20a8a410ac9298e2b18a618cea1a0c355868694bf19d451c868294bb05dc0b7849094b718540ec86150cfa1aec3144a578f86295a52cc58b0a69295e20a8a430ce9295605580a30721294e1aa863894a311045224a4f83361cb250ac6630c6628543214a4d8c6e191c333887f0bf5292e34286810c26189c33d84c91493103c4a649cf939e18224f4c24d13d1291e1db8a458ac620ae415868894871f0c2b08415148319bc269866c906720cc34448d9882a19b2419c6150cea20cc46c47c38f8619bc207866c947f22b41d88328947b0b4c1ac48c58cfe1844462867094770e7c3304a39881a1052225c61b0c4a188c310844b0c3928de0cc86ba946b151c1cf863e94671a1434086ab0ce528c620e829e945f005c1748824935f162c4d74a2d888a25aa26ac4c9081e112421640e181c2135421748c38b16230a515c189145309241434a27832611a409049e78a6a14bc0b2813f08de0652435c437087e119407f4843806e0082400c4a112c1050e05282071002050c09d4815902a159e1f089e70ad6159c42180fd038221ac1ab883693cf20541f083e313ce288e2b8825d0041279e40a83e109fe210a40ac9e7102a288a4f3ca0113ce097412f887893cf28042bb843512b1205640a857713d61f4c5078360902b097412f8569102a21e400389e7144b06dc21f4a238e32287c2b941bf807207940df4a2181e2070250fc25d143b097c0104a1b81e206fa50cc3d311c1283650083e31419285e076892893cf008415989e6942b21fc2fb46a1893a1a82509c0f50dbd24062748900942312743834a0f856e001a4f5c03f13d5283650083e1004121ae494895913d621ac00345f186da0dac2f8492984be24a2505c2b90dc5282601f824b0381281e125824910f128160b4853494070c9c05586ca940300f41b049ff89ee13d401049fd89d613b401049fb87c600fc21a836093f313a42c0857482730bc409c481581f6008427e881493ef020406049f581fa21e41b049f38e0207dc4f8c39710ed27be02e854a93db0e5c38049eb89fa13fc01049e98b2215ba4f3c84506c126e61e589b893cb139c0c5853291db136447649e388d224f23fdc38f071a01a417480168bdf08643fd41df83be17bc0e585ea83bf077c0e78618899f133c1df4133826600824f0c4ff0ae1277e07d80ed08f514a62948402842b0854109801693bb086c10c80168e1309040dc44df8ac21c2426f49db89ca139c01049d993b2182c227866c93b3111422c860c93af01a400b478383ce1e0a4eac1e710a9274e2b8882903812746343822f0c8d273e30e80e30cc527361cf873a93971aa424849c986b20d841bb8040938f0c844e2c3950dd60e344e1c07d0f51008e0118040900302ac40049c182ea03fa09cc495091e05c409c49bf863a0a3c17949bd874a0e3a4ddc00505da04ea4dcc2e9002e0e94031838e8dbf11ac36f49b789fe15da1a7c39906960d3a3d4c0a10f5126c605589b0936b118c21c42bf86d6115c15f49b3879a26124c1c473130526c6051838e922b245421f49af817e101a4d6c4ef0add26ae23985389353061c29a49a783220a224d2c5310a5e06441a087d10dca156a4d1c3151115268609f8194933f03c4366499d81fa10e2223c4d3088d209e206882693370bec17a4999872a0e3403e8072932f00441da49958c6e128431847a9804a01ca32dc72f0c8d114e328836588a60d943d4453f8cc6190c29f85f680bb0e7c1ce865a805b00d4016805c869303141ca838d00fa0c041da40c5862a0bdc1a4407f806e0d6a02cc0c5018e01fc0048058932704d425f499184ba262a4c7c3e1131b13e42b7498b89f615c24c4c1770a09261e1f08985855e0d62091c0090245260e0048120905305d40104503807e0d6a0ebc1d70345140623f88288763140400f8502875f0ebc00983b09303114c3b346e186da1b824a6c44f0f1123be206894c83a7074c477494589da25124bfc4f3087d23760f188dc910305b44404967863a259a499c0cb1265232e01288ca8dbb067436e470b846a1c2a14cc28d053125f6001807292f704dc2484979805e1baa4bbc0ed03711da6115876892eb0e2c100497386f60d624b8c57d04c125be12686cc92db08cc2b1437186e21eaa4b5c40b085d14fe0e9853e888f102c223878892d3038c0e24967851e0aea4b2c44d08592026268880892c7078c3ec44dd846213724b0c20d0a910c3618683130a19257e178838c8d1f11943474115887e10dc08a847c92bb132c39e46e183b61b840d0495b838204540dd4959807a07024abc071040925561cf85c492a701c41c941e183c2011a4a8c1930a61253e10f86a8929b126c24148ad826e12520abc1571159252e1ed806d071d25261838089002d251e03c80748587119c1588373086e0b0c1ac494588d203cc21c494384a215ca4a0c57d09fe24fe1278570927b161c0c985388f9b192431c87cd0c4d24ee1a1858b081107160cc81c5035d24e617c82f2926f01ec0394935898e10fa499c14102710d3e1b3834e9263020c061478f838e1e3a497c1e304821f62496c19b109d236e27b88da9257) (ReplayFast.packedGroup 6 0xbe451840f9825a07fc10482191585037620e81dd053e0a74112801508d6254c44d838d01ba001c1eb8a6b01f20082587c12d019d27464e88624961b190c11786209617194431e875d0c352c2632186a10cf12c1e09b8206960b29042af4b03804203dc535ca6b00412c062478ad10a0d2bfe07e81b895fb18340e8864295f7190c115862095f31a141cf866695a72b4c33d41dd883a077257bcaa90fc20c9415d4af58a962b861078ae094fb152c2a387cf093a18dc38086468dfb29f45798af109961bf23d7c1250f5d057e269876b0eca157c0af8311012e0f0a575c55f0ac616fc2698aea8dfb1bf41c64ae58fea1892418c83115ca18d2579c8930c6d2bc6449863495df0094003487d90fa18ea576c639073e18ba575c633045a190a574c22f0c552b9e4aa863695cb1de431b4ab5956a158208cc52b02320a1248cc2ef12312b360c2815095272b342af413382662a4a48bc2ef122d2a4e248882915252b8e1c7839307ba1f02563c02100ce2b1a570c2110c552b7e2718574900b01ec4024113822609fa41ecad7041e1fd441e41eb83d6015a56ec067000d2b6e140828503d21f7a56cc90908212b5e323822b0c492b563e3854094db29b43054ad3873e198a568c48f02e21252567c6310d46187a563cac7002d2b3656684cd0c4a1e6c31b4acd8c661e6c31040d181a2033a565ca5708e92b263a78636958f13ec562c12b09211d263a48a60958729942a48a32957b15dc55e838c95830edc5308abf8d2e157a55ec3210f812aee415883114a92ade3158ab5845e185a3ddc13309210b1e1aa86310c061eec31941dd83ba0a74169829f044a0e4c00982c7156d291655a8a44957303f40e04ab78f520d7255ac55f0b7e2a5c26985010cf52abe4158827948a209c41dc639046a189a413c83b046a209a553c6390cf61a0431384d30d45209e4138630907720ec30f4827904e18d241dc62310761e7a54bc631045a190214dc8a105360c141c64a918c7208b432445bf8c6a08b432241cd8c72184c3138649039a08ac2df4a5785a60b1c5544a518456190239dca3d0a961cec3e746978d2e133426586768d2f19e4269867e84c7107413145658c8a09c624e864684c7098c5538271051a125452e869703fa0e540558a9084e309c418282a105a629c452b8aa705160a34131856514a22a5c55483b1155e2ad4121802107ae0ca255ac10b043209940b78359070e0812557c253155d2a5e54b835894a3098c553856504e20c1415082d305160d64528825907ba008252bcaa7051a098c1388ab50216295c559c12f0929295e1318271060a0a842338a71154e0a2c1468ab3088208a452b4ab584e20c14150846704c62a9c146828b14e22acc1148441156a0e540fe86ad14ad2ad61318aa7051a0a2c5388ab30156294452e869709ca0082559c25904b600841ee84ef06511596055856495631b6c2ef4a5b8c52066452d4aaf84aa25f41ac465b8b8a196a556c3d915521b442b74aab89c61242554c3d906b12a9e1388aa5883a0772551ca5d025e124424a82ef0a0d2a862b0862309a6188254fc1ef05112a76311849d0c492a6e2e28646951f000c1788a8e95330e9400b4a9781560f5c389802102ee10fa53fc74f14fe151a54ac19b11c5099e00e826684c710741314a93819e001a548c32700412a3601380068adb15b448fc6390cd2192443f85fc8adb15b4317862b123e17b22b6c20f0ad916fe31c86270cf616fc3094a3d8c621c04320426384c609c451e80ab070a0f5c5458020947b09c418288b7147a29be18282a0948f2994502c547146520760bb8a048e8f0d5431a8631104e18e2133c01f04cd15b62a586690c9220742fe4565803a028c3e0839484c709c41128a6f14e207740018a8d0ada0e541ec80ab076e042c2b2802104c60c9c3a388238322208a2b2c441076e05dc0b9843f045215922b6c27103ba29c45378225045211042b68a47152129461db822914a12a4613881dd044a000c547ca8d07291b0e53285468adb000c546839708820e54055856b0ada0f743898021087e05a43e1853514ca151c3614a8d80fa028c0394271883a09c4112838d1406123a545c177091d09c620e827094ef1afc53b838c863f008418f895295131a04313867b0f72184a543c6890d061a1c4aa866a85330be414c4a858c7221ec3094a838ac218ec3418a110d0d104633386630cca1874208860895031cc42e64a7f8c6a127431b478183361e0253ec3550c7529ee10588e294f3066c0e94261803e098253bc28d000d29d6010803d0566001a531c68109a619ea52ac63505ff18c4355863685a30b4417f834484e308941c6827114aa25f61eb80208ebf0e4c357c071000d104607186ae84e309c4112822904860964129838d0d1a0edc04985630ebe18a2138c22514aa29c42088a6312fa098c010838d076e0c9c3a38587104609c42ad497d844a29544be4a63844a2954114844114c6291c1c64a63844a25f635280209047161c29a4411803608941c98411071a208c53983b702d205dc538822914c6110429a846708e616143e18355082a18c2411c01b049e15ac2ad822100f625f414f4411844a0e3453a8411076e1d1e1148a62882305cc0bb83c9088229dc3e186c3104610443a3866094ef29bc21f4a7582d205dc5388535088208a42b58a468d87))) (q (q (ReplayFast.packedGroup 6 0xd8220ec305004201bc3bb89bd11aa28ba182c4e71325059e0b385e68233090c08c416782ce0edc131c55f03c3178426985de82cf179c0f0816708da11bc0268441060a0e344b3826306b20d8401c837a84c711040b3846d08de2a2402681e1060a0e3c1c689670d7e0d641b0837b009e107c029841d0a5608242a58ad3073e098a20ec06f048607f4081851a87f70bac0104305872e11e418285e50a960824120836f040207fc0388389083a1fa442b81c106f600bc1fd8358883b04ec0b68007038206fc148802f07f70a8c20e876b07f511e600a8996860b0dbc1828a8886df0d9c3af43058bbe1ca4131c6090cca1ee430e41e182ce11b4237844103c20e344b3836106b20d8c1bd803904c619ac34488fb0c95098e2948b0d15120a7c3b28729139d07860b3846d08de11041cb81e1060a1a220f0c58f03c2098c114852884c7206c10081ff00fa0ed400a830113ce05c409d87e9121507861cb8a890a520a2c5868b0b0eca273c1b7872882cf11e4131846d08de11040b3892312ce0f941be836106b200bc1b181e1083a0fec0afc15f0db5059e1ba80bf02cd14a655885e088f3098c1c7806f08da248c4b386bf08de11041b08359005e0d8c1ba81f10082107c23c80df037207f4129851b819e0084280c2eb000d11e623c81e18c2a07842ff447987f61d9420ec60f03c217e21fdc60d03c217da169c67b0c2619244b48626844f052c113426385a60e841d2801708da11bc1fd835912ce140420f826287f70e841d280170322162c10a847907f60dd41208a9e85a7179423683a1074a005c1cb841d12ce152c145851b04520b4a28dc5010fde152a280c39500e204b4094800705660a8220ec3a1074a005c237804d06b20d841fc83f706ea1074053881d04ca008401e81b7083e2c3c34e8006883b07c41cb88d500e20e2446581b90522001c3a987e885a70b4c182c72f0c950b4e280856085430084037839481bb0d641ba87b2809b0374182841d009a0a8416988b706b1061e0c3810089db20d443e41eb801e07aa23cc3a507f60fe44608016882b1fdc1fc8aa885a30ff414242c78d121a14324867b11e2189a138c54b0a8e0a2c108827085171cbc3224263832208540a84203842a080a041c62f0e0218fa026c4ed07b2098c06e83870106042c23c841505a20134145841d15820edc53088310abe131c44c418782da25d2026c4ed058e098c06e83870106042c23c841505a2061c1d183a905160c1420e82a105a6119c02683b715d6179a026c5870dca0a141408839009a0d72168c2190d910b1e06e80830746042c1ee83df0af20b4401084f11351020e276847901ba0e1c1db8305072e098c1e283b50112020c1ec8415148e0a2c54382c70a3611945798a850b8a2bc228dcabf150d0b1e101816d02e210fc55f408381ba0c141e283b50112020c2768387076e098c22083d907b61074150882b08ce08041638a4489db03741c28ad1082911e655280dc882b0f5c1ed802086330e7c30e42f9873e199214ec1ff02ca0a0214dc2151142005a08cc18d0509037606e828d02320e32149c86f0371044e0f181130d99059e294840082330374146800302ce04641c9889b03ba24dc2ad841d07b2226c1c98a7305260f14560846b0df90a4e1db84410af2119c14e411987b20462112ca510c61046606e828d0726059c0ee889b076e098c220841d044a04645198a65105615242b187cf0f3e2a5a08cc003105a01e449b83b702320a4c530411988820a6c2c6811885370edc1e38021031209fc0f18aba844b098c06e8167051a226c0ee8393000624dc4168079083a0b1c008828b08820a6c234882b05f2163c112801f09da0b4418c42f9876e0f1c01084ed1132209a14dc3b70882291414d42c7876e105417c846708e60b1a17cc44105f211a43a344158b160f1c142838b831a008217cc44108f2064c13f81e3155d0a4e579877915e1059e1ec80dd051a10740ee889b05160e2c1498167076e11f423a83d7004203cc3a4843e82cf03741c58015051a0be420e8a7103ba226c145800504c6105428d897d09da10fc0b385510a69146e2ad851b11d210fa1c5c0dd051a0e4c03482f91136098c00b8219071607fa4ebc6450cca1eac2fc441581ba0a3420e81dd076e10524bac16702a1246609481fe91b3163456d48a182522b323afc36b0c991406269867b0422190a1c5c12912f90c6629a8167087d0896010819504490be620e8544844b0c64193853483bb226c48c8ad10041037606e81dd04c608941c5850105f203e21c5c0dd03ba098c3f1822503ba098c3af40f98a020e2c5838207025e04d400b8085000e03e418f483392ea2c023afc9750ebd14061c981fb092903e6054802681bb03e41db80dd1142107420ac441053b105452f429b8cea1a0c280868881f303e406e88a103ba0a7420e87c304c6110414d89d708e604b40ff8219029620cc20a88d901be2c3a20ac7c3082a2c1246cc7c31066290c2ae842f11b103e606e841d1142077414e8263158203e2450c29d083a07741318ae300de277c518847311421a9401084f1026203ac0c581789463107406e8a5708f1277e20e80dd159503e607c89d7871a0e3c17c89d692a711040968b0f03fe037c4ef821310cf179c34b8561161a1c0c14fc623045e191214ec1dd14ee219c3af4225871a) (ReplayFast.packedGroup 6 0x1bb611787b68d931f5c55a862a8d771f1c0d1453f8a7e23ba34dc78b0cf5183633c866d0cf62b4c3c945b58cea19f440f86148b4702ac436459b82de08022b2c21504860a12060c341080a0ffc1ba80c08a0f27742ad450183c625dc391800689cf082c0ea826a8897066c317441b9236106c0104139800a04e220dc4e70f750ff605b83fd13b629621d8c1e9017e0a221c3c2f10b8d0e1631987010c850cd631687010c790cb62b08229040d0ca61fc8358858f04d401042a985e20aa2013c5df004e0b1c2ee431f8b7a0cca172c3550c650b862f7810a859b04bc00b42c788821bb214fc10b0ff50a6e3d186308523085c2ad4079813201e4060427186860dcc1ff423d8c66134c31a423985ba08de11b8483081e194433c87670cc508de33f866510a614320afc60f0c461e2433b40278a86009a099c877149d009e01385e682270e5403e84aa806318cc30186351492185a013c02700620134220811302be0af42388a85046e08e41aa83c50832107c13881328473110415e8471046e2bcc0268633099a157c1db8419083e08e4099c13304770d84166835a846f2bcc3e38847112618cc3018617099a038c40488eb0abe10cc18885b482bf044c0188027009a11ec11b823b0832107c138847b02be08a44ad8133807a00fc003813305de245c4cc415f8336057a11dc04d0c6618dc2668419083e09c42b0855f04520edc4ad803d007e001c4cc82ef026508e64af879704e108de0188113004e08dc3e3815f046a17420afc56110d2083c383849902bd08de01385d28227009c018844103b211c411d85d30d2e2afc2b087a30452256c11c8237076e11041be89d5007a00fc4cc896706b20dec1f281130cf61a0432b83c3054a1daa089c22912b600fc01e874f0e0e0e5c1c787a9126e01e4089856484770df411d8697154e083c3518ae50c4508ee34b86390c5a18dc31a8617093a14342af8a83065e0cb411e823b0785076644985d28063009c018868908de18540ec88870c7509ee033838e82bf1ebc0fa4031804e057c251846d08de11040184213841e066c0fa4031950a00c42e98355121e21ec2f4820f152900c610980310c65084e1aa83c50426131c247896706b20d841ba88cb008722ec1c740318f8e211c301861701c61aec47581b3047600bc3f284c709b6123c2cd89670b460d741b083c506f6010c018404d883601320afc441004e11bc0af863b0d12231c30a415f86fa09ec33d868114a60f940af427b86fa174c1aa83e504f6231c0af860e84f721ec30642138d462252013c419004d0516109814503fd09be34b856081f309ec32b40e988de009c074841f0522096412b825b020609bc01080f907ba1a6c067429187b2244a13dc39f0c9909be18f86be81f3008428086a481d311bc013839701d216341378581103603e4114825705a61a3439786430c0a28dc30c426f8b1a1f2c0b3826f1036091c48983df004109be0b38a6901f1059e1ee89ac81f308041c3891281d311e41e4857f122615bc3e5825b09de0082013c543009a059c074826f04e2001c07c802684df22b409b826f05d20bbc24880d5002e141c0348a5d160d03e648b80f914ba02ac01040f9922e2c04178838505d203e4419402780e2107435f83951546297417482ef002e009c010427185e20a442478325160109be4568137019e0bbc24881750a0d03a62f381670d2e0a6c3d680e881d70e3c1c6806905ca005a074c41f01d209ec23881670d2e0ec40268441066a01a40378017053e09bc0ff80cf0412037c075802105c20e341cb830106520a8c2a584330cf509be034801700de0ec42208131019a0084170838d072e16341808329054609bc33d876b0d0109be13886cd04de112a14fc069002e107414f81ff04120b1c33d86810d0a001c172829105461e42163c00705ca1bf214fc069002e04ec0fd800702ca0b941c68291072e163415188d904e219ec0bcc6810f221a12074c27b08e2059c02680d712a62354038806f0d9208240fd8213028e05e4003829f058e03c4074429f8d2e0a7c078802105d61bf63ca838c82f30ec40bc80e8853f15844e887f5053d1b2646a806f00e207fc09480e98042001c17580e88cd70e5c29fc2dd0719107603886bf11aa08041ca858d01120bec1da427b82ce09ec14dc3b7157d09ee0b3829b04f61046037833591aa14fa14dc6970f5909ee20f816708f61a5c02684410f5a0a6c29f8069002e107419a8a6b1606037c3f48a4b10ce08242a58909072e104419e837307fe09ec2004335866a0b841578a3e883b1a5c3d6841d0a7f2344100441d80e201a4003801705ca0aa615582908537110434b87ad08f60ec402680150022235403882a9003e04a414d81ff028e05e406f88671606001c155841d06b10aa634b87ad11aa01c4154812d019e00840ff80df04262614157841d86c60ddc1b98361005e275c3b2853f0cf50aa601082a9000d059e237816712360c1420e802107b6246c182802100de19ac3bb838f040223540448a2e8cd708a412a8a5a883b10740b383db12360c140104027814e021c013441d883a059a325c58d0ff5163e52e87f08b1b0e8454c441d88da1072295c375135d107620e891b060a0084037839512ce0d64294c361006e0dea182ca5d0609107648d841d045229742b08021098e029c247851b92ce)) (q (ReplayFast.packedGroup 6 0x1dde27d87768f7f12ec41147b5951e257a3d5c1e314551e7e07e887889db07cc27641338b0204ca3cac01f1375026604c8946851b0a3449c477d829e2522091c1e902451db6251891a8e8f18fc322863d0e77126c4c0472d8a7220441a246cd83ee15da2c6c19d0c3222242f5456990fe17d2294c685099a1a22256cacf0ce911ee064800688eb0d6c1ac8967009910665208674817715bc2b98239131102be4918529009b0e344e18394806315f42b940278062009c074804d0176150c05742ff8eb6191211dc62f0c561eac2f641cf86420bd205dc8e1074615ec0e740af8062009c17f80bb015d073e1c68321131215ca057c0e9009a0bfc2188475015e073c1c7838d064210620e7c0af01d2013417f843108ea00c401383a7075208e40e740af81d2013417f84c708ea009c057838d06420e3416e838f047600e401787a900260bd41558aa906c6275c20f88ef08f502be05782fe88f719842fa87ab0c81107e33386470f5617ea17fc0e908ea013401880270ade15dc2be854f13620e3c1c682ff03ee106611d87a9004a004c4e482ab05e90bfe01380310ade153c2be80e9009a11d409c823b00721fec017898706c6275c17f875b0c8e1aac32042618c8a072c31141f7803a09820e7c23b0eda0ddc3da8040827309742bb404d8062150c02640bb8afa073a026c027009a13ec27c80e908ea1fec057c031004e153c0e740738afa15ba026c031004e15bc2bb854f0a9a227c1c7895f0d4e26c41748ac70f7601ca018c5e5027203a405d847b009a009c2208031015e107c53f8397071a0e3c190805f1312141420c81f6883f160c0e741f78e0e083c3e38a9d107a07da20cc3730476243c554803d03e20aac44b8006815f15dc114853e806300c431986370c0618d405784c9093a1df431540bb8bca009c0748139009a02ec2388419083e15a4256823913121414466817102d6088c10781510b1a0e344b38aa906ea1d1c3fa85c78c8e29e42fd44ad895a08e44c488cc8ad315bc2bb8583045212b429fc19b14fe27c439644ad8c6e18d4350862a894312742624431803a006c28240af8b0602ba081c3750081013609c80bb009a03a401384ad08f610c420f84a109f6040a218c4f905de10c42c6838c895b009c25084fb0176106417c84710272008439d87f7095a259c1ca838d014214a61fc870e895b0d8420a84ac8943009c05d841905f215dc52e80270f3e15da17cc4f9102504e609c80e90bca29fc1cb8af915a60be41c6849d09410aa601287b5072a0bec1c74239864a271a09cc2390176013401384f909f604e4238841f02070aa411d8021014200ec01f8007072a040c24680ce822711e408941398472009c27d84f9017604e40108479071a0e3c05087948273009c010873b02260aec2948af682270bc44af8113027108e611c85e489430b742624239804e03a420080bb088208e423884a10062083c56c4513855e2aa2018c0310c6618dc2648634894303a411c84a1055e0d24406423981d2144c2208a7f072e2be456982f9071a127426482388a2702ec07485130943009c2b784a10b21144e1778419091d1316207882e894313143f0443185de171a200c9e90aed073e0e78572817702ec01385730ade073e0bb873b0da2271c01040bb817619ec339840b004e073c2c186490c7203a421884750cf611041b98aa906b60a8c017842d098e15dc114873b00420974313819d0f7d02ee01381cf0b0603a405d840088ef144c53e82dd072e248a200c6790cda190c40086328177009c0e780e908ea02ec263844106e62aa415182cb8e42177205dc027039e160c21880bb0aed016e04e80a700b502ee0748475004e0dcc39d823b15520084165825d01760e5c23b8a3c81770e3c20087a90176232a23bc5470a962654250820d0c8d073e07481cf146603a40e784310fae131c5328547072e2be451d853f05f1073e0748591086211dc01384410fde131c27d85690fe219ec3398021081625ac21680df054618e41b086cd006e189c2fe819d0347073c0d147f181d211d421880270fde13ec3f887fb80420e3c050823a8fe30e5c3a786310c6e239c31746b985d21ae23b6c23b15521ea4155876c8fdf03a421887d7804e1f5c2bb47e5814615da3ebc591049e1f3e1288020898b093c3cf443181d211d426284308a2715243e78483099218dc4b08646898b0abc405443181d210c45328475004e08ec15789c506b20c841bb857713d2232c1c78397140910c6074802709f20bbc21884c5060e0e32218c2ef004e13e4247413389e2093c2ba40e98862009c2a183d9086204cc01387d701d2144c2b747d78a3e03a21c2c25b083a001a099c02707b204ca0b3cad3070904ce2188543004e244c01381670bca009c2bf82290fae0e5c0998aec8faf009c2c08af48ebf15e43af47b3841a25840fa8499112110c601387b302cd06ae21881ab0a811ece01385790a890be617c86808f5f0744307416787b21d4c0b3891309e21e7e39d80208f2f09742b8473b87b2029c05187950729127e39d8aed14760be424f8961139a18fa0e4c60b0c82072430f47958476146a3c9c0bd08091e260f482868eef096441f800680e72b74039475f89c615ba0eec2f103b90cd632b80f906691d4e1ec856e8e9300d400347478bf22a5431a472386ce17ca37ec1db0bd9) (q (ReplayFast.packedGroup 6 0x18d44e6863080170f6400f810b018a006c478824f004e23ec4c48829009e06fc4ac89990f82002c00f877301ee001a005c34912d20d641bd82d512de002a027c10b018a09ec027866700a3220c342404f821603141ec88f1003e154448284490bb6013c15486eb05461ca40bc404f81f203141ec801f021623c400d824f105205ac2638905089226244cc87c1009e20b42e481ce809f0f644cc82dd11f6009c002896912ea1bac1ac837b046e013c0288053093209fc0908865084503e606283d9049e131c478801f0036241422485db0f8603e421682a905461baa13dc62f0c722b9c31a40c587b2042c36280c509f615bc153827b04e50a9e00d801f0a9a1eea13dc4fb0aee15bc0b7827b14b909ce00d88cd000d098631e83650c8106b6317863106ca18b2062c10b003e0f641c280bb0afa15440d680c50cfe19e420785430cf204e4263868b085a0a8c375802f0072107a062c01f07b2042c0d68551070a02ec2be80c50cee11242a186770272131c3e1842d05461bac017803913ad031600f801b07b2042c0d6825d027220a44ac89990f82031416e84c7035215441c280bb0afa009c0a98261081e1124217842d05461bac1ac802f00720dec15e82d50016041c11d80e50b5216742db85af054e0c2c288875b02fd098647785430cd906b62f1810b07b20e1405d857d0036007c0d686650c6a19141308623033a08ac0d8802f0dd60d6c0e482bb06ee21fc2fc41ad82160e140d685430d1506b62a181ac8393000c4b441ad87b202ec2be801f004e006c13986c30fc205cc0b485df09921e4415181ad0dd60d6416e82a9008223bc028805302420722361c3d9017615f400f8273004e006c26385df0f220a8c0d686eb06b20b74154804111de01440298823039109ce00d801f0c6609cc3c882a30dd60aa44e4455186c60dbc554835b05561dca286c79103620a8c4bc43858216006c00f83d9136e13fc4a0822902e625ac3b9882d0dd60a8c15885430bc60e14429415188a205421c2c05f04e61e0431e87450c8109ce31687450c61042e12c810b09e21f82085c10b04b2006c00f83d90fc215cc41481710b2209cc2f185db02160f6412c83850aa215cc2c887e102d6006c45d85e1089210744aa879114960a8c3758359008207a4027827f04121e3a07cc4490f862994216850d05460cbc4e4883901f21b0a2a8c25907b2042c45d83850fc213c4482410b84b20f642b98551021525d615589c8920b198c33c867b12aa19da362c4f10d89042e0758905021525ae0018969087d09ee4e5855304f525a6147899886330c64380444b82ce112c33286351237220c340444b881e246c2258953873e2bd2328c8f70ca2115c336444b889615024a4c62d081a1dd221dc46b087521de00d801f10ee1f9a292c52502ca1242498c9310509246648c839481ef097407b81c0928f079c004818a927311643084937803a0bbc4cc424f849e15da48fc25d1441246618e828f10591f9621887e4903307a440c490584b22462075c0eb12091e3e3c786269237213431c491780160b52489c7e10ade09442c8490b92be0e3c15d80a10dd52426224844d0ca923ee2c880ba8ef70cac3bd48f7888a1134327427384e6234a1fdc3d9003e0ae43668a0107f5054622e864e8223063c13f811102a123c627f89b7049f15bc127859091d31c1c31548e18c721e04324469d8d3a008246ac8d50c911dce02682f5105a004c3d4443b81e610ea058c0b10be91b3627e86cc87f726641fd8773000d236605885ec90470084414882291ab18e4313822b123d234657e863287bb0f7438b48cd85e22662463c4f7092d22de037825b116d22ee12c89b69037042c40d48b78036207236bc6d7004122b609f813a914319241178626913f0c8c1938436903b207410348978d0e1a0c33a87450cb122560b681710871224609784a9092122264398674886b10d429941c58c7e071430e477386420c743b94887825a0812419c6190c4e0c64419487790a21c4c368843890df132c47748538cca19fc429866e8d3b0ad434e486d803e00741fd838c90d3066430f48678c3a186c4c0861e90a70d943294851887a20a421b484786420c7421b4443888617f241fcb090ced051e0ca813f028e07fa113c14d01b504c600d801f02e220a410381ff023e01a411340eb8d7e04c409480eb000d20f609784ab0929110e2fb85fb088617d2136c08f04d9068e31381990c4e068c2fe48398ce61a144c086568317062c078812082cf059c33d459b8b3608120ebc19903ad20d61ac835b12ce209a419c72f0c4d20c60d8885115d120be317863f14f617ca416c39513360e3a400c6230c3e188430e86251002186a3a3c6470e8e1902415c61f0c46126c31240d781ae108a413c8cb0729208e0b581208eaf00e43ab40818102030a409c3851025207646a813a85f3126424e8665070a0be4409c2a100410f7e1ef877784b615ca150c25b05410e163bb807111ed0a860378b0700360f7c1c282f105411dde27d81350eee0bc424b480f92c228d2406c1e71435202e127898a9003132439d47fb894629723f8c3790686203a392c33f0e49050e05581428e3313cc3a9892b0e3215bc1f1802102de125c52e82fd0e2626fc21f40dd856e037214ec2430539050e00d814281c3103c07047ef87b227123ebc58b1349) (ReplayFast.packedGroup 6 0xd601883d90d8e00d40278799008208e405d87e10452042c16e831d0dd60d64017803906c629344eb8a15099223bc154866080830f64027803104ae0104486404f806a00c41ec86c7003a002c0278239017625c43f0404f806a00c400e83d9009e021c15786eb1392232c35f83950a9e0c843a9408786f620d2027c031009e0ddc289404f87b200c436380351002013c11480870dd600bc3db408787b20c9418e810b0add013e01883d90fc201062b98321021500d601888cf057213f43758a2507b200c415c86eb07ba15f400e800b0d9a00d4020854f0d7d00d615c83590dd613f4363801d006a0ddc07b847d086d00c600583d90042013c01882a1010e009c04e825f007e15cc13f86eb06b6151408980d9058a06ec0e081e304fa040405680c900c612ac211409d810e00c402783d9001600840a88113039a0f64027800b004200c4150808702a2044c04e86f901420e3c1cb85d30e9e068a04ec3d90016008402780310542021c0a8809d04a209cc3f084c70226036401382a3035a03541cb81c5039e1124216853b0699073e3a7867a81ab0aac4a5838f1136001c050806305d212241ad8017058a035421141ad8c5e18dc57685ed0c661124459836882270a8401b81ad0dd6242c08982ba839b0db43914151809e00c41ec800b00420a84043809d04a209cc3f084c70d16054415186f901420e3c1cb81cf0e9e17920e2cac90d090546165860c81b30dec23a409d87b2002c010804f006209fc05382a10f6a021c37582bb035a2a02043c04f07b2002c010803105421f9c279824f04520944053809d0146244c38a835b072a0e3c1bd82e9076a021c0e281eb01be2402018c54307b2002c010804f043200c43da80d9014e1bac15d81ad0546097c128875f0d1607342638150839b0f640058021006226c42a7856e8063150c3f084c707b2013c06c875f001600843458031007e1bac15181c101be10cc2ef41678cf2114c3364031809e0f64018800b043200840b386f9006e077c35d416781b2013c1ec875f0d161f8426380310016086401082a302ce05440d6c03711bd05463e381ad105e0734216840b0c8205442b441cd95f628520d6c6310e4218ca0b3c0d9009e0f642b9800b0042153c48540d987b2002c02780210fce1c642a789b080a718fc130864680a306b431b404f87b2002c01082c9053e1f842b9805300a2009c2828515039a00fc375835b009e059c23c80d905560b14416842300da11ec0e040d98e560aec1bd8423000a275406c4167807e1bac14f894b157a226c211828f08f624a2027c3d9001600840e6803f0dd60a8c14f85730fc20144282858100a6131c16487c3009e0aac416806d000e285c4ec842d02cd013e3e1804f03da198c441867a83db23dc21641cd87b2002c010829f0fc215cc02885050b020b2402981cd0df200dc050838f072e2bd40d141cd87b2002c010829f00a615cc3f080510a0a16041648515004e131c15181ed041a0aac3b9882d06b601b41628377000e108c06987c7039a2bd41cf882e841b0a8c0b3844b0a76259419a41ed82ce1f0c21684450ce628ec51e405185920f640058021053e014c0f689f904f6083448d805112aa1792106c20d0cd10a7e05380a312321baa029c3d9001600843f0891d0a0a014c4f589fb0dd61f4c4ac8a0e80a7002c3f083d9123a14142b9857d098e0b2414f8773105a1bac02f82b10a861d1c16787810456014c56b42cf8c5e18d431b86310e7618b214fc00b0fc20f6448e85050ae6008415b86f90142223a10cc29f096204bc10c89570d5a299c3f180068593002c1ec802100de22dc002882c855319041b885f4854f0bbc27c8937072a019c41241cf839e18ba13fc577120615ca0e7c1cf0c7109ce2c08ade839f18c44738636838b1f1c34687cd038a06bc1cf81cf0c3103fe06680fe849f28743f342378d720ed2112c4f90ade0bbc352829f0aa604bc249410582460324082420d8c5e1994508866683db15dc2b984e90b21073e38086168393050409d4173833a213a0a8c2250c3d03de2b780f7000e03bc21f831d0217153c1c640f790da29bc34e40c5818a24e433840c588be22fa041c1510ce2115c32a40539056219a005c10b010605cc005805309f603141ec813902661f843fd856f01ee08a40b381c906ce187407c863e82e70d9c31740838016014c27d87e10ff60f6408580c5001613ec09c805302661f84114856f01ee059c01381690036007c0b981c9101e126420d8a8b0a6609cc445810d005e009401a838f03be0e5c04187010b1a06c430c41c989f61f842b780f7004e1ed411481330272007c31386730c9207340ce840b088a072c0d8802f0dd60d6c15d82c90f1a27920b9c3d909f604cc3f0856f01ee009c31c8aed0c561ce431781690036007c20d8a8b0a6609cc445832b021a0fb401a88d881f3067407c40f790ee147c52e405387b2002c27d80c5049d002e08580c507b2002c09984f102721f84114805302d205cc2e980f703920c6430c41c98016042c1ec805309e203143f08169026604e411485d302e603dc0ce80f912a618fa07cc20d13e503de013801b003e189c32481cd033a072c0d8802f0dd60d6c0e482bb059e0ddc0f6812080a70f6408580c5001613c43f08173045204cc00f801b12d620b402f89b5093e2382027c62f0c72))))) (q (q (q (ReplayFast.packedGroup 6 0x2761ab80a910a1021e44f885101520d72042c9c1087901c6206864480db21f42768ab680cf18dc31885c10c65017631f86ed0c39016e02e865f073219a202bc859037a06ec1e883cd0e25013e0cc86d2806b211c17a40338e3a1a3c12586d0802b00240f4804f0326289c0918021016600540a68141029604441bb805a802b00240c981e9144e048c077801501661bd4027801701b600cc23d82ad052a0b5403380350512029c042805680cf1474435403383d200a401940158026005419f80db052e12d421a82d480a707a400481050241013e0798189024100ce01980b30fd5010e18d8327080d0106421835a80772224256400b8082002c1e4803b131a010a026c4a90b9614c2021c0410076002c1e487b100160f243fb80d50042029c051870f0dd60e541b989668077010401d82ef0086002c1e480ae80870bbc27c800b07921b3c3258395070e1aba01dc0410076002c1e4804d00860b04029404d89f604e2021c7e704ba093a01dc041009e002c2c1857b10260f24029804d05e200ec31386190c2e010c01084fb0e0225841cb8499071e1eec577404380160f2405080668077002c2c1857b1026014c017803b0c9218ac0ce8043004213ec3f082290d1a06c2021c00b07920284021403b80a600bc0e58769001615ec40980530c6606640e5800b07920134178802f036206cc11480df01c61f8430184fb091a00844dc803b01a2001a029c00b07921c3c375837307f2257c15d404f8082002c2c1857b10260f243f3822909e6013c02986190c2e1f1c3d940538016160c2bd8813009e0f243f3822909e6014c31588e909321244092821280a71f1c027800b07921f9c11484f30f66002c1e4804f03961f9c11481b1005e1c3c1ba81d30bd9013e00583c90fce08a42bd85830c4e192431c81cb033a1d8c017870f07f202ec1c7404180160f240208053009e08e42b7404f8082013c00583c90fee0a7c010406793da0e3a029c041009e002c1e483df00a21fdc2b780210da22ab419086eb06ea209a028c2570ae501062f0800b0b0615fc020804f00a60144323849d11d10146028805f001615fc1e480670fca008411c87e1045201b43c0863680db12744b080870c65019e028800b0b0615fc1e4809d00420a7c050806d0dd6283c3e986a1019d014e028800b0b0615fc020804f00e201bc010806700a60c7449183971536002c027805100de0084038806700a60c7449183970e5e0102033c00b079203a2020c04f00160f2402087f70ade0a7c01086d106422ab411c86eb072a0dd412b88ca8083013c00583c90afe160c2bd80d900a21f94010806701920102033c00b07921f94038806701d3095c4868321064a1054491406780ce0a8c02940d9801615ec2c18649009e0f2406c863900a2027402f8021053e028403686eb141e1f4c313822b11c1036602780d900a201bc03880210572014a06cc00b0792095c48684fd08220082027c00b0792013c06ac7f702ee15ba043c49d00160f242e2866b0989014600583c9071e2464194404f801615ec2c1857f00360f24043890f04ba04e44db817512b201444cc82dd0192013c2e38636809f032441f84a1009d032631c864904160322028c00b0afe178c005857b010e0f2409c817111a6082406480510bc10326005890f0dc217f2043c00b0af6160c2bf80870192035406780d90bc1033e31b8ad7019d036624e85df081e11dc00540d58036007c00583c901ba1dcc38783751501033e00583c90c6e191c07c862481931a0431c86270c921a140ce822b0396032433d84490a19032632486270c7208ac00d801f00160f2406e882d0177017c47040878bc2002c2bf85830af60f2445d801b04b2107402982a300ce1f8426380870cf21894207842d0882113c48486110c8e09643f0816b0422066447185fb001204c2043c00b0afe15ec1e488bb0036096420e805305460144033c6810cf61354342405380160f24375810306b1014600583c90b8a1fd41cb820901d500d60598788806313c43cb402793f624a2005c00b07b200c401a805104721f840438401049a0a9c04e802700a6019c37587ef141a00e40db831505d6001c06c80bb019e04f409f84b70a6502ee21080d3122d019e1ec82390fc2093404e8027003a002c157831d05660c5c4cc838d072a013423c83f300ce12d42998423032a045c08781bc813b00741fd408787b200c40288239006a021c37f86a7126e019c11b408787b2021c375802f00a200d401882390ade01042c087e1045209ec29f87b70c4d021e028803507b200c411c856f008216043f0822905460abc15c827b0a7e2414484817880a300d401883d900a224342778321064a0e341ac839706c6178c04387290bc9014601a803107b2014c02884f90eda1ef2028c03100a2091c3f084ef0bc600c41ec803500a2091c3f08321071a0e5c04385e512aa1782043c66905f2151a028c3d900a60144375802f006a00c404387e10ae613bc2c8408784521edc419407388c610da028c0350062002c1ec82af064a0c7415c82b3062e1f843de838d072a091c074847907e601a402884b5084614cc069819480a700d42a2405180160f6400386bf08f204ec40d8956806b150c01a404f85fe18d2020c23903ee1f8201ac03107b21b1c01a84f905de089403987ef05460abc028875b00a5) (ReplayFast.packedGroup 6 0x243413b822a8287179414b8209001627ba039c10109d201cc486832302860082162c423108a0d6c4868361058a13bc395428b80160f04165828a8783002c2ec839d0cb50dc601c8a8086d307fc1ea820685a30b44248402980522a32198c571078215da190c3eb07bd038e07186548393002c2ec40b181621902065c0cb0391049e1b4812685270e6431f414b8b1e1254248814b06420aea02ac107089e07c4149403d807221641b082b7141621540e087d300aa0cc401e879e85ab0b541b843ed8af2084a1f5c94110890f7e2be89410e2e074a1eec0f5124209ec4b143d9845204443a0892082671604099884509e224fa099c581128604ca0d1c57d03450f5603d800087a703243e843ad84660f0a166cab901fa02ba164c2cd05910c6628b85190b1612e438686e5075a02f41428a03080909862c587ff0359038622780e1081e09843dc86db0f3a025c11f42d185ce123a13cc58b05a21b941d583410972101413c853485a3162c09e82d10e1a149c3f942d18682162c3eb81ad0a5a0b4209ec58b070a156c09e870c85cf04d409782e700420b8c3ca831885ff16243728103050202f417f42438b12156c20280bd0d5104461218110879f0cf40d843c9916222aa1e0c1970b2101462bd80eb04b201442b984ff032d00c62bc8031108a24743638a1e877f27f44da43b593c2065a109c2130f9600844228776873f0dcc15884670ee204e4015835c870f00642d840b983d202e21c2c7bf0fa10dfe24889a10a690de6010833b079a14aa18fc30f0b2a0c7a07fc16d01fd0da62d2859686cb06942e9422588161dfa05ac03906f211cc3f88947044a02d41afc2af00410d5e00788a8835b1b940d643538972156a1a4c2a700410d1624d8640866306d454643138b2a0cc216fc4c313fa2674010415588920554266830d0abd05563bc844902aa1bbc04b85930b7613142a3837f05bd0556266850f02aa1d920f0c1e10bcd08d61a5884a82671604109813282d30674351879b046a23ac18985a082930a240a4816884fb02fc13e41338266008219fc45d0ecd011e0ed8046824711ac158837702450cd62b8856f14ba2112197c3cd11550ca60f3875685cf04dc097803d00c20b9c00b401d8036007415d814a863711cc4a842a98e7e152214bc57f052e1f2c27782a8853f064c18d40cf819e0a7a18dc1e913050c660038016809b13842528491091e14c4297804d02ca0c5417b819500421b9400b855b00fa1af412e430b807e27fa0bfc15702fd0c1e0d2863a85ff063c00b42fd89a6120a17cc22913a9083e005820f13dd0b86234895085ab00bc08742cf8072070407e802106ea0a9a165c39d0cb90b26248849506420bca15dc6e303fd0ab6128859511da0efa154c1970eee008212cc5710ade09640cb41eb943207ac511417b82f614d2153c3d10a0509b6119826c85430ddc00489470f0e02cc42c884100410a7e2c58193068626aa14bc57f0f96065c2b742958a622044284427f83ce09fa091c35d06b200dc091428386020d1213fc0390ea109f61bc893a84f70924125802084e70ee43cd426585720d62130c72709b623f202bc37500ad097e0e3819911d5097627088c9009a2202128c3c112d9033e2ab80ce849f02fc2c580f280af079402b424786962b5211cc0bf03ca0a1a11bc31302b216520b5c24d03c60a02067c193068611cc0678539094a12cc25d870d08c204f405e83270b461b2c142411d89a208c42b040af876e0d5c057408f877a023c1f5403388ca00cc4b1405983ce0ddc02c40eb8af603ac4c881970ae50296334832f0d090146005805080ef02943f2406b82d61492032c4e11049001e0328006807b01ac003402b807a001a014c029000d000e001802a80eb000c03b4001800201d208dc36d06a1034e069811b023a11c4006422b879e1642112c0090d25087605e88b48437228434440eb9322097c07541dd8d1214a42b040f986b60d841b982ba81330dcc3a54025848223942dc8217053a0a04141880501f204fc00b871f12ee0094003813b013212bc17081dc80af00e402b41b7940e092c21e8123036e27d2028c25700a215c419384310a0a274c0b888d3040e086c012807484330f3c2b7421387c226b2077c0ef0dbd08361d586e483db007400d850883d715c4055856e83bf01f410041d38f9e15ca0e7c24d10ad0516183877d028907163e8821d134d06ce0c68a28836302fc1bc8408810b021421b41ad8b12156a0d1c98f13221f14010419787a6068a0b4c283051205a40cb41a387aa00820bcc1c106a610e2074c01d01d1058e248849705fa0bca0a8c1e30e3d053612988fe829708140ff80a304c90516100814500fa005a0a0c137040904f62c5879282730adc04ec359079a0d7404e835882630db42fd4087810e0d62091c89f10a1045e20b85dc822709140ff4111848a0082087c36106b60ac41bd403b881a00ea085c4a7068214ba082c0f508d22322081c5890dca0a0a07cc13f032d027e2bf83cf0ae901c6038864080b3002442c80390f06027c02c40f78abe058c2b140f383d21c12075c02107a62632074c01f04c9038e327849b0ca5036e206804e81b30ddc40c40d587321dba068c54b072e230a067c19308e61aca064c011025e272a05dc34b125902be49a855e81530dcc158835e81431f3431c819d0c4d)) (q (ReplayFast.packedGroup 6 0x38e265850f011629b2053c2b106e62294077846b07a222c409c835d08762bbc015817111f2081a003c6a90d6a1f8c10081ff00c2001c245813500420ad421b81150fb211f2046c5e70baa150c046822d0bc6038c2e98083045e08a409585f106d6186c05380390c0e21240e0817d0211092627b84f50376008416781f1007e1d52095c2290bde1b64095408d811a15820a0c02100de08ea046c5e301c6050412881eb011a083e4558a80811b131c04681c70ba21cc40b485d2828313441f285d706d61b64479412d84a612fa095c1eb03be0ba40ca819713ba005c171806902810236046825103d6077c08f823b053e065403480210d522b1400b411f83d60ba2071c5e10a86225c08f83f501c6193a093c8ab0be1047e2f184cb03d6077c09582dd023e23bc327411f8e8a1772071c40d023e1dd4071411f8106104a045c779102e132c1868097011503ce320866f0cea19c44ae861e81e329a427e825881d318fc39b861c81b3065412b8248819b03c408f401d802e2774096801d03fe07ac07482f50255022e0938484803b04b4443801d000101d603a808a81671ccc438855e81570d2c08d40a38166064c29c872d01e60c0405580a3019900b605980d880130ddc004802c836316240c7820d03620cf43724203825e2acc088820f04050c0e1ba8040838f071c2e8418f8b120ec42ad818f0fa10bee2478891032a005a020c8b10081095e03789db04ad005600a831a85e716240ef855a85e3157c3bd83e8843f064c3868587043d09961e68264802712c400940b98b121aa44a780b90d6e0624458414f817e12f42c4814f09820c0c17840138fa2162417880130606005a06cc03701b1053e0c7814f07610a7e0e2812a843f087c05c417f838a07dc0954157877a0eec2ae851102ae0e1c0bf4053832a04aa016c02d1031005614f8473032605d402984eb00290bc62c487d108110bbe2c38193127a12e438686e501710bb6034824885d7189c00f863885d3077c09542e7872e1dbc0ef41bb95fe0b040dd42e3845608ea153c8ab054e27dc20142df804227f444c42db83aa079c00b42d98b16156c3e883f107de0e140c8832704f60a120fcc06f03f208ea147c33b03ee101213ac3430f4101fe1b1807f0be107ee147889c80f707ac095823b00f61ea43888361051e259c15c82f4806b031c11d82fb0069057601086d7112a0b62042c08504ea07ec16f412782ba049a168c21905a10b66115820685af0ccc1f4429d85ba04aa140c24103fe1c2414e82810fd222b2168c1fd002d0b2e2cb85ab081a121a07ec94504a603f40f881b88523161c14842838b0e085c16489e30ab613ac14141bd83f606f401042c98b0e0b82162c647068a1912150ca1f09fa159c15c8914852f15ec1da8572804f13cc2bd8a19004e24aa146c54106960722145cae1120e072213bc1db0dfa06942fe41838e260efa0bfc17f0305095e4bd82d082ab12740aa405184ae0142008c0111079096e1be83b280030df4000407586fa01d2124c3930bb108ee1c785d884571abc2ec422395ba176210ec2eb0bb108661d485d8841f0e242ec406380c61762034c0690bb101be03785d883fb0e9c2ec41fb87b617620fcc3cb0bb107de1e385d883d70f142ec41e7874a17620efc3a30bb107561d085d8838b0bbc2ec41bd87ae17620cbc2f10bb1065617485d8810b001415b80848227073411d401380260872044c08903bd0076089801c830f11cc150416f8b12071200ac46b002905b6124899e80a30a5c02840cf8b12033a0b2c3990f91058e1b989b2826f04dc173414389d226d209fc57b03d504ae1c685d8819b0e442ec40cb83aa1752063c3950bb1029e45588b101e200e40f381bc80ef00e440640738d361a12035c7490d6100a63a4802880b7102c0274059839a01641b7400b8016176457086e9041e18ba001c05b0006151202dc4a50af2138c19a402780161ec405581970e2605bc4bf88c7051e058a001c003004715fc27182188007138c251848f05ba009c19a85790006008c0b78577076e002c2ec805b06960e02011c4e30946009c247802300ee002c42289330aee01ac14680210846029c231851a80d7138c2bb84a3004e123c0118133063a07dc01c836080471b044bd81350042211403940038946138c19a85790266123c013800b000615dc3fd806b04ae096c0fe81f90042031c176831d05c60d841d782c90046022a035c4e3000615dc11484a3066a15e4099800b00b615b2001c4a309c60cd42bc8133091e009c00583e3108a0f842b580c7026a01ac095816d019611b429983af05ee0bcc00b8223000601d404540cb934614cc23781f10ba606e402d874f11a901de236800b02660ddc03b82f7062a26fc14682d70b86108a03bc3770a66059409f819500120b6416d82af051901ce176831d0e920d82013c4a31555007e2a2801f11a6095c1b881c102da032c3f487f9004e01cc07a895b0589009e00f88d304ae0dc40e087e902da04ec06587f90bca009c0c381510515009e00f825706e20704469816d004e233c0104027803e009c38d401f84ae0dc40e0801f019a05b40fd881c803f050c12b820706e2070400f891f01ea054403b8331100e008200fc14306e2095c10381c10016009c1b4822b003e233c080402780ee009c360422b84ae06ec0e0882913a6) (q (ReplayFast.packedGroup 6 0x164024c9d90b3d00f6002803d01aa176a022c543007a007400c80050bce01141a780e8808b071c23f850b077218fc330861d0696066411785410816024a01ec5d5003a0064442806d094a095c01e81fd01b100f60a689dd0402081412a812f0042005c0e2821905d900662a185e7007a006400e850b000a03dc022863f05260d9c0b283e9011e0c7a022c03d000a0064022834f0cc9011607b855f003a142c15684d70b7a01541cc836702ca0b5a01ec01904c617542ee8019008a1ccc00c801d000a158c114803d059a06f2022c7370ba1006600c80050772176a00cc5d5009a1f0c02283bd07760edc0658367110a017433784190cda158426e8229003216a402789d913aa17d40588048809f06a4216870305460394027836080bb011402683bb077a07842f087a30ac208c400c85ad0bbe28b40ad82ca809b01342ee403d807a01741f380dc80bb043c0178112807b00f408780fd007e27f40108715057225ca026c005076e22140268a8104fe0f9c1aa80dc809b00f45404045800a18fc3328661008a198c22286db046608c41e183110ed5011600286610cca18fc06580450eb218ba022c0cb0c7e0edc0228561045208cc118822f07861874184830f062200f40dd82bf009a07c2022c3b709ae13641e18091012a017401e85f3039a011200ec5430212150c2ea8055003a00142f3805f00ce1e8c31887a700f201ec0de813509ee04b203dc03d05aa17d203cc73d0c3d019e2f184510196249202fc4c7110a017c06589250bb9017e220871d0189015600285da809b284c326401d8a8604242a1801d0bc6179c2ea804d0eb618d2026c4cb0f46295200ec543000a00742ee85e30936178200ec1f30bce038c2f3801d0cc219c443980f3067e03d436f864e803b178c2288416800b019c0028543094a00742c2805f06c60dac026805500f21904321862b08161d840ef81eb054e156a03cc05f00da01560338005094a01543e88559025e052a02ac4a5060a0d8c2c28054809b019c002801d0b0a042c082804d08ce174c31e81d10c0d017e2ea8067000a017c036c75b0ba5017e36c812a80ab156c4ee834111620ffa002c0050bcd013e01c8054800b150c002804f003a019c2cf89d90ca21b641b6805f088a02d42fa405f816a17da002c04f0f860074033858503be07ac08f823b04e222ac16e8967001a01e41b0828f080a00fc010834105ea0014036807b0ab6126411385210a4e0334468805f05fa1912036c1df0b0a016c283405f83be2bac1db823b0ba6017c1168780809f0074033806d009e02ec1cf834b018203bc3378631152e1e8c105819b109a12040fa40ef8696037449687ae81bb252431a40c184fe17c436c40bb81761912027c06d0b0a077c02781eb023e22ac11d81fb00f20d84147803f05bd01b62c280c1045201b406e81f101fa06e40dd88b1028e03ec19d84eb103a14d403c85550809037619782ce8183158c1db820e80db11a407a817880b704740ef870d0aae01a42cd80ef0475007603380c10272150c00e86290cfa016c33a401d80ce030409c801d0c82186402d8642803b019c0608139003a071c23f850b01ba01b43e380ff0c3e08d431040ff81261b2441881af085610a4213834b035503762e881c7045e12942c28561098e22443e881168183019c00e84a50b0a13840858863092201b4092854304ba11a40e380c10c8218f422d86048183174c3e386f6812709440b084de803b019c00e8093027203fc2a18093003a01b4550809300ce04e400e87c30d920d2c34c823c8127007403680670182024c31486830c760d2c0b9885c8127150c06087c70126187c410862281271f1c0e384250a1623ac0b084df012602ee32080bb0c55024e0e580dd0a7a024c41840dd869615040ce85d2818316140ef81eb023e08ec02781fb01ba0d62027c22106a5007603380c10c521a0c0cc801d02721b9c33e401d81821a0c2a18675081a18a4027801c8183019c2a180c1027217443e1804e827316140ef81eb023e08ec1388967015203761b08375119503060338543003a0374060864501b61902060c22f0181037616183f50c35030621281c70a1609441a581990a82058426f840d0bb90076033858503be07ac08e823b01ba01a411580c1003904ae252858503be0364283410b89c212942c288db11221f442ad89dd0682042c234837e823b077c0fc41178ab608244ee826b068205ea033c54300cd03fe31486830cfa18ec1a586dc8167275412983c880cf019c2ea40a983d60d62033c0670bcd029e07f80a909ee22c2046c1eb06b5019e053808d0166045c1b9811d0f46157c1db80a90f4a019a054c0ff061602a208ec09d098e03fc2cf41178faa0edc04e88a50b3d029e2f3808d013a167c059808d014e03fc26387ad049103fe15888990239029e04680b3014e0ac404e80ff098e158411785d081ff10fc07f84910932045a04ec37308821a2c158809c81df07dc01040b3811a03bc0598a60823b22c445240b3823a02cc32286ab0c8d02ce09586ab0c6a16fc05988a704dd04ae31b87a30d2e18dc45380b2823b1904444829a81df298404680ef02131a2c2cf40ef83e60af41f280a7018a038c162884901de04242d9860e8213132c24d8817023a29b41198511061e0c4a077c0c50cfe28e433840e3818a231407184170cdd) (ReplayFast.packedGroup 6 0x9042dc804500d201bc0f2870d01860a44142819105a1009e002821700b60bca00ac543000a001c2c38027043e00ec0168014804f001c0248027008200ec0278051097600140c984730b0e1c94372804b05a222140f1816d051206f43ef823a80a300140c984730b0e1c94372831b052a156c0f681771261013e002819308e6161c39286e5094a0c6c49e89db0136168c086403b804e00ea025c041069607341a8404982660012020c0270082001a022c005042e0a02020c005019e00ee328859e804f01140038469000a064c2c3802702460ac439286e5007627f429b843b0672008201dc09b0b46043a013c045000a001c0c984690082009c19085870092087c17782830592268c3e384c713fa028c01d86750d06036c314403b8076198430f82730c6100ee1a5884f007501261b78005032611a4020837b0db2009c2348945010e06f415b810f119600d2022c005000e11a40678945098622c4010807f0db2001405b81df04760984031870c8083078c13f800d0de5009e002858709c2129417040078a86011400380c50b3d001e0028007004e249c00287990afa09342b8832700820124218850500ee06243d5808102d501260d18004804f011400380490f86009c0e44049800a15f44c7880b108a074a022c00700830c840024007800e179a008c203038a0042003c543000e178a01dc7a70cc90096002824111c9001e0028885004a001c134803b0cc20104318835510f609fc345866d099a1e2c1db80390ac20d6c0ab837710e901060128041110900ee0128885000e0114025803b06a900b601c8049005a23741af403b84fe00ec1db804e807700e442c836106ee0a8c01d404f85f2158a025c885004a01042e9404986ee1a42022c025110a001c00280410c5e0d5413f866310be1f6c2b080df045206fa020c911000900962ee8025007b076c2e6403b8b82059a012c4511249006e1aa85d280270d2c1cc8382801f075c2fc4009837a0a7c0a040078a860024003800506da17fc02b8009000e00141b685ff06d6196405f867506c61624314800f004a058c0208013041a1f442aa818514ba0a12009c00502c6010400d80bf002616241e784030dca06b40f586a902920d2c3bf840b0cfa0ac434a89ff106e012c03a806a804b0024003836306da17fc1b58659001e185433a868708aa1a0a007c005036202e40a740098a8600240038005001e00ec02b85f102c60122007c009000a162401e8025017e07944548039001e026413d8239117a06fa012c007026217c41b18009007a01540d4800504d2009434b805d04de133c2af81f3012e08fc0b181530691009600385f106c6002401e80050b120ac402e802506ba06d4057869e807b001c01dc363007a049c01e800503c6162401d83ff07560bfc4c2827a807b00140b688b0807700140f18337067a09ec17f40098076001c1b18005007a0114004836d0696013c05f81d9002700142c48019079a010c1e984028013001401e803b008a001c1b1858906da0d2c02780bf03d2004c54983b70d6e0d6420386a90012259c18b8b008027001405f82170032063c0b18012809f17dc2fa82250bd500f601d868b000e0d8c00285890f861a5c01e804f00a202fc0af855f00b20edc106840280a31f0c1b685f70bd225342f5404f8ce2189433f8679088e184201ec00706c600140e3803d009e082410b87c7034100f6003805f00a200f202fc363000a04c41b5814f0362195201ec36d0bda17e443085ea8077001c1b1803b007a0994024c01903b100f601d80c5000e012401e805d9126295201ec363000a16240f9821706da00f405f85e100b3132c3bc8817076e08a420382850656216a01ec5f9007a17d2024c3630ce2189433f840d06d6066432a82b10da602a201dc00706c6071c01d82650032174c1b6836b02d217ac091861a803300142c481110bde23943e880188077001c02481c706c601443e3805514aa0db41a5803b02d2188a01dc03b0a810156002858903be047c0f580a907fe0bdc0fd405186c600140f9821706da013c2fa8451007a17e2027c005029e063a024c13106d6048c32a40078a86179c003804880330064163404980a2167a022c0050b12077c08f81eb009208ec0ca81971172232c07c4007808a00142c48059009e0f74053847d112606dc31882e7000d013e3388005009e10940e388690c3e133c404825f0b32169c02e8631042e0f640ff85ef026a1f4445888a500a9017643d80e70e1501560028589042e00641ec855b0d5212bc05e805480b30114002858900b20f74053847d036e224c17385d3000f085c003855a80b301440e3892480ab27fc0028993020621e408a4051813a020a027c00503be047c0f58049032a22941a386e50485011653085dd0bc60d441a581df008a1782026c16d004101260ef817e808b1de443783b7053900f624d808a803b067c2ad4019800a085c122855b0402018435440058a8600640028885003a016440a8048803b001436c81c88033001400e80eb00a2174c0cd80190f860a3200ec01d000a00f40018108807b007400281c90f86091c002801d0f8607241f68027869615043458869033220ac36a8620803b0014013801d0ba61f1c0e4834b0a821d6c038401d8af603c414b4019827e0a5c27e8a1e800b011400e8019000a00f41b788630a86)))) (q (q (ReplayFast.packedGroup 5 0xd0419d82db042a0444460401b80360c1c01d401b8a1601c4011836503d6012c012801b0336082c08388e300ba22ac024402380aa00140388027004609a402c81a50c66180c070863480b301c42c580050326016424c84b5017a017a02cc193000a11bc038858b12a20a540bb8175049e003409081e30d75009e2c581eb04e201cc0f384b4804700140388365004a008c43d80268047128c2c5846f0326254401184c7016e1584114805903c60a1a039c58b03d609c413a819105b5005e10a801702520aea02fc707047a0aa2011c4a30045017602f805c80e3176c02a83670e5101b60a8816d05810006000825a80d7000413b4067800201ca00fc001003d0196000844280c700040ee40618002029202fc0010435017600082d280b700045314059800220ea02bc0010141015600085e480a30004340404f8002189a025c0010c91012600085fc808b00043424043800219ea020c0010cd100ee00086888063000432b40278002184a012c0010c7100661dc80188047162c4ed852f0a620cec1c5401d80021504426819905d5006e00086490c722a4410587a30e66139c1368159046e16bc0c040198fba0e6c24c82f0802b162c05f81b30791004e01c88dd0791003e03487fd04ad001e0f588a4800b1514000c543000e006c00780050002006425280230b12005400e820d0fa206441fe8289050a297401280050fa206441068589094a0ff4142801305b2092c1fb89db0279007600280190ba6066c25285890039006600284a5052200643e884e501910096133830303dd004e002858905b2101c19d827a801f00542e7800f0036004c2ee401b802a1d32009c4590002009c2e980050df6082445782f2801f0054009800f0c16036c307400f8bba004c00280010b12003c05f801b042e046400280bf0b120dd418188b10676010c09e401b802606a40e386ba801f036c007401380020054002801b017e004c012860080270004002801b017e005400980250c3d004e0008005003602fc00a80130c4600960f2816f04fa0d5a00dc01b0696005408d85e8803700543a68001003600943788634804b004c2ee401b803602ac2fc401b8036004c2fa401b8036004c30f401b8696001412082170b121e141cb829106321c3413c80bd023222c2009c459147100064428543000a001c2c380150062010400d8217048216e4012891100761f7c3f68119050a064409d87e9141229ac00080890522126429184c3008a004c2da40458cc2182440f86628083001c00a8005094a006c10b82410b72009414887e3026e04d403e88d700ca276c0808a088037001c0188015003500ee0028587042e) (ReplayFast.packedGroup 4 0x32c3a681c3032600740078003007e00ac003821d0099007607680d28007000c0de8360801f0aac157827b0a01002e00081c7019600e4001800503861d340c3800b0bb60dbc06a400b8652064c2378039037a0d8442a827b064a0acc18b8533096a088c01440038196071c46e874c80030004005857f001e0014109801f000613a40a1809f01be0a8402b40038002007c0018051003a072200fc001001615fc109800f0515002e000800f0392002c1a7804080170004001800b11090076021840f06960072005c01f0015003e0998000800f0aac40140018002001c02a88f50ba90006007800700e200841228a8107a202dc2c58375006e14ac20180ad068201f4000402180aa003c0388a810b160dd405f8379031a04642b2820901a1003e1b28054800f001400780710e6a118c0f584c3000e0214010806f03f200d40f384e109460bea010c46303060572003c463098607ac0038945004201bc0fc80c703ce0b6c14c84b501ad003e2f385df001e008c03883e5004a012c02d8051081e009c018844d0abe10b415284dd075a1b6a013c07106e6012c0f5875d009e228c0468049005e0db402340258046175400dc211034d003e03880050036128c00781eb0476079c16d82fb025e131c1964023803601c454081eb0b1602fc29583750806)) (q (ReplayFast.packedGroup 3 0x40aa8241122217e40048064801b002c0e3800303d622ac035400980120b6c0ea81450021002e3a1800b06c900260f5823b00d20024029817f002d002e4888a8080072a040018884800f00042f14003839e244400085e700062bcc172888d0ddd000e4428003049a07a442a4003800624441b24003820e09a4001802d0061000e0218001008a112402085e700c2018c0ab80668003000406581330002070c00180cb038e005401e400380060004065800b0e9a064c002846f03b617fc2f98049039a0062001c0010386071c002800b0e9a032c0c9801d08de000c006837b031606f41ac835b007e29d2001c001038e) (q (ReplayFast.packedGroup 2 0xc0e3892f04fe069437e40038002001401987428003015400080030016071c3a681db002617da000c00b000e00043a6800b038e0904001806d0a020f34159835906960e741b1834c800f002c0e380030e9a004c03540018016076c3a681c7000607240068001016617fa000c00b038e00340ed80070006) (ReplayFast.packedGroup 1 0xaa0004065801b0baa0006442800100060014540803307ce0d5a001c055110a000440a80030e9a2a0400183550e8624442e940038002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h42 h58 h59 h60 h61 h64 h107 h122 h125 h188
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2303457 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1477 u89 89) u125 125),Z2483,Z4033⟩,⟨(R u70 Z673 70),Z1635,Z2713,Z4160⟩,⟨(R Z947 u67 67),(R u70 Z1946 70),Z2853,(R Z947 u67 67)⟩,⟨(R (R Z1186 u8 8) u22 22),(R (R Z2297 u61 61) u173 173),Z3299,(R (R Z1186 u8 8) u22 22)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1528 u90 90),(R u122 Z2587 122),Z4071⟩,⟨(R u71 Z723 71),(R (R Z1745 u66 66) u106 106),Z2764,(R u71 Z723 71)⟩,⟨Z1002,(R u71 Z2000 71),Z2897,Z1002⟩,⟨(R (R (R u26 (R Z1292 u10 10) 26) u58 58) u154 154),Z2357,Z3425,(R (R (R u26 (R Z1292 u10 10) 26) u58 58) u154 154)⟩⟩,⟨⟨(R Z521 u67 67),Z1561,Z2647,Z4095⟩,⟨(R Z786 u72 72),(R (R (R Z1823 u4 4) u34 34) u164 164),Z2802,(R Z786 u72 72)⟩,⟨(R u70 Z1089 70),Z2051,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z1089 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2398,Z3756,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z609,Z1581,(R u60 Z2667 60),Z4140⟩,⟨Z905,Z1880,Z2833,Z905⟩,⟨(R u7 Z1129 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z1129 7)⟩,⟨(R u60 Z1395 60),(R u107 Z2425 107),(R u2 Z3929 2),(R u60 Z1395 60)⟩⟩⟩,⟨⟨⟨Z187,Z1481,Z2487,Z4040⟩,⟨(R u70 Z679 70),Z1639,Z2729,Z4167⟩,⟨(R (R Z973 u18 18) u148 148),Z1958,Z2858,(R (R Z973 u18 18) u148 148)⟩,⟨Z1194,Z2311,Z3306,Z1194⟩⟩,⟨⟨Z448,Z1534,Z2607,Z4076⟩,⟨(R u71 Z730 71),Z1773,Z2783,(R u71 Z730 71)⟩,⟨Z1032,Z2005,Z2902,Z1032⟩,⟨Z1322,Z2365,Z3505,Z1322⟩⟩,⟨⟨(R (R (R Z553 u4 4) u10 10) u140 140),Z1565,(R u60 Z2652 60),Z4100⟩,⟨(R u65 Z821 65),Z1830,Z2807,(R u65 Z821 65)⟩,⟨(R u70 Z1099 70),(R Z2061 u72 72),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z1099 70)⟩,⟨Z1380,Z2411,Z3866,Z1380⟩⟩,⟨⟨Z616,Z1587,Z2680,Z4145⟩,⟨(R (R Z924 u3 3) u17 17),Z1886,Z2837,(R (R Z924 u3 3) u17 17)⟩,⟨(R u71 Z1144 71),(R u42 Z2236 42),Z3246,(R u71 Z1144 71)⟩,⟨Z1418,(R (R Z2456 u64 64) u176 176),Z4015,Z1418⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u26 Z1494 26),(R (R (R Z2562 u34 34) u58 58) u178 178),Z4044⟩,⟨(R u7 Z695 7),(R (R Z1687 u105 105) u113 113),(R (R Z2748 u113 113) u125 125),(R u7 Z695 7)⟩,⟨Z979,(R u7 Z1976 7),(R (R Z2884 u64 64) u184 184),Z979⟩,⟨Z1204,(R Z2326 u125 125),(R Z3316 u124 124),Z1204⟩⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z1543,(R (R Z2618 u59 59) u179 179),Z4083⟩,⟨Z758,(R u107 Z1780 107),Z2788,Z758⟩,⟨Z1041,(R (R Z2033 u8 8) u38 38),Z2907,Z1041⟩,⟨(R (R Z1345 u59 59) u155 155),(R Z2378 u106 106),Z3550,(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨Z562,Z1570,(R u60 Z2658 60),Z4107⟩,⟨Z872,Z1837,Z2815,Z872⟩,⟨Z1105,(R (R (R u42 (R (R Z2141 u10 10) u34 34) 42) u58 58) u170 170),(R u122 Z3197 122),Z1105⟩,⟨(R u26 Z1386 26),(R u107 Z2415 107),(R u2 Z3909 2),(R u26 Z1386 26)⟩⟩,⟨⟨Z625,Z1615,Z2689,Z4149⟩,⟨Z929,Z1895,Z2841,Z929⟩,⟨(R u71 Z1152 71),(R u60 Z2242 60),(R (R Z3259 u123 123) u125 125),(R u71 Z1152 71)⟩,⟨(R (R Z1427 u90 90) u124 124),Z2465,Z4020,(R (R Z1427 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1516,(R u122 Z2578 122),Z4064⟩,⟨(R u71 Z714 71),(R (R Z1741 u66 66) u106 106),Z2753,(R u71 Z714 71)⟩,⟨Z995,(R u71 Z1993 71),Z2889,Z995⟩,⟨(R u57 (R u26 Z1220 26) 57),(R u42 Z2330 42),Z3385,(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R u107 Z510 107),Z1550,(R (R Z2642 u113 113) u123 123),Z4088⟩,⟨Z777,(R u107 Z1789 107),Z2793,Z777⟩,⟨(R Z1051 u69 69),Z2043,Z2911,(R Z1051 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2385,Z3663,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z577,Z1575,(R u60 Z2662 60),Z4112⟩,⟨(R (R Z892 u66 66) u90 90),Z1850,Z2821,(R (R Z892 u66 66) u90 90)⟩,⟨(R u7 Z1120 7),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u122 Z3203 122),(R u7 Z1120 7)⟩,⟨(R u60 (R u26 Z1390 26) 60),(R u107 Z2420 107),(R u2 Z3921 2),(R u60 (R u26 Z1390 26) 60)⟩⟩,⟨⟨(R u70 Z661 70),Z1627,(R Z2697 u124 124),Z4154⟩,⟨Z937,(R u70 Z1938 70),Z2846,Z937⟩,⟨Z1158,Z2267,Z3292,Z1158⟩,⟨Z1456,Z2473,Z4027,Z1456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1478 u125 125),Z2484,Z4034⟩,⟨(R u70 Z674 70),Z1636,(R (R Z2721 u61 61) u181 181),Z4161⟩,⟨(R Z949 u67 67),(R u70 Z1947 70),Z2854,(R Z949 u67 67)⟩,⟨(R (R Z1189 u8 8) u22 22),(R (R Z2299 u61 61) u173 173),Z3300,(R (R Z1189 u8 8) u22 22)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1529 u90 90),(R Z2590 u113 113),Z4072⟩,⟨(R u71 Z726 71),Z1746,Z2780,(R u71 Z726 71)⟩,⟨Z1003,(R u71 Z2002 71),Z2898,Z1003⟩,⟨(R (R (R u26 (R (R Z1293 u10 10) u18 18) 26) u58 58) u154 154),Z2358,Z3427,(R (R (R u26 (R (R Z1293 u10 10) u18 18) 26) u58 58) u154 154)⟩⟩,⟨⟨Z527,Z1562,Z2648,Z4096⟩,⟨(R Z787 u72 72),(R (R (R Z1825 u4 4) u34 34) u164 164),Z2804,(R Z787 u72 72)⟩,⟨(R u70 Z1091 70),Z2054,(R u122 (R u121 Z2977 121) 122),(R u70 Z1091 70)⟩,⟨Z1375,(R Z2404 u43 43),Z3823,Z1375⟩⟩,⟨⟨Z610,Z1584,Z2674,Z4141⟩,⟨Z907,Z1881,Z2834,Z907⟩,⟨(R u7 Z1130 7),Z2223,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z1130 7)⟩,⟨Z1406,(R u107 Z2427 107),(R u2 Z3931 2),Z1406⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u26 Z1482 26),(R u57 Z2490 57),Z4041⟩,⟨Z682,(R u65 Z1670 65),Z2730,Z682⟩,⟨(R (R (R Z975 u4 4) u18 18) u148 148),(R u7 Z1965 7),Z2859,(R (R (R Z975 u4 4) u18 18) u148 148)⟩,⟨Z1196,Z2317,Z3310,Z1196⟩⟩,⟨⟨(R (R (R Z471 u66 66) u90 90) u106 106),Z1535,Z2613,Z4077⟩,⟨(R u71 Z732 71),(R u107 Z1774 107),Z2785,(R u71 Z732 71)⟩,⟨Z1034,Z2011,Z2903,Z1034⟩,⟨Z1336,Z2369,Z3519,Z1336⟩⟩,⟨⟨Z556,Z1566,Z2653,Z4101⟩,⟨(R u65 Z824 65),Z1831,Z2808,(R u65 Z824 65)⟩,⟨(R u70 Z1100 70),(R u57 (R u42 Z2070 42) 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z1100 70)⟩,⟨(R u60 Z1382 60),Z2412,Z3868,(R u60 Z1382 60)⟩⟩,⟨⟨Z618,(R (R Z1609 u64 64) u160 160),Z2683,Z4146⟩,⟨Z925,Z1889,Z2838,Z925⟩,⟨(R u71 Z1146 71),(R u60 (R u42 Z2237 42) 60),Z3247,(R u71 Z1146 71)⟩,⟨(R (R Z1423 u90 90) u124 124),(R (R Z2458 u64 64) u176 176),Z4017,(R (R Z1423 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1509,(R (R (R Z2563 u18 18) u58 58) u178 178),Z4046⟩,⟨(R u7 Z703 7),Z1720,(R Z2750 u125 125),(R u7 Z703 7)⟩,⟨Z984,(R u7 Z1978 7),Z2886,Z984⟩,⟨Z1207,(R (R Z2327 u105 105) u125 125),Z3328,Z1207⟩⟩,⟨⟨Z501,Z1544,(R (R Z2619 u59 59) u179 179),Z4084⟩,⟨Z771,(R u107 Z1783 107),Z2790,Z771⟩,⟨Z1043,(R (R Z2034 u8 8) u38 38),Z2908,Z1043⟩,⟨(R (R Z1346 u59 59) u155 155),(R Z2380 u106 106),Z3610,(R (R Z1346 u59 59) u155 155)⟩⟩,⟨⟨Z563,Z1571,Z2659,Z4108⟩,⟨Z875,Z1839,Z2817,Z875⟩,⟨Z1110,(R (R (R u42 (R (R Z2142 u10 10) u34 34) 42) u58 58) u170 170),Z3198,Z1110⟩,⟨(R u26 Z1387 26),Z2416,(R u2 Z3911 2),(R u26 Z1387 26)⟩⟩,⟨⟨(R Z627 u69 69),Z1617,Z2692,Z4151⟩,⟨Z931,(R Z1900 u69 69),Z2843,Z931⟩,⟨(R u71 Z1153 71),(R u107 Z2254 107),(R (R Z3260 u123 123) u125 125),(R u71 Z1153 71)⟩,⟨Z1428,Z2470,Z4024,Z1428⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1517,Z2579,Z4065⟩,⟨(R u71 Z717 71),(R Z1742 u66 66),Z2754,(R u71 Z717 71)⟩,⟨Z998,(R u71 Z1994 71),Z2890,Z998⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2332,Z3386,(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨(R u107 Z513 107),Z1552,(R Z2643 u113 113),Z4089⟩,⟨Z778,(R Z1795 u67 67),Z2794,Z778⟩,⟨(R Z1053 u69 69),Z2045,(R u57 Z2926 57),(R Z1053 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2390,Z3670,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z578,Z1576,Z2663,Z4132⟩,⟨(R (R Z896 u66 66) u90 90),Z1851,Z2823,(R (R Z896 u66 66) u90 90)⟩,⟨(R u7 Z1122 7),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z3208 u125 125),(R u7 Z1122 7)⟩,⟨(R u60 (R u26 Z1391 26) 60),(R u107 Z2421 107),(R u2 Z3923 2),(R u60 (R u26 Z1391 26) 60)⟩⟩,⟨⟨(R u70 Z667 70),Z1629,(R Z2698 u124 124),Z4156⟩,⟨Z939,(R u70 Z1940 70),Z2847,Z939⟩,⟨Z1163,(R (R Z2275 u106 106) u124 124),Z3293,Z1163⟩,⟨Z1462,Z2474,Z4028,Z1462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z1479 u89 89) u125 125),Z2485,Z4035⟩,⟨(R u70 Z676 70),Z1637,(R (R Z2722 u61 61) u181 181),Z4163⟩,⟨(R Z950 u67 67),(R u70 Z1949 70),Z2855,(R Z950 u67 67)⟩,⟨Z1191,Z2304,Z3304,Z1191⟩⟩,⟨⟨(R u65 Z405 65),(R Z1530 u90 90),Z2594,Z4073⟩,⟨(R u71 Z727 71),Z1752,Z2781,(R u71 Z727 71)⟩,⟨Z1004,(R u71 Z2003 71),Z2900,Z1004⟩,⟨(R (R (R u26 (R (R Z1294 u10 10) u18 18) 26) u58 58) u154 154),Z2359,Z3498,(R (R (R u26 (R (R Z1294 u10 10) u18 18) 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z550 u10 10) u140 140),Z1563,(R u60 Z2649 60),Z4097⟩,⟨(R Z789 u72 72),Z1827,Z2805,(R Z789 u72 72)⟩,⟨(R u70 Z1093 70),(R Z2059 u72 72),(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),(R u70 Z1093 70)⟩,⟨(R u26 Z1376 26),(R u107 Z2409 107),Z3824,(R u26 Z1376 26)⟩⟩,⟨⟨Z612,Z1585,Z2677,Z4142⟩,⟨(R (R Z919 u3 3) u17 17),Z1883,Z2835,(R (R Z919 u3 3) u17 17)⟩,⟨(R u71 Z1139 71),(R u42 Z2234 42),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z1139 71)⟩,⟨Z1407,Z2435,(R u2 Z3935 2),Z1407⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1485,(R u57 Z2493 57),Z4042⟩,⟨Z686,(R u65 Z1673 65),Z2742,Z686⟩,⟨(R (R (R Z977 u4 4) u18 18) u148 148),(R u7 Z1967 7),(R (R Z2880 u64 64) u184 184),(R (R (R Z977 u4 4) u18 18) u148 148)⟩,⟨Z1198,(R (R Z2323 u105 105) u125 125),(R Z3311 u124 124),Z1198⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z1538,(R (R Z2615 u59 59) u179 179),Z4078⟩,⟨Z735,Z1775,Z2786,Z735⟩,⟨Z1035,Z2017,Z2904,Z1035⟩,⟨Z1339,Z2371,Z3524,Z1339⟩⟩,⟨⟨Z559,Z1567,(R u60 Z2655 60),Z4105⟩,⟨(R u65 Z830 65),Z1833,Z2811,(R u65 Z830 65)⟩,⟨(R u70 Z1102 70),(R (R (R u42 (R Z2138 u34 34) 42) u58 58) u170 170),(R u122 Z3195 122),(R u70 Z1102 70)⟩,⟨(R u60 Z1384 60),(R u107 Z2413 107),(R u2 Z3903 2),(R u60 Z1384 60)⟩⟩,⟨⟨Z619,(R (R Z1610 u64 64) u160 160),Z2685,Z4147⟩,⟨Z926,Z1890,Z2839,Z926⟩,⟨(R u71 Z1148 71),(R u60 (R u42 Z2239 42) 60),Z3257,(R u71 Z1148 71)⟩,⟨(R (R Z1424 u90 90) u124 124),(R (R Z2461 u64 64) u176 176),Z4018,(R (R Z1424 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1510,(R (R (R (R Z2565 u18 18) u34 34) u58 58) u178 178),Z4047⟩,⟨(R u7 Z704 7),Z1722,(R (R Z2751 u113 113) u125 125),(R u7 Z704 7)⟩,⟨Z986,(R u71 Z1988 71),Z2887,Z986⟩,⟨(R Z1210 u72 72),(R (R Z2328 u105 105) u125 125),Z3382,(R Z1210 u72 72)⟩⟩,⟨⟨(R u107 Z504 107),Z1547,Z2639,Z4085⟩,⟨Z772,Z1784,Z2791,Z772⟩,⟨Z1045,Z2038,Z2909,Z1045⟩,⟨Z1356,(R Z2381 u106 106),Z3645,Z1356⟩⟩,⟨⟨Z569,Z1572,Z2660,Z4109⟩,⟨Z878,Z1848,Z2819,Z878⟩,⟨(R u7 Z1116 7),(R (R (R u42 (R (R Z2143 u10 10) u34 34) 42) u58 58) u170 170),(R u122 Z3201 122),(R u7 Z1116 7)⟩,⟨(R u60 (R u26 Z1388 26) 60),Z2418,(R u2 Z3913 2),(R u60 (R u26 Z1388 26) 60)⟩⟩,⟨⟨(R Z628 u69 69),Z1623,(R Z2694 u124 124),Z4152⟩,⟨Z933,(R Z1901 u69 69),Z2844,Z933⟩,⟨(R u71 Z1155 71),(R u107 Z2256 107),(R Z3261 u125 125),(R u71 Z1155 71)⟩,⟨(R (R Z1450 u61 61) u157 157),Z2471,Z4025,(R (R Z1450 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1522,(R u122 Z2581 122),Z4069⟩,⟨(R u71 Z720 71),(R (R Z1743 u66 66) u106 106),Z2755,(R u71 Z720 71)⟩,⟨Z999,(R u71 Z1997 71),Z2893,Z999⟩,⟨(R u57 Z1229 57),(R u42 Z2335 42),Z3388,(R u57 Z1229 57)⟩⟩,⟨⟨(R u107 Z516 107),Z1553,(R (R Z2644 u113 113) u123 123),Z4090⟩,⟨Z781,Z1799,Z2800,Z781⟩,⟨(R Z1054 u69 69),Z2048,(R u57 Z2927 57),(R Z1054 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2392,Z3689,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z579,Z1578,(R u60 Z2664 60),Z4135⟩,⟨(R (R Z897 u66 66) u90 90),Z1852,Z2824,(R (R Z897 u66 66) u90 90)⟩,⟨(R u7 Z1124 7),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3231,(R u7 Z1124 7)⟩,⟨(R u60 Z1393 60),Z2422,(R u2 Z3925 2),(R u60 Z1393 60)⟩⟩,⟨⟨(R u70 Z668 70),Z1632,(R Z2699 u124 124),Z4157⟩,⟨Z942,(R u70 Z1941 70),Z2849,Z942⟩,⟨Z1181,Z2276,Z3294,Z1181⟩,⟨Z1468,Z2476,Z4030,Z1468⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1480 u89 89) u125 125),Z2486,Z4036⟩,⟨(R u70 Z677 70),Z1638,(R (R Z2726 u61 61) u181 181),Z4164⟩,⟨Z951,(R u70 Z1951 70),Z2857,Z951⟩,⟨Z1193,Z2306,Z3305,Z1193⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1533 u90 90),Z2601,Z4075⟩,⟨(R u71 Z729 71),(R (R (R Z1768 u3 3) u33 33) u43 43),Z2782,(R u71 Z729 71)⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),(R u71 Z2004 71),Z2901,(R (R (R Z1025 u5 5) u17 17) u22 22)⟩,⟨(R (R (R u26 (R (R Z1295 u10 10) u18 18) 26) u58 58) u154 154),Z2363,Z3501,(R (R (R u26 (R (R Z1295 u10 10) u18 18) 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z551 u4 4) u10 10) u140 140),Z1564,Z2651,Z4098⟩,⟨(R Z790 u72 72),Z1828,Z2806,(R Z790 u72 72)⟩,⟨(R u70 Z1097 70),(R Z2060 u72 72),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z1097 70)⟩,⟨(R u60 (R u26 Z1379 26) 60),Z2410,Z3854,(R u60 (R u26 Z1379 26) 60)⟩⟩,⟨⟨Z613,Z1586,Z2679,Z4143⟩,⟨(R (R Z921 u3 3) u17 17),Z1884,Z2836,(R (R Z921 u3 3) u17 17)⟩,⟨(R u71 Z1142 71),(R u60 (R u42 Z2235 42) 60),Z3245,(R u71 Z1142 71)⟩,⟨Z1409,Z2437,(R u2 Z3937 2),Z1409⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u26 Z1488 26),(R u57 Z2499 57),Z4043⟩,⟨(R u7 Z694 7),(R u65 Z1679 65),(R (R Z2747 u113 113) u125 125),(R u7 Z694 7)⟩,⟨Z978,(R u7 Z1968 7),(R (R Z2881 u64 64) u184 184),Z978⟩,⟨Z1200,(R (R Z2325 u105 105) u125 125),(R Z3313 u124 124),Z1200⟩⟩,⟨⟨Z474,Z1541,(R (R Z2616 u59 59) u179 179),Z4082⟩,⟨Z739,(R u107 Z1777 107),Z2787,Z739⟩,⟨Z1039,Z2028,Z2906,Z1039⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z2376 u106 106),Z3545,(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨Z560,Z1569,(R u60 Z2656 60),Z4106⟩,⟨(R (R Z840 u89 89) u113 113),Z1834,Z2814,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1103 70),(R (R (R u42 (R Z2140 u10 10) 42) u58 58) u170 170),(R u122 Z3196 122),(R u70 Z1103 70)⟩,⟨(R u60 Z1385 60),(R u107 Z2414 107),(R u2 Z3905 2),(R u60 Z1385 60)⟩⟩,⟨⟨Z622,(R (R Z1612 u64 64) u160 160),Z2686,Z4148⟩,⟨Z928,Z1892,Z2840,Z928⟩,⟨(R u71 Z1150 71),(R u60 Z2240 60),(R (R Z3258 u123 123) u125 125),(R u71 Z1150 71)⟩,⟨(R (R Z1425 u90 90) u124 124),Z2463,Z4019,(R (R Z1425 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1511,(R (R (R (R Z2567 u18 18) u34 34) u58 58) u178 178),Z4063⟩,⟨(R u7 Z706 7),Z1731,(R (R Z2752 u113 113) u125 125),(R u7 Z706 7)⟩,⟨Z988,(R u71 Z1991 71),Z2888,Z988⟩,⟨(R Z1212 u72 72),Z2329,Z3384,(R Z1212 u72 72)⟩⟩,⟨⟨(R u107 Z507 107),Z1549,(R (R Z2641 u113 113) u123 123),Z4086⟩,⟨Z775,(R u107 Z1786 107),Z2792,Z775⟩,⟨Z1048,Z2042,Z2910,Z1048⟩,⟨Z1365,Z2382,Z3649,Z1365⟩⟩,⟨⟨Z574,Z1573,(R u60 Z2661 60),Z4111⟩,⟨Z884,Z1849,Z2820,Z884⟩,⟨(R u7 Z1118 7),(R u107 Z2214 107),(R u122 Z3202 122),(R u7 Z1118 7)⟩,⟨(R u26 Z1389 26),(R u107 Z2419 107),(R u2 Z3915 2),(R u26 Z1389 26)⟩⟩,⟨⟨(R Z632 u69 69),Z1626,(R Z2695 u124 124),Z4153⟩,⟨Z935,(R u70 Z1935 70),Z2845,Z935⟩,⟨(R u71 Z1156 71),(R u107 Z2258 107),(R (R Z3263 u123 123) u125 125),(R u71 Z1156 71)⟩,⟨(R (R Z1451 u61 61) u157 157),Z2472,Z4026,(R (R Z1451 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1523,(R u122 Z2582 122),Z4070⟩,⟨(R u71 Z721 71),(R (R Z1744 u66 66) u106 106),Z2758,(R u71 Z721 71)⟩,⟨Z1000,(R u71 Z1999 71),Z2896,Z1000⟩,⟨(R (R (R u26 (R Z1291 u18 18) 26) u58 58) u154 154),(R u42 Z2341 42),Z3390,(R (R (R u26 (R Z1291 u18 18) 26) u58 58) u154 154)⟩⟩,⟨⟨(R u107 Z519 107),Z1555,(R (R Z2646 u113 113) u123 123),Z4094⟩,⟨Z784,(R (R Z1820 u34 34) u164 164),Z2801,Z784⟩,⟨(R u70 Z1086 70),Z2049,(R u57 Z2928 57),(R u70 Z1086 70)⟩,⟨(R Z1373 u123 123),Z2396,Z3754,(R Z1373 u123 123)⟩⟩,⟨⟨Z580,Z1579,(R u60 Z2665 60),Z4138⟩,⟨Z898,(R (R (R Z1874 u5 5) u33 33) u38 38),Z2829,Z898⟩,⟨(R u7 Z1127 7),(R (R u107 Z2221 107) u123 123),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z1127 7)⟩,⟨(R u60 Z1394 60),Z2424,(R u2 Z3927 2),(R u60 Z1394 60)⟩⟩,⟨⟨(R u70 Z670 70),Z1634,Z2700,Z4158⟩,⟨(R Z945 u67 67),(R u70 Z1944 70),Z2850,(R Z945 u67 67)⟩,⟨(R (R Z1184 u8 8) u22 22),Z2278,Z3298,(R (R Z1184 u8 8) u22 22)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2482,Z4031,(R (R Z1476 u89 89) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2303457 ok2303457)
