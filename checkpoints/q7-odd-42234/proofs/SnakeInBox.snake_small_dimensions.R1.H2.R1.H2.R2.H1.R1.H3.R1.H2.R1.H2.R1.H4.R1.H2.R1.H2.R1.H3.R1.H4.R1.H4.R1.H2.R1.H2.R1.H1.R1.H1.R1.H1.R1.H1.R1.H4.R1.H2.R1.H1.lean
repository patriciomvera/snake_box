import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2434438 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138553498501216) (lf 286739) (lf 286739)) (lf 7315267629) (lf 8560262138234951729288) (lf 15973564586)) (node (lf 117108525703317) (lf 33538930286629) (lf 132505178595529) (lf 811059)) (node (lf 10805813397) (lf 33539064504349) (lf 68725987057755) (lf 3277083)) (node (lf 55528357437477) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 123155503644696))) (node (node (lf 368669) (lf 4228259887) (lf 5167996997) (lf 16980484325)) (node (lf 252215324504653832) (lf 12819161239) (lf 51132995625029) (lf 1153060608667254972)) (node (lf 12819112095) (lf 103916399665325) (lf 139103322218715) (lf 3178801)) (node (lf 1026915284316102818) (lf 46734412128323) (lf 486445941139456036) (lf 105565196386356))) (node (node (lf 1204243) (lf 1450033) (lf 15906480325) (lf 7584211023)) (node (lf 1269787) (lf 11511056563710483300376) (lf 120960574849172) (lf 3195139)) (node (lf 10625612834976808796184) (lf 9298010295745849426076) (lf 1826911) (lf 3211591)) (node (lf 3837174991453258285064) (lf 125907840344261) (lf 60480119423014) (lf 131953878499386))) (node (node (lf 46731190509587) (lf 132503030833321) (lf 16040714443) (lf 132507192074449)) (node (lf 981886983952621714) (lf 270248416591036442) (lf 423388948615282714) (lf 3326221)) (node (lf 2617548835) (lf 864796144299262110) (lf 53332689952801) (lf 3195245)) (node (lf 1342097980676988962) (lf 1646665) (lf 7047028777) (lf 1736788)))) (node (node (node (lf 1335443) (lf 11879686315) (lf 113813212455107) (lf 62129722662957)) (node (lf 954848893111279762) (lf 270245118056103956) (lf 132506252353741) (lf 68726792364093)) (node (lf 14832345237) (lf 35738221977645) (lf 68725718605901) (lf 3293473)) (node (lf 10773348923201055662114) (lf 5033730115) (lf 9445746397715736690848) (lf 98967321215016))) (node (node (lf 1417373) (lf 4228243495) (lf 7315529805) (lf 16980484269)) (node (lf 119307280507029) (lf 104465954029718) (lf 50583239802948) (lf 770110)) (node (lf 14966579355) (lf 139100906021021) (lf 121510733455517) (lf 3178809)) (node (lf 2751782947) (lf 55531042054213) (lf 130307766132901) (lf 119858847760436))) (node (node (lf 5570207763) (lf 62126769446957) (lf 5436465223) (lf 16175194319)) (node (lf 87421711769747) (lf 12953526441) (lf 119311307448473) (lf 3285391)) (node (lf 106113677910169) (lf 4362592303) (lf 6376087631) (lf 3195211)) (node (lf 92919941079177) (lf 1026932878649893058) (lf 7047258185) (lf 1572928))) (node (node (lf 46732801155093) (lf 1080961229026328744) (lf 8781650092566125297862) (lf 132507057856721)) (node (lf 4093878299) (lf 103916399583387) (lf 122610379350219) (lf 3260687)) (node (lf 2886000675) (lf 35738221944865) (lf 53332622835744) (lf 3285391)) (node (lf 11611234467) (lf 468414498119122952) (lf 132506789159081) (lf 131955623329876)))) (node (node (node (lf 40134926082057) (lf 12685025453) (lf 13758980291) (lf 68726792429613)) (node (lf 87421443301523) (lf 103366442524836) (lf 1080987069898670284) (lf 141304224653533)) (node (lf 2214846491) (lf 68723839311901) (lf 53332555767837) (lf 3309861)) (node (lf 99517413499043) (lf 5570617411) (lf 6778806307) (lf 116559507521576))) (node (node (lf 385055) (lf 12819243183) (lf 14027432139) (lf 139104396091597)) (node (lf 119307280490633) (lf 4362543157) (lf 50583239688212) (lf 141304224555201)) (node (lf 8191210140627843104918) (lf 139101174472877) (lf 139103322218709) (lf 3277119)) (node (lf 96218610196643) (lf 11953940565911115702338) (lf 129757943210148) (lf 138550545711156))) (node (node (lf 5570256915) (lf 11216124835161333678124) (lf 6375989319) (lf 62129856946257)) (node (lf 120407060603027) (lf 106115288703129) (lf 119311240331416) (lf 3178761)) (node (lf 123708011454621) (lf 11732417495893935505438) (lf 123710025195679) (lf 3277139)) (node (lf 128105521160357) (lf 1630279) (lf 860233) (lf 131954281152576))) (node (node (lf 10182981059645553156114) (lf 3557187619) (lf 53331750395977) (lf 141303419314353)) (node (lf 6241394717) (lf 855787295844155546) (lf 122060556427466) (lf 3195157)) (node (lf 11476967587) (lf 292766964886405152) (lf 141302345490649) (lf 92369177608216)) (node (lf 12550791339) (lf 128106595147973) (lf 131957033337000) (lf 1867876)))) (node (node (node (lf 110512261243017) (lf 8707709976289488486564) (lf 14698537163) (lf 16175177957)) (node (lf 86871620378770) (lf 846777897163456660) (lf 6107586627) (lf 140754468831420)) (node (lf 6375596059) (lf 106115557187765) (lf 68725718556701) (lf 3195179)) (node (lf 125905692598437) (lf 111063963566275) (lf 59930162520133) (lf 125355600674856))) (node (node (lf 1433759) (lf 12819226791) (lf 14027432133) (lf 1957999)) (node (lf 7969714099905612644488) (lf 35737953443865) (lf 120960776315076) (lf 141304157438144)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 139103053717709) (lf 3195205)) (node (lf 1384489) (lf 117111747289283) (lf 7449665575) (lf 1523770))) (node (node (lf 84672462880915) (lf 106114751783081) (lf 14027448519) (lf 508967238012370992)) (node (lf 120409073901723) (lf 1531963) (lf 51133398278219) (lf 3195149)) (node (lf 1008911880453079196) (lf 12953575599) (lf 122610177917086) (lf 3211615)) (node (lf 8560118005452542083208) (lf 113812943986883) (lf 7047258185) (lf 123158724870216))) (node (node (lf 99516339626131) (lf 11289668610479358230546) (lf 12396716465226540220488) (lf 9445818464107209818288)) (node (lf 10805813403) (lf 35738222026805) (lf 122060489179290) (lf 3277079)) (node (lf 29139809902627) (lf 141300197728433) (lf 123709890896033) (lf 109961363914776)) (node (lf 3020251173) (lf 128106595131529) (lf 15973843146) (lf 131956025983066))))) (node (node (node (node (node (lf 548883) (lf 131956697071716) (lf 548883) (lf 548883)) (lf 4094009381) (lf 8560262142083443769480) (lf 1941613)) (node (lf 117110136316053) (lf 270246767524986916) (lf 132506252353743) (lf 679987)) (node (lf 12684894365) (lf 68723570860085) (lf 53332555816989) (lf 3178785)) (node (lf 55528894308389) (lf 9445602264933327044768) (lf 8302034753247350751392) (lf 125354526933016))) (node (node (lf 630813) (lf 7449485359) (lf 7315497035) (lf 15906676941)) (node (lf 252219172996694024) (lf 1564839) (lf 51132995624981) (lf 7449862207)) (node (lf 14966595743) (lf 103916399665309) (lf 123709890977949) (lf 3211569)) (node (lf 1026919682362613922) (lf 55531042021443) (lf 468429893160960036) (lf 109963242962996))) (node (node (lf 1543675923) (lf 35737416622121) (lf 15906611405) (lf 7584210991)) (node (lf 50031738740763) (lf 12953526453) (lf 990910679573102740) (lf 3219847)) (node (lf 10625756950164884652056) (lf 9298023808193998979228) (lf 6510338139) (lf 3227975)) (node (lf 3837174995301750325256) (lf 125908377215173) (lf 1908841) (lf 138550948364346))) (node (node (lf 46732801122323) (lf 132504104607917) (lf 14966972615) (lf 132507192074417)) (node (lf 1286173) (lf 279255615845777434) (lf 423388948615217178) (lf 3162383)) (node (lf 2885984291) (lf 1581121) (lf 53332622934096) (lf 3244397)) (node (lf 102816082665643) (lf 44535120453701) (lf 132506789388489) (lf 119860995244116)))) (node (node (node (lf 1597587) (lf 11611234469) (lf 120410416455883) (lf 68727060930637)) (node (lf 954862087519248530) (lf 270246767524872212) (lf 132506252353737) (lf 8389492828)) (node (lf 14832607389) (lf 35738221977629) (lf 68725718605853) (lf 3178789)) (node (lf 95119098552483) (lf 5570601027) (lf 9445746396616225063072) (lf 102265856147496))) (node (node (lf 1679517) (lf 7449468967) (lf 6241755205) (lf 139104396091621)) (node (lf 119307817394327) (lf 1515577) (lf 50583239802900) (lf 7382745150)) (node (lf 12819095703) (lf 106115557138605) (lf 139103053766861) (lf 3309881)) (node (lf 3154452519) (lf 55531042086981) (lf 128108474179749) (lf 123157382692916))) (node (node (lf 1812127763) (lf 62126769446953) (lf 6376005711) (lf 16175194287)) (node (lf 102815008792731) (lf 12953526425) (lf 123709622395033) (lf 3293443)) (node (lf 123708011454623) (lf 4362592287) (lf 6376087583) (lf 3342667)) (node (lf 128104447402149) (lf 1026937276696404162) (lf 7047258153) (lf 119859653066816))) (node (node (lf 46732801187861) (lf 1080969475564880044) (lf 1712209) (lf 141303419347121)) (node (lf 6241361947) (lf 105015911211163) (lf 122610379350171) (lf 3293455)) (node (lf 3422871587) (lf 292768064666533936) (lf 53332488618016) (lf 3252619)) (node (lf 12550774955) (lf 468418346611163144) (lf 131957033566408) (lf 138552693194836)))) (node (node (node (lf 145138219417609) (lf 12684992677) (lf 14698520779) (lf 13429734148748914294828)) (node (lf 10268893331) (lf 103366442524820) (lf 6107603027) (lf 141304224653501)) (node (lf 4228128799) (lf 68723570810925) (lf 68725987057741) (lf 3211559)) (node (lf 125905692565667) (lf 6644359235) (lf 811075) (lf 1376296))) (node (node (lf 647199) (lf 11745452199) (lf 13758980293) (lf 139104396091565)) (node (lf 119309428007061) (lf 31339638497305) (lf 121510599237829) (lf 141303419248833)) (node (lf 1318945) (lf 139101174472861) (lf 123709890928797) (lf 3309887)) (node (lf 11342766243) (lf 112713432342723) (lf 127558718357668) (lf 105565599039546))) (node (node (lf 10134659219) (lf 11216124835161333661736) (lf 7449731143) (lf 508967238281003088)) (node (lf 120409073885339) (lf 101716973658265) (lf 123159866572952) (lf 3211529)) (node (lf 123708011454617) (lf 12953575611) (lf 123160269373646) (lf 3277149)) (node (lf 128105521225897) (lf 4899528771) (lf 860201) (lf 138551351017536))) (node (node (lf 86321931657363) (lf 3557187603) (lf 62128917192781) (lf 9445818464107210014928)) (node (lf 4093878293) (lf 103366643761306) (lf 122060556427418) (lf 3227925)) (node (lf 11476983971) (lf 141300197744825) (lf 123710025179297) (lf 98966247473176)) (node (lf 12550758563) (lf 128107668906183) (lf 16040960171) (lf 1966192)))) (node (node (node (lf 11275534473) (lf 1433647) (lf 14698504387) (lf 16980517101)) (node (lf 1253401) (lf 1564857) (lf 6107586579) (lf 140754468700348)) (node (lf 6375858207) (lf 106115557187757) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 125906229469349) (lf 1613893) (lf 59930162520101) (lf 131952670539816))) (node (node (lf 1695903) (lf 16040452263) (lf 14832771277) (lf 925807)) (node (lf 7969822186296669536392) (lf 4362543145) (lf 990910679573102740) (lf 141303352131776)) (node (lf 53328528777241) (lf 9298023808194401697964) (lf 139103053717661) (lf 3227973)) (node (lf 26940786663461) (lf 125907840311491) (lf 60480119652422) (lf 119859250413626))) (node (node (lf 1220629) (lf 132503030849705) (lf 14966989007) (lf 141303419363565)) (node (lf 120409073868947) (lf 279256166205636650) (lf 51133398278171) (lf 3244301)) (node (lf 1008911880453079192) (lf 12953575583) (lf 1843297) (lf 3277151)) (node (lf 8560118009301034123400) (lf 13423403202) (lf 7047258153) (lf 125357748158536))) (node (node (lf 117108525670547) (lf 1482805) (lf 12396716473473078771788) (lf 9445818464106941382832)) (node (lf 10537361557) (lf 35738222026781) (lf 1810525) (lf 3162395)) (node (lf 55528088969251) (lf 7121298999747529801888) (lf 141302345441489) (lf 116558433779736)) (node (lf 7315234859) (lf 128107668971721) (lf 15973843114) (lf 138553095848026))))) (node (node (node (node (node (lf 548899) (lf 138553766936676) (lf 548899) (lf 548899)) (lf 7315234853) (lf 8560262142083443753096) (lf 68727060930661)) (node (lf 117110136348821) (lf 270246767524986900) (lf 123709085556937) (lf 6577340466)) (node (lf 14832378013) (lf 68723570860077) (lf 51133398294605) (lf 3211553)) (node (lf 55528894341157) (lf 9445602263833815416992) (lf 9445746397716005191840) (lf 131951596797976))) (node (node (lf 630829) (lf 4228243499) (lf 5436448837) (lf 15906676909)) (node (lf 252219172996677640) (lf 1564823) (lf 46734814781461) (lf 901214)) (node (lf 10671579287) (lf 139100906021045) (lf 121510733455565) (lf 3309873)) (node (lf 1026919682631049378) (lf 46734412161093) (lf 486445941139210276) (lf 116560312827956))) (node (node (lf 1812111379) (lf 62126769446959) (lf 8707854109071898132676) (lf 909391)) (node (lf 10404224882845128286226) (lf 12416622761) (lf 123709622493385) (lf 3227907)) (node (lf 106113677910173) (lf 1564735) (lf 6510338127) (lf 3342663)) (node (lf 3837174995301750308872) (lf 125908377247941) (lf 7584161893) (lf 109964048269376))) (node (node (lf 29139004497941) (lf 132504104607913) (lf 16040714439) (lf 132507191877809)) (node (lf 2214830107) (lf 105016045559979) (lf 414381199000682522) (lf 3211535)) (node (lf 3422855203) (lf 35738356260897) (lf 53332622934048) (lf 3309933)) (node (lf 11745468587) (lf 44535120453641) (lf 132506789388457) (lf 123159530176596)))) (node (node (node (lf 1597603) (lf 12684992683) (lf 13893214411) (lf 68727060930605)) (node (lf 1237015) (lf 103916265447573) (lf 1008921229322191048) (lf 8389492796)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 53332555767885) (lf 3195173)) (node (lf 99517145063587) (lf 6644342851) (lf 827491) (lf 105564391079976))) (node (node (lf 1679533) (lf 7449600047) (lf 7315497029) (lf 132507057823949)) (node (lf 101715631349909) (lf 35737953542185) (lf 46734747664404) (lf 141304224686305)) (node (lf 14966579351) (lf 106115557138589) (lf 139103053766813) (lf 3277117)) (node (lf 3154436131) (lf 11953868503918762827842) (lf 130307497435301) (lf 125356405981236))) (node (node (lf 3422740499) (lf 11215908654132681343016) (lf 7449747535) (lf 131957436039342)) (node (lf 120407194837147) (lf 12416524441) (lf 123159866671304) (lf 3326211)) (node (lf 106113677893785) (lf 4228341807) (lf 12913153249393756454942) (lf 3178833)) (node (lf 128104984289447) (lf 1026937276964839618) (lf 925801) (lf 123158187999296))) (node (node (lf 10182836931263069331474) (lf 1080969475564880040) (lf 53331750412361) (lf 132507057660081)) (node (lf 2214830101) (lf 104466222637226) (lf 121510733373595) (lf 3326223)) (node (lf 6644129827) (lf 292768064666533920) (lf 141302345490653) (lf 3187075)) (node (lf 102816082649251) (lf 468418346611146760) (lf 131957033566376) (lf 1785946)))) (node (node (node (lf 145140366901257) (lf 15906218149) (lf 120410416439491) (lf 13429788193594314162220)) (node (lf 10671562903) (lf 101167217803412) (lf 5704933443) (lf 141304224522429)) (node (lf 6375612447) (lf 68723570810909) (lf 68725987057693) (lf 3309863)) (node (lf 125906229436579) (lf 13356277955) (lf 811043) (lf 119858042454056))) (node (node (lf 647215) (lf 12819226795) (lf 14832738507) (lf 139104127590605)) (node (lf 119309428072601) (lf 3825639465) (lf 119311307415701) (lf 141304157569248)) (node (lf 35736342749209) (lf 139100905971885) (lf 139103322218701) (lf 3350935)) (node (lf 11745435815) (lf 117111478853827) (lf 129757741613220) (lf 109963645616186))) (node (node (lf 10403094675) (lf 97318524526761) (lf 7449862223) (lf 508967238281003056)) (node (lf 102815008776339) (lf 106115288604825) (lf 1794139) (lf 3227913)) (node (lf 864779649745649816) (lf 106115691405487) (lf 123160269373598) (lf 3342685)) (node (lf 6789194545579406164104) (lf 5302198343) (lf 7584161893) (lf 116561655005256))) (node (node (lf 99516071190675) (lf 3959840803) (lf 62128917192777) (lf 9445818464107210014896)) (node (lf 6241361941) (lf 104466155389082) (lf 999920078253801626) (lf 3277077)) (node (lf 93469629776035) (lf 106115691323553) (lf 123710025113761) (lf 102264782405656)) (node (lf 837765199746654370) (lf 128107132035269) (lf 15906463915) (lf 2064508)))) (node (node (node (lf 13423018121) (lf 3288719403) (lf 981897982156300482) (lf 16175177933)) (node (lf 18143619751945) (lf 1515687) (lf 12470404363979179180050) (lf 1153060608667254972)) (node (lf 10805829787) (lf 106115557187741) (lf 123709890978005) (lf 3260715)) (node (lf 125906229502117) (lf 46734143692867) (lf 59930162274341) (lf 138549740404776))) (node (node (lf 1695919) (lf 16040583343) (lf 15906513101) (lf 7584211023)) (node (lf 7969822190145161576584) (lf 4362543129) (lf 120960776315028) (lf 3162371)) (node (lf 53330676293661) (lf 9298023808194401697948) (lf 8265136760400524181660) (lf 3342661)) (node (lf 2066251531580122365960) (lf 125908377182403) (lf 60480119652390) (lf 123157785346106))) (node (node (lf 29138736029715) (lf 132504104607919) (lf 16040730831) (lf 132507192107217)) (node (lf 837756402579759250) (lf 279256166205636634) (lf 52232909905947) (lf 3260685)) (node (lf 1008911880453062808) (lf 12819325103) (lf 53332690051153) (lf 3318163)) (node (lf 8560118009301034107016) (lf 13826064583) (lf 7584161865) (lf 131954818023496))) (node (node (lf 117110136283283) (lf 33538661834773) (lf 114912858317001) (lf 9445818463007429755056)) (node (lf 12684861595) (lf 68723839311931) (lf 53332555817045) (lf 3195163)) (node (lf 55528894275619) (lf 9445602264933595545776) (lf 123709622460577) (lf 1245208)) (node (lf 3288703013) (lf 7969930299079227113608) (lf 130857723052202) (lf 125359358771296))))) (node (node (node (node (node (lf 141841429446674) (lf 138554572243056) (lf 141841429446674) (lf 141841429446674)) (lf 7315365933) (lf 1486230763086635074) (lf 62129722662989)) (node (lf 810733705035423890) (lf 252230719546621972) (lf 132505178579145) (lf 2072701)) (node (lf 12684861589) (lf 68723570860061) (lf 68725718605909) (lf 3277089)) (node (lf 10773132750418941878306) (lf 4765294659) (lf 9445746397716005126304) (lf 138548666662936))) (node (node (lf 147339658756124) (lf 7449468971) (lf 6241787981) (lf 16980484301)) (node (lf 88520954929301) (lf 1368215) (lf 51132995510293) (lf 901182)) (node (lf 12819095707) (lf 139100906021037) (lf 139103053766869) (lf 3162419)) (node (lf 1368103) (lf 55530505183301) (lf 130307766132933) (lf 1474612))) (node (node (lf 3422724115) (lf 35737416605737) (lf 1695823) (lf 909359)) (node (lf 10404368998033204142098) (lf 12416622745) (lf 123709622493337) (lf 3260675)) (node (lf 123705863954589) (lf 4362592315) (lf 6510338079) (lf 3162443)) (node (lf 97318121824421) (lf 954875284611965122) (lf 860261) (lf 116561118134336))) (node (node (lf 46731190542357) (lf 864788446912544936) (lf 16040845519) (lf 141303419347177)) (node (lf 1946378261) (lf 105016045559963) (lf 423388398255423514) (lf 3244303)) (node (lf 6644080675) (lf 35738356162593) (lf 436900847076114464) (lf 3342701)) (node (lf 102815948431523) (lf 468418346611163204) (lf 128108474212521) (lf 125358553464916)))) (node (node (node (lf 13020446866) (lf 15906218155) (lf 120410282221763) (lf 68726792429645)) (node (lf 152834129715218) (lf 103915996881045) (lf 1080978823360118984) (lf 8389361724)) (node (lf 1302559) (lf 68723839311917) (lf 68725987057749) (lf 3227941)) (node (lf 125905424130211) (lf 5033746499) (lf 6778806339) (lf 109962437656616))) (node (node (lf 13691617436) (lf 11879702699) (lf 7315628109) (lf 132507057823917)) (node (lf 119307817394325) (lf 35737953542169) (lf 414377900465750036) (lf 141304224686273)) (node (lf 14966841503) (lf 139101174472885) (lf 123709890928845) (lf 3211583)) (node (lf 1324083581899038754) (lf 11953940561512800755778) (lf 129757943210180) (lf 131953475846196))) (node (node (lf 3422773267) (lf 11216124826914795126824) (lf 6375989323) (lf 1974385)) (node (lf 102814874558611) (lf 106115288703145) (lf 123159866671256) (lf 3350935)) (node (lf 123705863938201) (lf 4228341791) (lf 123710025195727) (lf 3342673)) (node (lf 128104984289445) (lf 1026937276964864197) (lf 7584161865) (lf 125357211287616))) (node (node (lf 10182981046451145187346) (lf 3959857203) (lf 62128917192783) (lf 141303419314385)) (node (lf 4093911069) (lf 104466222637210) (lf 122610245001371) (lf 3178773)) (node (lf 11208532131) (lf 292768064398032928) (lf 123710025179345) (lf 3219847)) (node (lf 11745452195) (lf 119310502125765) (lf 128108407095464) (lf 1835104)))) (node (node (node (lf 145140367032329) (lf 15906349229) (lf 13893198019) (lf 13429788191944442740780)) (node (lf 10671546515) (lf 103366241058964) (lf 5704933395) (lf 140754468831452)) (node (lf 4228112411) (lf 95507501207548606221221916) (lf 68725718556749) (lf 3162411)) (node (lf 99517413531813) (lf 13624713411) (lf 1876069) (lf 123156577386536))) (node (node (lf 148439304618014) (lf 16040452267) (lf 15906480331) (lf 139104127590573)) (node (lf 6789122479188201341064) (lf 3825639449) (lf 121510330671253) (lf 141304157569216)) (node (lf 53330676293663) (lf 139100905971869) (lf 139103322218653) (lf 3178821)) (node (lf 95668787273890) (lf 125907571876035) (lf 1062977070777794724) (lf 116560715481146))) (node (node (lf 10403111059) (lf 106114751783085) (lf 14027448523) (lf 508967238280806448)) (node (lf 120407194820755) (lf 864792845361676440) (lf 52233044189211) (lf 3178765)) (node (lf 1008894837821505688) (lf 106115691405471) (lf 123160269275294) (lf 3162463)) (node (lf 8560118009301034123428) (lf 1468216364308684866) (lf 62129454227497) (lf 1638472))) (node (node (lf 117108257235091) (lf 3959840787) (lf 12396644407632502292552) (lf 8892402629997261095088)) (node (lf 6241624093) (lf 1548349) (lf 120960977551514) (lf 3227927)) (node (lf 1351717) (lf 106115557105825) (lf 141302345490593) (lf 105563317338136)) (node (lf 1417261) (lf 128107668906181) (lf 16040681643) (lf 123159932829786)))) (node (node (node (lf 13423149193) (lf 3288719399) (lf 1679437) (lf 16175177901)) (node (lf 252219172996694036) (lf 1515671) (lf 1744981) (lf 139104060407996)) (node (lf 10805829783) (lf 139101174472891) (lf 123709890977997) (lf 3309867)) (node (lf 810742502202319010) (lf 55530236715075) (lf 486445941139456068) (lf 102266661453876))) (node (node (lf 13825851550) (lf 8781505959783715651750) (lf 14832738501) (lf 7584210991)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 118761551593620) (lf 3187075)) (node (lf 53330676293657) (lf 9298023808194401632412) (lf 9298167940976408625308) (lf 3162439)) (node (lf 3837174995301750325284) (lf 117111747322053) (lf 57181181886502) (lf 125356808634426))) (node (node (lf 46730922074131) (lf 106114751766697) (lf 14966972619) (lf 141303419363561)) (node (lf 981871590655615122) (lf 279256166205571098) (lf 423388948615282762) (lf 3293453)) (node (lf 1335331) (lf 12819325087) (lf 53332690051105) (lf 3178861)) (node (lf 1400875) (lf 13826056386) (lf 7584161833) (lf 138551887888456))) (node (node (lf 99516339658901) (lf 29140480991253) (lf 123709085573325) (lf 811091)) (node (lf 14832345243) (lf 33539064504365) (lf 53332555817037) (lf 3244315)) (node (lf 29140078370853) (lf 9445602264933595545760) (lf 141302345441441) (lf 119856968712216)) (node (lf 4094042157) (lf 8560226109437932765320) (lf 15839346858) (lf 131956428636256))))))
set_option maxRecDepth 524288 in
private def p2434438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ec0ba497f83e6254c2fd497d92a617e24bdc03d08be180410781f492f3118c22f839892ef04a406e48c188ce19342aac0390aad154e2aa803b0aa51ea632f86670bf11d463a887a90d1522fe25f810909711ea634683030f5614043d4488b841217ea3b5c0090ed5219e47d868b0c0a1eb23ddc5fb0edf16d43aec1710eb91db60c188488ed701f43b4c2950526084c0d047518ea21a2a107c5f9041e18023b0c13f05720dc23aec20b033d1d463de85010f751d260c088428e6b1ac445f47278b8a222a38cc35310cd009e39a8026800f1cd400340378eba00da365c75d0d951c263ae87088dbb1da436e46cd8ed21b32363c7690d8d1b163b586c48e1f1dac38746f78ed61bda379c76b0de51b563b586d48e2f1dbc3b0470d8ede1d22378c76f0e311bae3b7870c8dd31dbc37842798eda09e2370c76d0e2d12763a8849c84f31c9c13c40378dd600da36ec6e9006d009e37080268db71b6c01346cd8dba009a003c6cd000d1b2e36580068d8f1b1c00346c58d8a001a2e4c5c9118122de35788b69233163448c48d1855e2342476c5cb11d9069610581a492eb04fc157836c92e7006405e4971883213c24b7c4190bfd25b62c3858102a613424b5c61b0d3125a6233845b0cf5259e33a845d0cf9259600c840292c710642344961803202fa4afc5f509ed257607c837e92b70edc1cc49598c4617e421985ae92af04a4177495580ba027a4a9c61d0c3e00ba4a8c81b0d31253e0f582ec929b03d434746e38dc600da4a5c43f0b690ec61f583ed070e0ec24a4c515128f0c5434749458a8e1aa2032c065062a0a124a1c0f505091b7e013875d0dbd250633f859e927f14043f1493d8b1a1f9a360c6c1000d1b6601386d90e451cee3b5873a8e731dbc39c41a582e2069249dc019016d24e6280868a926f082c176493588f2207640e8036926707cc1764931876e16ba120c241034e0752497c11d01f2055a496c65502ee09040ea492b85ee1a32428c2c906322142494c3c10b5d249e17a82ed01fa20b244dc62f11351cfe3b6873e924b149c34d892389e613c410b80fd124310dc017490b8a2a242c347491f8f2e1ffc3de824b068e0daa41dc35f1075247629d8539005d14d629a8537005d246e015802d067124662e385be922f0a541488107011123062c688c0922b063c2d8491384220ce2371c76d0dc524461378282921f17142cf490d8d0612aa485c0ef0ac924261648384920f0b541bd49058c721a9a481c63b11fd24062f1889091ff150c35248fd868e1a9a373c6e7006d23ee181868e91f3181434548f78c9a17e247ac083017d23ce1a286a891e3180c34548ef8c761a9246fc3d111bd23b60c1884291d718e435248e98c06167a473c069050d239617b868e91c704fc2b248e18496195246fc6390b75237623a865291b70b0c1c243a7874e167a46cc6ad0d2d235e301869e91ab125424b882291a7016c14a48d18272019404f46c18ede1b02467c13d105720ac01b48cd80ca0a12465c2b104de0be414146d78dae009a464c5410b0d1afe2ec88c08d7b1afc35e48c780d212aa462c30d0d1d230e034828491830ea42cf47478eda1d1a19ec39708660f3219dc33d00520cea430c6af11822154318886091831a6c34c853b10f92236244888c90ab0ccc42a48bf917e14d431a8696917f218c34b86990a6e215245ec437083922ee21f83c6917310fc1e648b7916e18cc3188831005e0ccc34d48b78d2e1a641988830916b0acc00880a4906314b441848b385aa054c05e48b189961622457c32f052522b6132837c91570f0c26148a9842600ba398c03706a21ba43b48730914f066c2f286190b611136225844c90b70b3c42d47578eda1d5a452c31905211bb6167826506f51b3e01b86cf0dd9228e18182dc9143036c27c489f8d0612b244ec3250d3d226e316802e91330cbc34d48978c8a1a9244ac5b51127180c3464891878616ba447c6310cf92236316867c90fb18c443e488b8c7622262c685ba910f16342df48858b1a18ec2e285bc910708e401f488187a216ea43fc5450ad2113622686a490fb18cc017487b877e12e237dc76d0df521e635484550d4d21de17b869a8dcb00dc06386e50dfb1dbc37e487588120e62439c6410d4921c6132838290df0c94177486d851e16d2435c3c5005d21a617e868e90cf0c7c1774865877212e2431c637005d218629c869690bf1504354485d8a861aa242dc2650709216628e84f290af0ca434f4855866200ba429c63b0d4d21460cd8290909f1b24063484d8a021a3a425c3d50b751d0e31086988e3b1dac3a146c3806e1b94361871903c11b2638086c90e3a0782424c26f06060a0a423c43f005d21161d485a2908716342d04841865600ba21bc435086d20fe2d985b1088218bc017483d8b6616c422083c69077119411e803e886f10dc34b483982ee16d241bc2ef025e13ca41ac0db09e520ce03184aa9043001c0c28820906314ac017482f8652206a416c5fb0c02085c21b802e90571b94414c0270db31b0c36c48278d7e018c35ec6bd000d209620d85fe9047001c410c0270d7a1db436b481f8baa168240ec6e30eda1d3240dc6290c4e00ba40cc31905dd205e186868c902b001c01b86c10ede1b92409c6e5006d20461cb85f8901f020c25f480d833616ca405c5cd0f5d20262e385cd1005) (q (ReplayFast.packedGroup 6 0x26fa50ac46f0e0626fa509c3050d1a07ec16d4a11869e0d344094a098c221d22061c0c30f4d26e6354834d069e1a3c345856310ee0c14214882a8ea710c424640c38ea6030c50482b5137124fe287893e93731d4c06189b914131e5c500ca090f2926e63a980c313721d463a887f7060609bc47d887385ba135c3544751860626d44d687f7069a0d3c16c875111f610bc28588290dbe204c3b2854910e6184a4dcc0c3132b280450489b881db21dc2b286e301da2652500ca091401283e08280be941b18ec3f44a098a0223ea502c58d0b96168a4cdc1171409247e11281e08ea7247c26a80c313361e5c15a87548a37146c36687528eab0c0c13788fb0d1a250c217851b0eaa26d4013499b8186266c5048792871b09bc48882db0d4e08141c649ab935601ba504c4d5056a26e6137830311f6252416e86a90a26151c502499b93361e4a37cc513137107e60b181f903c1012e1a3834d069e09bc18186f911f625243468911050a144c102805d009620a436686d70dbe1a9440987010dc21d9432080c70c260b840be81e08df30c0c47d89490d1a2444289820510521be4409499b81860ad4504495582f2078237cc54510ee1134289899b0ad1012e1a6834f04de15142af86dd10261c0437c882903f60b84063804b12a9282e1e185b694131354500c8fb0a2625241a6834f04de0c0c48889b5140a05e436f8a0105c11c161a3834d069e1c12503c3c309711c164da8829102615143824a0584de26d414286cd008a280e38080c68e0b1c14409844d028215a248fc0c3123e27fa500c71f03c127fe13789fd86061a3416d86a70c06077c31c85fa923f030c4fe891f0f2d27f61a6834f09aa27de15a826f060623ec34689dd122227cc142842f02f2018c36b86fb0dc2031c4d3c1e105c1247e28788fa90ef15144fe40c381861e9a364c46f0ac5175e31d87ae87431a6c34c863710610186371881313be272c25584a907560e8c36b80610d81019e371881313be019c4e584aa80cf019c02f86d707421b02061c0c30d92200443b85d70fc921de3cb89a70f9a0d1c15682f9135a1ff416c86a70d5221dc315891e90ef115417c8877022a0db2364c6c90fe9272e24a84970d81012e025808e82e705cc0fa498f82fe232a37fc9b513e605e40bf89f7069e0d3435181bc8d93272c06186c9134e2632364c9a70d9106f64ff8141131d05a6137828700d2018c4da89f30d4e1aa42a385450dfe279c37188130da21c0c39086d70dfa277c0a080c70ad60b8c238847302d2005412881bc8dff088c113822b037a0b8c0df80c70bc21bfc36a801493f7088c11581be871b089c415417f8d5215142a386a713e605e4137838d02fe277c323881290ef135443b438d906627ec24a84a9071a1a124fdc6c70d8a1c0437380c7044e0b8a34ec69d09e60bdc06082dc93f31b8c40986d713be0eac25849f793e61a9435385470a8a0d344f3c6e30dce204c36b89df074220cc36246c98d921f2243bc9f304de1a6434b82f709f60b7416d89e71067125c41943a1892a0e8425446c985f224444fd88770a8e0d1c353817f02f20be41a3826f09aa27cc142806305ba0b6c06382270d9121de13786a9069e0d341a389f3136a263c4ff814100d227e414289f710ed27fe38187050dc6277c4fec44d0ac527ee13784d50f1a0d1c17c86a70d52151c2a289f3050a0b7416d806313cd27e634c82f7118527de296881a93eb07a42fd49f384de0c044f8c06b0509272e06189cb0fe927be00881c293db18942da49eb80220fb24e5c5d70fc1249630384730ca5248e0c1858d11da191c4e540e584de0d1c17c80e48baf149c34b85d70a8224922ebc92305b21aa41a389a90bad26b60c189108baf149c34d8697042e180c19c810709820e6c310861b0f9e175c2d2c1830b49248e29389230a8226b24f4c63b100d279e11386e481cb0a1416e836b12ea0db402280e5048601bc37986e692471a6c491869693cb27343e349a7934614ac29689a693c714144cb49e18c761ffa4efc5110a1a20a24eec2b5136b09bc4da49db850e129633f84a50b45276627f882893af13f44eac493118d274e24a84970d79274628689b8939f126c36249cd868e1aa24e5c5a31393204c2168828938f1a6434d853b1035271621689c38c2a009c3b349c189321a124dfc1410ad526f60d581a9102926ee27f89b988e2158a4dbc24b06d526d617f89af82fe0a0a45ec621117a267648e8696917b18dc34c8213041a16d42fd85ff077a118445e40c3935e26243f087ed0f4e1fbc24984fd095613843548069018626724c9c4fd118e264a4d9c4fd095526be3fa89890d520d1c4d749b1869e0d3441549af93521f224d6c6a9068e26a43c649ab8de61b6a4d4c9a30a7614e44d3c81b133f215434c4007875e001c39e4393872612ac254806307c610944cf49a584de1a124c8c9910189268e34b869b13430ccc40d499f875e1cdc2ca86bc933b0d341a38992933705043668706933314344cbc3ab0951265638181409327124c27e85630aca113436e87070282039427049918dfa204a4c7c56510fe1434415498d931a0aec1588788931b1e3415a87a093170d1c3e449898fde150c3f6498788b6118c20145d78f1a175c3e8492783e6249a237c47308de20aa4c2c085065a0a4a4c1c89b005e0f142da4981846e) (ReplayFast.packedGroup 6 0x28e6083802e904305f44104a37862628d6308868c94671644138868487c716342e2863b0b7618ec352845107c61a9c519811b0b8a163430286cf0e8a167c228838707ad0f8e31d85c50b1a181432983e30b3d28ce1148884914b0b444524a3188a228be08d8812945b01741398284945712f425f810b10d528a64c2884093bb152444b44d789ae0c0c113864f13b9289e0a589ad84ba00fa26bc22711ae135c3fa82f7056a26b43f883470f9218ac35683310a6a1a5a512c62b0d2d135e3fa86ad09ae288e29b8950944312242c54a1f8b1a1a12500c49309c1269e02980868dc3098c33c44d78d5a1a6a113c1690f2505e60fc82da82cf059c0c44169844e280450f830304de0ad447d868d13260a0c431860b02f2214c0de826f06061b5c0b486e109ae269a50fc30313bb0ad44d689dd11f61a340de8a1d885e1d4636f8750942f142428589b093ff17c42d843f187e20e541e4498b8a3a12f2113c2270f36262c3c689a3868e214a4c5c2270f3a235c128c6b1134614dc50e422784a2089a431c34d13b1209e31a8862894b04042c5425193161fcc3fa82b504de177c46b8251142e1fc40c189ff050e1294342858f0b22209a50ec9a312a20cc429a4a178e6a235a128c2b504a226b417b87e10a621a6a128c73513521f9a0e0c1c50382087c1284a0191de1fca4dac477004e1d3a413c26f136a27cc14388270dad27fe1d586070b491cd63a183330e69262e46b89ff044f0ad450a8227131628043e44505874a14142544227856a09bc3e8834705f226d411388ca942b23bc4e687d0844f0b7411382da94030be44db49ff8d621fd24fbc63b0fa1276632186a6937f144c305868a933714544cac3070d1d264e182898f8c1a1a320e1c2230456070a4bac595035216f24aac39708660f224a5c2430981235e02587a68f97252c3e547f988e610b432947cb8b6a16c432f85e310220f1a3cac49309511d6e11081c283c3149c25e416d82da07820b4c6df0e3e0c0c13781688d87182c329422790f21a9c0bc8119044e1b0a0b4c849133605a23aac3c3097d1d463b2861281cb039427846ff8786178c033c6190b5d012e033804b0f2e0ad43a884d50dfe1f944ff834f069a27da37fc49f056a13543aa404b80960e3615a87928097019c37f8a0109aa012c35488790a8e252418188fb0d1a144c1c646ff932a019a372c5b50eba17fa180c34705f225d2033c7ef00ce1fd2072c12909ed030e2b484270ac9019e03380c30d4a18ec072424381f6015404340e584861aa2033c7f50f26039403389dd06021a9c4c4854104de149c27980c105c60b7417b869f044e150429384f109e615142a388130de2078420d881b02be195e068800e860327740618989056e1c1429386a3068e15143e48a110d5e20a43f9841f08e6177c42a88d70ca50ace3e286af0fb9090e1a3824282ff206c34f40e580ce1fd40bf80c313121e4c15a81bd13ba150427d84f3018215742a28547093e09bc07282b30d4e0b8c11388130dd21bc40f0800102f201bc14342b38486177c4c742438fe61abc3e441bd84de285a0bfc0c313121fd42a0852709e603043c982b513ba15142a3849f04de03940bf86a705ba0b8c17b8301044e1a7c36e8707137e186c3f9417f8a8a151c1a68a110dba1c1c3e486f104de1abc3f989bf060224440b4c95505c1019e03387ee81db1b743ad854c80cf030c0de81690d520d3c1a6834700ce1e543c884931325019e3548347069a0d3c35280ed0566019c3f587e30f8e1abc4ee87e90c821c14508882908de13fc2b140ed8d520d1c35286e50fd61f8c3e382b50d5e1fa43208a1113ba03b428189d881db1aa41a6834f0d4a190436e8707068e09bc37f80ed06020a120b4c5430a8e15143ca87fb0fc605fc4ee8a1502d20d341a38a110dba1f2c4ef87070d5e05043fc846f0ad506f606182430cae1aa41a381bd0f3a1e3435788ef0f3506f63548347069a0d3c35284fb037a0acc03387eb0f8e277435787e90bbe190438288131052107c217842b10aa286c2d287e69437188434f40678d520d341a7889700cd06f63548347069a0d3c352826f037a1fac3e382b50d5e1fa432086dd0e0e277437f8a178602250a37fc14108de15a20dec5110d520d1c1a6834f13ba06f232bc7930dfe195a4c7c6a31422194c364c42f1051195e3f0854509aa27744ef8a1102d105fe2a2854700ce0d340bf4169856a263c0b4424384de030c12186570d520d3c1a683470d921e743c8878d056e01a4357879b13e60a142b182ff08dd1b263548347069a0d3c1598a170fd61f1c4ee86af0fd21c143644a178d520d341a78a16943305e41434a1790ee019a32bc26f0dfe1e743c882b700d212c44f9828505f20bfc3c686af0f36195c42948cd8c4216d232bc5450a8e0d343518a110dc611bc4148721085a093432b46ff8dfe1f82382c26f0602233237fc6ff09aa05fe03482b304de05fc14346ff8a8e15141a6806780d20acc13789dd050e05e403342438f26030c12186a90d4a0d1c37287eb0f8e1abc50646e58d520d1c1a6834f13ba28540de42438fc2030c3828a150a8a151c13786ff05f20ab41b582dd0486135441986e48dff13540b4c2b50dfe05a2382c705142b0ad44f94705942a009415a8704942b0d1c1a685450a8e1fd43e486af0dc628543f949bf88de))) (q (ReplayFast.packedGroup 6 0x2e76325803e9737171c2e987989733081c0504b978b8e0614421820705052e562c685c70b3d2e4e2948525005d290e0418b928b67066c52185b308822b6a5c9ca4f052a28a45c8c21302160cfa32ec81b0bf50b9e194832705ce00bc418841309e9196e32d865c92af04bc4ab4b8f897a130426283c8971b14bc299802e9717149427b4b898bfe17e411b81f4970f08d40fa4b858a5614b45c1ca4d12a12b3e5678696970304241494b7f882600bc2918b7d819a13ca49ac8ff09fa124c31d8934927f049449f4b7b820205525b9c12f16e52de6283868a96ef034c1794b7583d617ea5aac5e916a92dce09384f2931f139426f8119131d2dc603d805896df17a433e4b6d83be08625b5c1a7164d2da642a86a08ea704ac02c445788ae1d4a048c091001d2d9e0a5803e96cb15d40a889530cf1013e02780c496c7118c4414b618f7e060c3c54b5f805214fa5aec7c10c0a1efa49fc05701b9243e2c6890e8fef24fc3f285070fed2d6e22b843109212d6619e84f909e203fc21f853e96af00640ee4b558032076a5a9c23b007d2bbe49f868a872719fc1c944d784f6135a0b4c1b902d1012e13d804a957303ec01744d78372135a113c27b044d1f2e30c87ca94cf102457749af855a26ba3a4c5cb0e9125ee233897a9413172c50444218592299a119c389084105b60fd816c82e708cc0b9417182e22ae222cc40108b21012559c05715652d460048195122d2d3e35d8696919f04dc4674a7f865e29fa5a6c5430a02158a5a5c283051609cc037405d80ba0a1a58ec9d916390ae600882b903892d263ae82ec810f00240434b47801603725a2c545112d2d0e0418b4185a60a5259fc2c505212cf61678290967705c40d0488191020ff259cc1f30bf508861b683710442093a59bc00902de245a4a0c94109512cd6187868c966716440b085a09663191c3538229164d28d61828a34965f002c0434b2d8a1e1a2a595c201040e0dc2594c42f085215aa0ffc1ff049d2c9e2c685bc964b05dc1484b238c121b5a590c61b0d3d2c7e30d8696963b190c32c48398c0620e258dc0f106d923d626388f4963315043524b178a1614244144b1580120372589c60312552c461888b0f8a321a3a586c30f0d1a08041b84ac38a2e0e942544245848a2b0a1d7c599075d2c2e1a289049613088c1b64b078c1a1a340ff8654960b065414b4b038692191c3534b0185fa1a3257fc30f06d5112e22584550ca52bf620d84f091871764422489f856e230c034889e91331abc44c4afb84020daa46cc61b11b12be606d82f2929b0c544a6828a95ef173c46e4af581b613da50cc27114312bce04184bc87bf100c1ef840495e300dc38ac715035d2bbe31183bb0bf211941cc4aed85860a4a575c2650ce92ba619282ec95cf042445d8ae580160222571c1f30bfd2b6e14a8291020e2b6a570c29115bf0c84191802e95bb0a5414885b10b66041c2208adb842e00ba4ecc22113b12b66345868f0c160c1c36b4ad785de0bd4085820d005d2b56221810b005d273e24c89ce95a709d434249358a8623fc25483ab0752280435488770ac6045c11689348a6f2b4c29b853510fa0c9c34c499189ce137c08b80eb13212b4e34d8697065221f2568c4930d092b3e40d83370d3516b626085ad052d1be624584c50b010e9e30783a688db1be42b1856508da03bc4154acd8d5e099433e42238d4e21e408a822310252b2e24586b30b15294e52984f2959304f42888564958f041c0434ac587ee22ea561c24910552b0608580ff05e12afe26480b8957b10cc20e426b842209aa55cc20b03e904160828156945f112c517482187560e8c41041bf8b1a2aec55c89fb037d2ae64218749157106fe4de8813037e080441449fb835627ec2de4abb83022ae60bd8822956f05f41388286956b0b241544ab3824a026232ec65d0b0d2ac6184818505152abe1888aad8a161a3a555c54b0d512a260db823b151119c61bf837b0ce21ad22c7c39f0b1e168a554c34b10552a9e287868e954b13c4551c4670bf1045608981150d512a861398684953f0b1414a4a9d864a0a5a54dc5070d1d2a66249850709552a5e23a8658935f0c244d74a9583fa0daa549c30b027a0db2548c50f11892a3e0f882f4951b1c3c0c44a8b88a216ea544c2330bf52a1e186836a93e30c2c4f84a858d5221e40764a839396204a540c4fb0d1d11de226847694ff1abc34c45a58c1e169453ec42b0d15263e02280c486270c4c4c748ad8a861aa4270834501820bba396c6af11590c5e28b868a81431b343968316802f005c0504a7b863e0bb253cc31905d929de1a7894494eb0adc4614a73892612aa538c36f01de0daa537c65906ce15aa536c6410a8a1a92535c17d139529a6181868c94cf06d41ac82a894cb0614184828294c707c42fd45998d161a142cc84a88bb7176c0c185a094c3274c385818694bf163c2c886bc94bb092c52dc63b0ca9296605f80bb023e056252bc61b0bf129561d583a31045294e22f84f694a31894311802e949f020c1494a4d866a0cdc01748478d321a5c19a8337108d22a634c86970b62042c4544a4b864e0ca448e802f08821a5a524c0d309ed0f7e1ca83de948f0bbc10682f4948b04742c14a43833616c2520c24b0bbe196251fc681050528f60918154884310841d64a3b833618943118291052a) (q (ReplayFast.packedGroup 6 0x31e425e4c7f98fe2f2c2f4802b005a10cc6398c6298cf0c0c1704bff83de17ea445c33d0bf10a761cd8bff087e22e425b8b9305460f245e583f518ce222c64184ed0bee320414e800f012e016214ec19102ea0a7414a4c839906003c06b84f9190b04b402c4c8383d217fa445c6b91115319e35c8b9f1117222c33c4bff98ce2f2c2f4802b005a10cc1e58c6309ee31dc072897700122e7c2fe81f5097a00f412d8c2b17fd033606680d718d9319e2f783f718ea0efc25e8c7718fe320c31c85f70cbe2c641df85c309e6319c55c8055001e31740c88175034e1f2447e8b270f7d320e1cd8c6f18f3154463c8c8191ae1efc3c58b61140931fe2f783f718ea12f463b8419077e2e742fd81ef18f631f60f2803e98f700bc03dc07b001d31e6042807d18db31b40174c7789e231ac27b4c75879a0cf4015802d09e231ce27b897718e300245c44c6f89e62ae402a8c6d93ea003a635c129184131a62f782c5153e072c1544c6787ee0fd42c04c658f7e0d1c3e74c6392aa0f24630c43f09e1316e3e183470fa5315e0c187b09897149c45c42a38a3a22e2136c25b036a08fa118c23104da0e5c2ff8c1510220bac27c812f0545306e0f585fe92df11a401f426d8462306c21f826d172625bc1738bcb8bca17a41e4496f92de09b42f683c30be125be1188353183609b429382310a3a2e4c35c896f007a309c5e5496f86be07ac4b74c47920a17ea4bdc0db001d09b660d8231087e22e445d85ab0bce178c1368523005e0b9e60a81eb0bf617fc20c864c84db10fc60a8ac506be0d4c13682e70a7e034c27c8419007d12ce418832707410b9e41882e703d60862118cc1b182a08c40068c4712f604bc01f4231983608c428e8c5a847b119c2ab4231983612cc11e8c150b5610fc45d83f50bce178c5628c4b0a4614840178c33180e08c462b4ac589d217e4233864c896712cc5624c5b847a16ac60d8c4b096e0d1462b8c5d0bca305a62bc29b0529312e2d5843f1176179c2f18c5d180e08e435d8b850a7d311e005841b188d3126291802e86c3211c60386ba84730424085829684631adc2c4812116f60d8411c82350462086419d8075187f05d400749638f6e089c3d243f1858e0a52151c467007d08f660d823d09d230fc09782a3172614740978c5712f6155a151c8b9001a25ec01f423d983610fc1f88c4907ee0fe41fa8c4b0a3a14a425b852717260ed4151823d007600e462d864d13e908f635a8963047a0d8401f84190bda13e412f82c9127e02ec497838518bf08342ff4c5783d225be4b7803e92c7305462b42a39726149c28e85e912c6192c32482a3189f0d6c01f42a3989e316c0f482a30322317646b87b892c7258c4fa8c5b189e0d6401f4c5b8256049c62cc059001d315e4b1803e98ab0c0c17e87a098a71efc43487ce98a321041494c4f86c21ae45e5c23d179531364208aec989310fc4aa8c490791312e45c833d1893002c623c4f901fe049c06e4c4595be0a5a4b8c971007d310661d8c41078d23ce2a088f2988713c427989551842302a620c02d171130fe11e85f8987b00fc22f8af494530b0c5148290987710cc1cb83c6987318ec3e04c3790820a5a61ac7c3044e1ec2619c7b9044e1e9a618c26f05f20b7205cc0b905ad30be35c86790bd52d865b0879e985b0b0c3b44c2b8ade15c433c4bff984e2ffa614c2d30525309e1fa8439091930960d1821898471abc33c4c2180aa303a60fc3f508720f3a60ec02b005a0cfa60dcaa516e6305401f4c198322086260bcbb70d4d305611e82350bf5304e35986789823301c0428191005d303e07d80dc981b235c3e14c0b87ee12f2451c26f11452a9620c8aa49813215434f4c0790823016161829097ef2fdc3f34c0385a2293a600c26717ff1ae433c4bfd85220a5c163808885470a8c0ba4bfb8d3e1a5c18f86ba97f306cc0ba4bf78a1e1ff25fac291052e0b4c0444bf3902e1a2c3e38bf18a1e1f325f7c329005d2fb60178beb882625f25bbcadf16ed2fa6015802d06812f9e2e38b2694431acc5104be584b22f8e1ac83828c670cd4319869897c3130402d828497bf149c310869697bb19e4339822f041217941334bdb89261fb2218c3b307fe10c41cc4bbd805e21045de48b1891622c25ecc5e50b6509de13b868497af065c14c46d38da6004a4dbc2bb136d185e01387670c2d2f5600e81d497a71c94110456d8ae215b425c4bd1812a0aa25e7c30d06d92f361a982ee979708c433c470f8e1e1b6a5e4c2f710992f1e20d8b88978b040c0aa4bc3805e0f1425c4917922e022401481a09783131c5c684bc977f065414a4b7f8aa22dfa5dec07f05252eee28384e490830cb442049b3892626ca543c4f309e2034c364c413005d088e1868a8706da205c4628201044603c43644bb9864e253a56dc2c515b528f62c58a3d0b010b7e34c86970a72293213ac2e305be09d413b8307060a208a5dbc63b0fe52ed60c68290962f1a6c34b86311499285e4318b17142e190632085490d49285e1a78993142e1b8c56c4b1790c6264c35488790a961b8c4098b1715b107be0f7803e976706cc2f84bb18cde161206fc2f3024e037a5d7c35d007d2eb618e831b005d2eae34f8ba986522e9e193802e974b1a6c34b8329104d14de356853697471e4c5d0c2bb0f912bee1038afa952b080c54a4b9f8c92) (ReplayFast.packedGroup 6 0x24bc1df801d0bde039421c8a45031a06c42338125039a1bb414881d3185d07362f78319051a30bc0e682a8929f29142d583c513062b7c4a74a45948a31a20f6c8b900ae08c425e8c5500fa2bcc6368c7712aa17bc00e8c6301ca153c00781b1831a00fc0f681b104b60bb414681d498ef12f404283bf11ed31b662a807d010a31a62f583bf15be00bc17681e7001d31560428a45878a23de56f894f005d22e602b8231148a22e447b88ba988f0a5c059829098832cc44154a4580ae08c45228af595ea30fe571800e987317e4445864c91ef16ac1e08adf11ed2916219833d15be16ac47bc2ed05de31140f58ab8824b049404c4555807a15521b0c88b154a23da0f0ca450fe9015e0f085ab00ae30e429388bb0bce178c2908c5d0a4210fc1b04c3980ae10fc0f085ab187e178c2f288bb096e13ec28e8c390fea0a8c4728296987f015c27d81e10b5608c461f88bb0be22e4c28e86b51882097c3fa88e505920df2620c7f511ca2cfc1514c3f887e13ec2d585e70fea30cc3dc8869180e1f22151c68f18aa1e7c46287b280af078402b869f187e31042f282a3078a1ee434b869f10aa1aec6418c6883bf077c6234c6990aa2a9450a854109e603f401f802f03ca197431c88fd0f91310634b869f187e17c435687a90866293462e4c3f8bce0f042f18a4d10aa15bc31d8c278f72089c5eac8fd0f412e763da83470f892b1607883708aeb2dec2c2456f8f82089c3d741ef8f861ef428787b6824b04b409284f480af07840f78aa5078a015c2d58231184e15bc5ce85fb17fe30fc2ab84f28adf2a942b786b3173a17ec5ff8c3f09e62b14370820d04c615d41c04ac583ea31ec12e8c2b097915be5528b9d0bf62ffc61f84f30ade12f4562803e8adf15c42b78bd4987f195c63e8982986b03442794c2783c207bc55283c500ae17942d58255184e30d461ccc0718b930d612a86b917662f565ee85fa976718e44ae4aa3963213ca4aec7c904af23f43dc42558aa213cc066811d0cbe19842c341ef83c2015c2f18c3b188217e42ff864901ca07ba0a2c081097902b60f282570431015e61a81e10b5608c461f85f10546015c16483c5015a1ad4338837d04b2097c017895d028a04a6529803e815b17c463c8c8317aa003c5d981ef02e9015e0568c3f186a07842d582310be20a8c1e28255096a015c094855712ef10645514129807600e4091812d0252193402c810d18d9015e27984f1083231a426982cd007e06d41548057001e26045ff4255897a31dc20c825509e615042b9c6a5182e27dc1a38c3884ab31a461040ad8d6e30fc61a81e10b5608c42f882a3078a31e4641848f015a12d426389770ae600fc44584ef021a00bc0f28255043125de35b84f30b0e03e44bb40ad897a162c5bd80ad00ee029c1548bb3001d30fe0f08c750bce0f042d58c0718650a8e61d83c7188217e42ff888b00560024151803b0c9930d663a81e10b5608c463f8c350be20b246408be9190e30fc20c85f9118213c2643c03b007231a432684f30bf604b41068173055130d617b83c30bce0f04420896311ae30d455387bc98ff31d40f085ab18fe17c46408be918f2320c61fcc3f17ab0b2401f81b5084209640498bd4990731e42a88c6909e532064208a9f086631da63fcc7503c2179c1e08841186531e620c854f09e130fe61f81ef001d30fe2fd8b53187d31d660b8c738f9231c61a387b898970b6c08b80c6988719641008652923f0b8448f82dc92bb03f44ae4a458fde143c3f0486786fa0e0416a892e87eb1c3c0c3429d895a03d425441e1853a312c0f0886701ca104c4aa869f10aa0fdc1fa86970d76154452284f290cf0a74625886718e21a7c34b8c430ae215044c58c77020e104c017820d11d61972638c29d18960f3419e802b005a13dc63880dc90cf0a7462581e10bd6219c1df8c2d8d2e302435d4b5d80a6003a433cc4b18e90a8e06e81ef08ce13d214ec29d0546219c2a88c6309e60fdc1fa8a4490cf078414e88670a82153c2f583f7007e0a8c445833d007e12f44758ac59116104c5ff85fb03ca31ea445c5f9046e17fa433c29d054613c4621833c853b0784118829d0bd60fdc4338c2d18e600ec01c812d024619345ae800f18f21fd435a8541158a17ec1068209070212f403e888a98f300e40fa85fa96bb0efc2a089f5158a17ec01781730fea12f40428ab511171aa444589cd0f3e2d7440b4c7383c2219c460855718df10642fc4c2d91720f3419e802b005a31ca433c1e1053a17ac5ac83bf07ee30b427d84b7172631bc43387f498df065c54f4abf831605d20accabf01760b540ac4c69807219340664c2d89e2106425e8c4318de306601c864c90cf306443388f90f7d30663e088fb0f5d2b2e0cb829092ef1adc2c3811d02a9222e63287d30bef0f8c3e843cb8526074414b429d8bda0786118829d189607845e585e9005610cc1e58c6309ee31dc34f886112ee015c634891a83c317bc1fb829d18962c7c45b869f0cbe222c1df81e1149a041c19c820d0cb90a76118839b053a17dc21f88b9096e2e4c1518bcb04c632044208acb0cbe0b0c1be4acb990227d461645f7853a0e6c63f80e508260cf44aa8bcb07ee31e433185f71596320460c84bc9597052c5654c19810a01f4420802f1832003a63ccc7f01ca25541fb841317960cf41cd80cd09e6)))) (q (q (ReplayFast.packedGroup 6 0x3174197881d833a20c450d43a18c420e84407875d0bf618e4613480f842618840ca8a4d08262e22403c7b70b5323f43e3455d97aa1e7a1d0c69f0742148435d412580b21884092444b80b223743158125089616d40ce819510622e2450d84131499112e02c88dd0c5616d452286970742084c41843eb8a32145c36b41cb8992203a02cc1cb11ba0164162829f833628ec2da405987d6072c403829f00b217c2213c093001d01661f087f511ba016431c842716fe16d42fc819d032a104c017844b001e285403c8c4c88971a8c60b44278c0616a43118b01180e27da02cc8dd0b861a9c352834d069e15043f984270c062dfc2da819d032a2e242098059005d109e34586530896109c2ae8477903a11da1f5c8070f71072e403829f0396179c61941cb900e0a7c3dc83eb03961fd21f5c6a7107209bc2eb41cb91ba201c14f85f10f720d1442486a5142a175c1648a6907d6180c15b8b7f0b6a063c0e5800f0552024c3be48498a8223c43d38a6911f6180c27d85b509e213cc0c781990826212400748f195fa2dfc27d88f09093034401748398d4e175c4fe89e887d729a441c8848853f23741f586190b6a201c3dc819d0c3206545c48413005e106c52e86a90a82016632b800f09e601e40858059053e0a4a52ec3470c322e24209802f0836003c068807900b20a7c149832d0f91135e0428b5e87d31b3c3a783e883bf077c16d43eb900e18642f288dd0f721e4c1f584d68f770c0c13782da89af1a9c26b87a68ee70ad415f87728eb706ac3ad43eb8c721eea1f4c3e907d6109423d48dd8b4e015a403c5c3024a180c57a862314a218940698ac111ba179c5a4895f05ee1a343ce87d314ba201a5a4c4fb0d161fd246ec60311ba1fd406986031256257e4af82f291bb13ec47b868b0fbe201c400863b11b92bd630c812495832eb45e644b3972613ca173c7df0faa143c3ec41a3987a20d2092c057024a16d447984b3148a2dfc0d1883114360ca4017841315e9068e10982e70346286a522c5e50cbe1d742fd44b389661a5a4bbc35f175d23ce44e819d106113be27682f28327067c1098b4882572b7c1774125824a04ac47989771872106c274841309de2912095c057024a16d45bf812b187e2e9c209841903e6064c2fd8a87005e193460a8ac08257036c475883509f20b9c60a8413083200bc095803e974f015c0078b7f88360e642fc846518712d7e5c984c091d7036c41a8a4705de13e45c988f7021610d429f485f91ee1dbe2c383fb0b09049609285e500ae1dbc2da819d0a82217c1a288eb01a60c8c1774b5985a22ef23b7c76f174e17ea095c12b16b1049602b81250b6a06745af80d9150e13e4209835f15ad2d7e53187cb007d2d660848058824b298c3e585e500ae04942da42f18c7227d2092c75d0bf617fc31c86a7068a104c3ae803f01b2049427982f1158214fa531c64b14c523de28f8c488f97106432485f8824b03640928b7e822713ec5c9868f0aca07dc08946638a3a12e2275c4b90982020c26942f189e60bc41098b92879b00b45af42318dc200ba092c21305e102e64208218811700fc06c84f880af049402b833d11ee10fc1e684eb011613e4296800b18aa037401d8c39024a015c19e88f7087e0f340458831104a08345d8408b91ee10fc0928057079a13ac5ac8523067a13e400583cf07ee307c04580dd007604742c487a91871022e09288f7087e015c19e84eb16b2148c5e5405798aa015c00588f70cc614b41cb84eb09f2037401d8c39024a23dc331852118aa015c1db84cd087e16ac0068397001614b427584f901ba00ec01c87cb023a24fc11885e5003e06dc1548c57011602e262bca4d17f91f2e45b8c388cc7315402b839709d613e400588f701fe037401d8c3918aa015c1cb84eb09f2002c47b80ff01ba0474092843f005e16ac27d82310f9620444128663041a0e043fa87b910d21f2262ac8f7087e08c462a802f01a62b5a62ac8f70462068a5e5cc1b005d049647b8231024a31a42f583b518a9068e6318c1a824b23dc5c9812503460e5c4088c1b1765068e47b823118a9049647b8c690a3a2e4c2758231024a0e5c1da84f90bde098c41287a9041a219a092cc6911ee2e4c21f823100ae04945e58bad03d624cc0d18c5698d323dc11883bd18ab015c62a8b930bfe318e2768a4698af098c5d6821898ab07ac5c9446d975a0bc2089c11308d92ec63d4869889d713ac4088ba78c722c62275c8f709d610fc1188ad700ad27ae3cc87db13d61e0a552cbb10b05260613282c906f525b63d281830f21253e34f83b9174d23de47b839701cb0394552888b007d23ae4758bec89df253c27781b105ea07ac0f8802f020e003c6428c3c91ef23dc02b823112da15044c088eb0bf1291661c898189de0bba4b6c8f700ae08c44a7843309de06c44a784ef05ea25b40f5812d001e00bc083805892db253c27782f503e230f4007494f89ee24de17485fe91ef015c54381eb09e60364278841904620bb441a8213001e249c4c0803e917306cc55f46ed98ae1e72146c6b312d907b60f3802e836307cc17a412580ae08c445c8125087e12dc5c98adf126e3112092c057117204941fb84b50362255457a41cd8632300a0d8c5ab078a3112092c8b9097a01f40078057117208c444e8af3097a021403e81ed129e23dc21984f11716) (q (ReplayFast.packedGroup 6 0x2e9c54340f9972607ac27785fc80ef131428e88590df22a9463c8afd0cce197c35980f9023a015c0aa8bff0976009603b800e802b009402c85ef0ad6186c02b8479002a0eb2253cba916410eb635488b7068a05ec63240158c36015c23c83e10c9e170c57f80150f221e5c2c686a5112e191c0e284fb0a1a1444030856911ae07dc3c58857005d005657f861b00ae170c00a41818b1a176c15d8283135e281418589c4802b11e400a83ad139a1edc354834502f5005623c83e1002a1a943238180802b1a94323801488f3186c20984870a5611120c0c8970b1a186c3278c1f038a13ec286851100c215a43a48181040e2814253847910731abc5b44479931a0a2c3d041c58aca158c08a86e30e9a11e41d584290b3d00563548345112e163430d868707c2193c4e6834b1072305400a81c50826121c22241c580c21e7c0bdc8f117722fba030ca4d0d3d005637186d1057613ec418856511c607dc1b3801500c205ec0e2456b80b215ac3f846d5851601a40a1456b8f261b5401280590bde0f8432785c30ad61fac3f28c0194fa242c5048bb1112e15a25f5c89713621aa2550c99b13611ce63de8307136115ae01286a50c7215ac0158bea8ad7170c02c85ef07c2009436a856b0e721a9432287f50d520d1453e8a09154227ec3d588dd132b1ef442fc9b10a3314644ca47398d4a19143e987cd14fa2a844fd456b8daa009402c85ef07c2193c2e18bb10ad61fac3f28a5d14fa225c354834b10261b8c3a685668ad70d8c35c864f0d4a15ac31c802d0c3a104c2438c010cf208bc2fe46d5804a01642f7848b166a1b5415582bb10be15442a787c90d66122c35286a90c720d141188151135a0e0a36ac0590bde122c59a802507c2170c39c85510a9e1b5435288970d52309c31c87eb0f8e29f450486b30462038c4d887b701a62b02118c9530461237642088dd1031309e35288970d5218e41a287c9007e1acc12e8b6507021fd455088410f4d1b5632787e10ad70d8c2c686a90daa28242b5473980b217bc012873910bf122c59a86a50c72217c3e44a7195be23c617788dd85da034c46e47398b8627345d8848b166a1ce43f587b714fa282435288970d5218e41a2834b102620a40718953005e27d452381eb01b62dfa39cc3630b8616342458b350c9e1ce4504856b12451ce62e1848b166a193c36ac3631762163444b86a904f215ae5d788390f6109e653e89bc804b01642f78b3b04f200943c9424f8d4e191c40986e310521c841278a70804b009415d88b70f91009601287e0875b22dc3e341bf83ee18520ddc345068e1edc5dc8b0e813f04fc594856b084a2e52026c547176216342a288130e2e1ce430a8829172a210c09e83ad070e16ec2df86a303760dba012c5c31762163457f861b07c2193c4788021004a1d240c08201140a07141d186d5183e15142a381bf0dc6125c368801500be12ac2af8685009a027a36ac7490b1a1a1c41c8afb0daa305660a87aa91e32bfc4784c1f916e1f3260ac345068e1ef444e8bb910612cd630e805716bd09e613c879294bb184459a427984f22cec02c8a5d0bdd03be3a680ef08f215aa52ec64f0fea282453e85c317620f8452e87e517ab15142a388130dc620a43a6851508f21a3c077856a94bb2824478c5c307c21fbc5d8858d0a8a151c4788a5d0dcd2f2e2a28547102620a44b6c51506221a3a13cc0590bde2cec2c688e912da09ec13c87f4976306ac3238b26975f0d1462d8adf05da24cc17781eb03422ae414b4ba1885e167a13cc48b16be1f8453e85c31662156c2a084d5148a1a9c43c863901da045442f8ba10a82217c13c87c890bf122c359885f0c3e1b8242fc02f02a2217a46ec1eb005d09e650485c30b1a0f84588836f06da20a436b82fd0e8223744e9868504f2011c00183d70b7e06ec2d0868909552e9e0f589f516ff20940074b5f8c3a104c28f844496370c4458d868e94fb183c53e8b9492db1fd42e1896d09aa156c522887907c21e9c550c58d116228240c18aa30b4620a436b86db07461d0446e89d315421b12522c58d16621a8c08d8a450b7525b62e18b31091616342a083e10f4a25b415a85db0eda16942d186030f6e207431c86a304461f1c35986e1169323dc5434b3b80b21fc2587c831150d2bfe29088d895eb104c2224adb848e2bfa551c315161d297638e88dc948b1144076474f8a26183c3454569804e20a43a7881308f204542b44663898a198a474c5c3073623a402b4567905211e428a813d0acd28ee1058b3a93f72cb4287890b13722e6434749bd96222aa2491cafb0e911b5615d85470a8a1a8c1a4897511e21b9c3a481810402081c36a81c50ec20052478c54700c1237600281a907ae16fa458c3ab0c1e167a1c8c45107220f5a424c6b302a622c241cc183056a168c1d185db085a27ec41c864511ba0d2c42448dd856a1b8c3af861500422e5c13981be90932bec30a875f0eca1b8c36f811506160db241cc183056a168c1d189fb12ea16ec2de86a50d4e114408d8a31137a272c550481d8d4a16ec3538a31070e1ce41d6480f8c8a248a225cadb183a2cfa1d0c2bb057a1dc20c7c07d09810496407881c80b3237402c86210b6a05dc22581250742066c0c78199171220c42098a1b181200bc07e8aa30bae27dc46587b88743237402c86210b6a112c09283a104a2) (ReplayFast.packedGroup 6 0x106c1cc88df12f9035e02c8541009a035c0e98057002a17a412a84f309d6037402a84c081bb13cc57e8261005200b402b80dd001e0334093811d0316197c19d838305aa2b1c260425580b2150402680d703a607dc00a85c309f60954178c68f0d16183c1d685450a8e0bc41838c40875b1ef447d87aa85e315ac3cf4255832e13ec0f2c8e5167d074e016851d10b22bf412a8c21171d035e026854103a6016400a85e9079a2bf41308029005a0bc400784f309e224fc06b8419173e25c42468421185d02e61e68afd002a098401680590bd2065c1d684f309e2035c20c8b9f12e212340f280b9185d0eb600782f183d222e2151c2a311fa0bc400741d383a6013400a83ad0a821be42798c7901ae00fc5cf81e50bf51be62a08afd04c21be4359800f13ea1f2c330864b16ce161a37cc33b001e062e0c581e9043102b60cb802d10821be40568970875b150457e85c30546003c0f483ac8547065c2798055153d074e0fb804d002a17a40dc864f0b8613ec0e982a308f31f7c3f587b10b1a0ea446184a902fa125c24a86c513a625043b186d1096218540348478854713ec15182610af2098427d82a30d661a3c17b89088af3052c2bc8b9f18251d4e16a81530709074e26a85c3002a06e42f4804d03ee156c13d8749032e0984472821903ca1f2c0e947498fbe1fac3e1858d0752230c254868314c205840b18b270d46115432382e3023203b20e9c03f021e074a37cc6b30296216a0e9cb3101da291443c404d8a82016400a85e903a6180c30f804d0df2159c40246f98c061a2c27d8a868acf1f7c2e487ea83a701643f880150bd2074c2b38541009a07ac45c8541009a09840f5802d0116003c06d88eb15f213e418d84190d72123433c86ed86be2e7a2b5c9491881159e2a0851d10b231e406c856a83a7170c00a854103a6159c3768a8685eb0d1417a46ed8a82022c37681f303e21d2437c853e8e93042406984f90832003c4758753007d1bb63a486ed0a7d1d26069810b05e5022e20d87cb14c6022a399c02b17d91be620988a1001d1bb620985fe8ce32ddc0174567879a2bf441a81eb001e0eb64fa8abf0c722daa0e9c0570a8200542f485c303a62d242c682230a8207ac13088250ace0eb441a88b9001d15ae531803e875b07ac41284fb0759159e5d682d6875b0eb40fb81b90fbe1fac3e987b111860ea416b82b102fa12a417b868313a625044f88a750da21b5c23cc01308520fb21d6c8e505af086457c818b001d074e02b81d3044712245af41d38446073c0e98ae083970c8413081ca84472b7c5a481cb83d6065c10c418195be257a0aac22301df0d244de404d97262a1a00acb3b00b217bc00a80ef009a149c430861b163e015c34f80610972130435684c904860b5c56384f314a6002402985570aaa2dcc07cc1b70551013602c85ef002a03bc327804d01f2187c333866912a62e4c0c080590bde072c46b86030b86163423c83ad11d2055223cc79f0bb61e2a1d6c0d3063a2f320e5cb9309ae02146054181898a162c080898a81f3170c02c864f0bde0054077804d00ae03e40aa81810f3a1e5c0e588d70f162eb41a988f083970f844858a7d1662225c2b481f709ae00ba0c0c5c300b2193c2f7801501de013402b80f90302235c32780ef02aa0f84354834503960eb46008c0c875b03bc0df41cb8f7a06fe5d688f08303170c02b815507c221042e18bb1112e1aa41a288dd030220043e18a11058628a438b8671130a05dc099802f1086030c0df41818d52225c53e8a090302282453e8897121615a20c0c34511ba1ef44d880e3058628a4017876b041606445bf415587c206043ce87970f1a05543b881cb131a1a943c486450c8e088c53e834b14ba25244154181893e0f841d688d7131a1a94322864703021f343d087d31292169451b856883031aa41a2858d0696204c37186e90e2e1d3423c88010f861ec437685db140a0604216827311e2185417b8021048e2ac4277c76100dd11e653e8a091052159c18887ab0d1e060c07a828a875b0f840e588970d520d145d78a7114fa28241d687cd15421eca1d6c9cd0f7a1dd40aac8e30d4a145428986450c8e29742b440f980ae016433185ee809b01642f78015009a03be30e8413090e0efc2928444809b00542a0804d0c3e2e4c2598ab90b1a23a4260404d809a1e4a03bca7d14ba2cc45e5404d80ae163402c85ef002a150403b864f0b8613545d8804d06c603e407786a30b761fd45048a7d08a2046c01b873306a22a8407640ef8d4e03bc46b8c0d0f3e1ef450489490a8e203a077c6a70c722ec42a0818f09f62e4c0fb87f510f20f8453e868f0fde151c40986e301de20a207ccbad01f218e423c86a681f32eb42a083ad01f22a1c13181eb13ea309207ccbad01f101362e18bb100b217bc00a854100ee0f84327804d0fa61f345048a7d17a9013602b80590bde00542a080770c9e170c0aa804d0d462572026c2bb0d4e248c31c804d11ae3034111879e809b150424f83e10396063c27d804c831f13cc57e818f09820334607404d85762ec427788010f0e027c02644ef94fa21a45e587bc88f30d1447841558b862ec42c680590bde00542a08077093e0f840aa83450d4623c456f87f5141229f440e8bcb140a060c3d54155802a1504353863902aa2dd45c943ad8a822b7c07c8155906a))) (q (ReplayFast.packedGroup 6 0x36e0a3818701d2013400a85c30b1a23a40e886a50d5218e41a28927001e036c4758a4705de15545c981a3039604b45b8834283a3106c06e80d30a5213da0e5c5e904ca072c25c84d305aa2eb41bd80af0981072e30e8413171611142fe82e90cde219a0c3c0e9002a17a402c80ad1726061c275414781d2013400a81c5028e1fd435286a90c7229f43d38a37068a07142ad849f09aa23c417b868d0d1e180c28d80e316ea00ba0c3c05712aa29244a94147815a051a0c0c04d002a17a43ef8181030e1e8c3da889703a5061e2f487b5146a225c3548345173a061c3ec899b1542144c4dc4181802a17a43ef80e9009a193c0c087a303961f6453e8a3712921f6444b86a50c8e15a20e5c5e90f461f7c2c681c514fa23a451b851d0ab61e8c3ef849f0372193c26a88970d4a1aa431c8647068a12e42638779056e072c3e282650d662eb41c0857d02a208c20e5c30d03c906062f480ad1726051c30e81c500ae13aa0a3cb9314e219c401782eb09ae060402b411d859209942f481c50d660e0c1be81510296054c0178231003a084c24181d5036a00fa074c04d00b200542f481b90c9e170c0a380e90fe216340e587df0fd6159c3e187b11186081408e41cb83a2225c0e587b70f4a074e137830314fa23ec51a86a9142226c437880f501d60a240be891e8397163444b83a9118629f435f86a90c22072c42f879e83a31ed43ea87a314fa28d45518bea82bf0e9c33f8ac281d31fc42f481b90c9e170c2c680e90fbe1fac2b387b10752230c0c2817d08f210bc30a875f0eca274c0e840e98b1a17a432785c302be2cc444b80e90fc21aa444b8a7d0b1a0ea446186bf040a09e40e589fb0f5503a607487d482bf17a42e181c51662225c35286a902be18e40e987e084470c3415881e5918a0d2c28d803701e22f4a0e9c34514fa16341d488c30d7e0814301827903961e841328bad0d66304c1768381090607c45b341cb954605f436b89d30d0a06fe13f84ac82bf1f543d18345146e09e40df87c4828f013402c80150bd2193c0a3815f100a1f7c3f585670f86163444b88c3040a1aa41a28c5b1422061c38b880113a218520afc147009a016400a815f04f617a43ed87e70f7e1aa44e6834518ca061c3fe89d113f5061e0e281ca82bf051c13d804d0b86061c44b815f14fa2cc435481d30fca1edc0f0ca351541074e3548a7d0b1a1afc308827913f626520afc187028e013400a81c502be00bc07188970d4a1aa432383450396074c4f287b683a7163453e86bf0c2226c40e9415f83ee225c35286a90c8e0d140af81d3139a1f1c53e885e83a71edc13c87b282bf09840af41878b1a051c13d804d002a17a42e187b5030e07144e686a90f8a0d140e5c265059e1acc420837c838b122459a41878faa0b9c3ec8869116227ea0afc2cf06561acc1be4147802a02b402686a50d5218e41a2873314e1049e18c8b3c81d30b9c0e287d881a312c4254806b11a902b630f81ca80ef065c59f404d8a8200542f48059015a180c33386690c3e254c02680e9100a1f9c0688b2d0ff90136056861d12a6187c33486670c0601342a08059002a17a40dc85c300ee03a65c984b309e2035e07d8955098101de0718541079e034403b85670d1629a40f7407781d201dc346868b060a0b9c06b85c90fc9035e2a285470a263102068c8f7024d02b659d80ad00ae01342a080150bd206e432785c301ae03443ef87eb0f8616344618567040a03a413d811d84de05f423c868513a610bc3af861481d31fac3ef858d1186159c10283a90f86193c26a811d100215142a380e913320a744e140e98d06125c530816102c62c9c351864705c60b6c36e80e9140504763f587df0b1a230c102864f09aa156c1118749005e10bc07189c281af2e4c25984f108262ae426040d1809a02b40e98541002a17a40dc85c3023a051c0c384fb03de034400780d7021e057c2a2899b0a1e144c3d28b310dc628dc36b415f89aa057c1378a4513f9061e347868b040e0bc20a3c1d300ae150411188f7005e30d42a08187001d0476056804d0a82005408e814703c2034627984f101a21b220f0c5c30bd209ec03b81d30372057c2a2854703c2170c0dc85e903a609ec0af899b0d1e1a2c103860f1881061e5be80d78f96035c01f415f8fb21f94007858d14fa0ea40af86bf108a18440c38a610e22074614e86de80ef1ed43db81ef0b9201dc3474147802a013405681d30a8213ec0a3868f05ee0794209802f0212074411c41e589f201541e541d183a20a4a0e9c00d178d051e02684fb0d1e170c00a85e904f602b408e868b00ee0c1c3078207028e15142a38c40828f1f643f2800f07521b5c0af89d3095101de30787b50f6e1ef41d48077096203cc5cc411d80ae150411188f7005e30d42a088f715fa015c111802f0bd2003c08e865f0cc2049e2c08587029e134208ec7cb031a17a45ff8147154a134403f8b4081af192c5ff40b98d66216a056c057009a150402c80150c9e07dc06b88050f7e02b43fe8545133602e408e87ad11f629a42898750823b1efc01681f7023a13ec289818f1542241208ec19703c902e602c87bf100a2fdc05c88fb0f5902b63df81f70c9e074c3f380ad0f5a23ec5348aa30a2e1d42056c7bf04c2047457e80ad05461f3a08ec4fb11ca314c359857910b5035e06b87f481bb) (q (ReplayFast.packedGroup 6 0xa8c02c80150bda17ac00c82410c0609e2120c2410d3e0792120c2a300b200542f685eb03ca053c12082d50032051c29588310c52097c4428277034e2d6c24881d508ba06942fe42a3802a1fca13fc855134214ac2098057088a093e23e8c3884830b5429086b102a61dbc2a7855117ca00fa0a7c2e3029e180c02c80150bd617b42e1827f0c7600642e18655110a0b34120414f802a053c35d824f0d2e0792108c213042207520a7c2e30546016400a85eb09960b8c159824f0bda00640a381e500ae09545d482e70672053c08382cd017d0b9e1088213110a069c16681d485c70acc127814703ca016400a85eb0b861ebc2c688e905c61aec34b881b105e041c26081ba85c7132c0ef8693103620bc0a787c10b0a150450a41df8fa209545d481df0f810ace12781e5002a0acc16bc6bb0d3506ee3e887af03760be43e042b3849e079400a87f30d3e0a8e3018059002a17ac26585ed003209e631d85c30ca611ac13bc5c30b1a18ec4748880849f051c0f28059002a17ac2f685c30a4e20c4127827705ee0c9c10882cd003207540dd81a7110906ee3e887af0fd21f042c682b1068e09bc026868502fa272c58481ba84ef00540f285210d7614b44a841df868e0be413781de849f00540f285210d7620c4296821312a1051e0f2824f065e016400a85ed059e170c0a3869f0c062c9442141478a56051c418424f83ca005413b86bb049d09de02c85c3002a17b42f581e50a4209dc01580610c0609e413fc177108509e619b8b3e84ef148440d80570d3e14845678a4d0d2609562428af4849f2e14567423983e62fe211ac3e30ffd08c63538685045205ac57842238a261a2a0e9c1d30fe1088608081030525080e3ba877713461e120f2c0590fe200540e941e18fd20f8c3f541d38fe60f8c3fa41d1850a012403741cb892e01b20e2c8c509f612ea0d1c4c915e505ee0178147832e301a08ec9d304ee1af206ec1eb05e5033611a82ee81172eb41aa8380809b276c34240238012022200ac0dd009a005402c8023019a047404587be823b186c02b811d094e00ac0168af50cc22fb208ec83109d2306a066c0cd0c36015c08e869f0d2e1304337865f020e2bd4017820d0bf504762f4817b0b86033430d80570346047430d81470f6e273441c87c6828f186c03086a50c7231bc35286470c72225c354858d0d0e193c0a3848d021e204c374871703a207145ce82651845068e06688d882f7033430d80570d520d140bd811d882611143378696819b20c427486a50c72083a011c0dd009a005402c80230fe1022e4e681ca8047170c2f4811d15fe008c35286390d520d140458afd0c3613cc27884130832018406681a3028f123435483450d4a191c31c88970b1a1a1c32781d3139a2844374871703a207140a387c483a31f643d58161075207420e9c7b5007e1afc461825b040a308c0e940238116148441881f709f61a1c32786a50d52225c32388b7173a074c4e68a110f9a1f1c37487170045074e3de87b70f6627445648aa883a31a1453585a281bb0164026801501ba1fc2060c0c11861072e45b87ce83770be4158836a81bb150406e811d8c36015c29384f309e21a7c57e86970982104c32f8ab9019a0c9c61040dd95fe170c2f480dd023906063dc826f0f4d05863de826f0f5504762c685410c361a1c32784f102c2047420986a70b762c9c03081bb04521e9c3f788c31462061437487170301037657f861b00ae17a42e180dc82c3150427884130832123430d806109e6030457e811d0b1a022c343864f0c721a8c22a8647019a05842a381cb11861afc10286dd0d9e204c4ef86f50ece008a0e5c4f301821edc3d2826f18621a7435787c6838b163446186bf040a06064ef802282c31ef43d5803f1862096c61187cc81bb04742a0858d011613ec295852d01ba060435385bb164e046c114845103760ea446184a902c22a0a0ddc345034706ec0a387c6830320c413084fb0b1a186c26a86390d46115432389f50302151c41881f709f61634343864f09aa1b7436788130dea1d9c01187b7001e01040d187a504de1a1424e839f07a6167c1f384710c29068e41881f70a5613ec0dc864f149a065c45b82910f8e0aac169824f013e1dea011c58d0752230c35f84a90962185424b89cb004611c4594817d07da027403641818f7a1f9407683a91186046425481770d060b7417182f716d904762a0858d0116186c32787d90faa1ed42a28547023a13c420980610f4609bc34281810d460d342dd818f8d9e1d141c8418184de13cc060869d18620aca08ec7b50a5620c408e86a7068a2e740a3c85505921cb208ec1f70a8e15142c686870c9e191c36788130e8a1d9c08e87a304de1a141c889cb110e058459985a3085a185208eca4d00ed022e30d808b161e0c9c130811383d60b5a074c0f10441036e30885a104061a32026c0590fe2036c0c080e9009a00542f4811d0226163447484eb0fea225c3548a7d028e07843dc41138d4a1aa4116889702261fd20a3c7bd03a61eaa089cb9303ee13ec53e81130e721a3a08ec0db009a1aa41a286a50c7203a400a8147023a316a0a3c1c50ab61aa41a286a50c72127c0dc864f09aa16344748147023a29f444b86a50d5208b40c381d3146e088c3d941878f3e27343d041478a3a12e4260808512a600bc0c782611855) (ReplayFast.packedGroup 6 0x3c0cb83d9086200ba0bdc17b0126006416a80bb00ea020c45983fd080219f43af440185aa0064132848103b60bc4201816f07b2003a1fec5e70bd21d7a152c33d0afa1f82053c17b0126006416a80bb0106016c152898708c6116c2f385e9002a029c1fe42a58032024c38b81491166155a0bdc01905aa024c05d807501060784195800f0e2e05240bd83d90543108401f417b80320b5404980bb00ea020c0f0832b001e0cbc459817b076610041fe85e908fa10f421d869e83c30b5403f80a9829a2582053c39b03c22f6c256409385aa0a840498763015201fc0538765065e2ff40e782a506f51d962f485e703a502a63b182a1002a17a42f380a905aa25841d681530ebd1d8e0548083097e063c21f81a28ebf0cf43f887f30fea1814577457d97b61d7c255433d8ffe20043fe87f711f10cae0c6832f17e90a8604a80a905aa0064150833d0afa00fc1ec8093065515f616a80190af90a8605482d5003201d403f80a70ec62d74150840107b200fc2bec2590af91d8e006832a85432d741d98841005e097c150476188fa0ffa054c2d50152079426484cb0ec61d8414c82f7065e078411a8aa70fe91d8e13285e905e21d860cd80a90ec61d840e9476381520eb23b0c5e902b11d7e3fb84fd0ff50a860ed82a106f51d2601e803904b2076c441837a867b0b5400c8961080610040a6843910822f5c017432b801e0a9e0c681b303b1056616a801905260a540c7818d02b2076c12c8377016e025401f8093001e0f64218415985aa00640ac82a7016d056616a8295031a0a4c196832b0632063c2d9801902a605241538159036a05cc01f847d067a0ffc232882c867b0cf42208b8880bb0adc139805c8b13117423385888e7329442da819d032a2e2421a802e8e6b06742d844798f1a0afc3bb43178c160c5a1f5c99307d611e2399c0c705c119be0cd82d305210d061a088030bb21f721a0c5d50cdd085e41f8199005d040e1be8383175a210410b810306811c5e16a8972885706542da4425885610942b14715833a27b237cc5cd0ba21f72130c261032e0772364c5c70ba21f6a34ec827005e1a7c10985b08cfb0b4c2d9467194961a6a337c5dd0fb519a60a489068ccf2eb41764663988a0c8410582f28c0325543004653922e1da230fc1eb0c3e17ea31fc3c11751185611782ec8bef17243c345ed83d629442ff45c98f0a0f8c3c145a9822a0db212dc25b0afb06d40ed40cd819a0bca2bbc69f088a2ea22b5c35305d915a631689288acf00a40ce883e8abb2b7c5708293033a01fc01740578c4223cc2da80570b61145e2e78a968a231aa435283450c72249a274c9531825135e2fb87ce8977179c2d9449196022fc434540e39066038a21ec43d092112ce12f819905e1129e265848b12c91276243888e891b01ac28884aa890b18240c2884288f3264c56c415980320562238c55b009511ae2498bba88ab2f7c45e44498d5a18cc29a8b1681a318240684159899205621fcc57716c90f9e2e38b3082d309ec0b441ad8b2a06b21e7c5cb17610f361378c6687970ad450c43ad858622ba1d3c4b715cd0e7e358873486870e5c55e433b842e2b52180c8290dae204c0d686bc85e30b545ab42eb8c4216c20d6c63f035a16f2173c045123d0b8e31085af04ab09542d842b38cfa259c24642a383362cfa13fc19515b909e60ca883c84ab30ec127c88b02e217fa0adc10d0242056a11ac801046a1ff20f0c1e10fcd022602a80fb011109061968b8084630dfc1c2835904d1087e01d8c18843b05dc469421982de003a101c199043107f6436869e83cb066c54f411186d60db410e8111109d077e2158ba0837706644f641a585f20a120c7c2cf18a1061e15a876c829f05442c340e588360392068c6070dae2adc14389d30b3a12b202cc60701a1005602c80150fe1051e34189f081c716340714113905e1a6a071c8431042167a00ac5c300b200542f685eb07c207940a381130c0606e440d80e3030e0a8c31d814f10862e5432a87f9110a05f40c2821f0dbe1c520a7c63b10862e543298727030a10940a741878b1a170c3d785d7030e1eac2d08655124a22140fe8b3307e9061e1f085c30ab6061c3d284c50cc60fe413c41878b1a16845ca86550ca61c9c1d581fd029f11244da411380ae016400a85eb0226053c209824f15e9053e02c80150bd607940a3814f00ae044c604818704aa2d3a0c3cb4f0cc61a7c17b8ba90406061c31d855d0f7209bc13f418783be1eba089c58d029e051c0f28059002a17ac1f085ed0372170c27d85270a5620c429081f7030e215412f82410c76221439387e102261a94228818f0fde1df43dc854700d20adc43189f313f1044e0f588250225061e2c685210a4e1aec0d281bb040618ec44287270462061a13fca750b51061e0c7818684631fbc3e483010f71063e22887ab0f3e151c431818f0461044e12f811284831ebc3f48833048109de3cf82b70ee909063d787850fd20adc03488c70d06013425881771042086438281eb0f8106962958ba90d31062e0968556829f0a8c02c80150bda17ac0f2814f05aa00640a385c304820fec1fb8885034e0694301818b10aa14ac57a418b910a069c0c5869e834b18ec496884283170b54418862904be062c0ea81a5104a003c60b834501260aa2120c059002a17ac0f2814f04fe))))) (q (q (q (ReplayFast.packedGroup 6 0x59e102870f02cd166e01880c682cf166c0b346b18d6226a2045c08b007d20361978c048b23164456947fb8c421d0c21e88cd0d2e09f42f388ba80b301644a0411382261a5a3fbc6cd0db61c043628389131d1f6e1098a3886870f04202417185d6188412785af06860f041db803d02e21f6a3efc4bd0972020440d894e896f020c25b47dd829619c23edc5fb0bfe118420e45bf92ee0bb22d6c34b026a2f3a057c0af0b4504a62d680cd025116b606c8836896f0a540ce8a2b05250b9e037800105cd07f60fe8335923a0cd425b41fd83fa209c04283370b5907f63ed85bf03f91f6e26085bf878a018225bc91d033a12dc14b44cb877a16d225bc91d033a14ec41384b70b69129e28586da808f141c023412185a60482153c34b128902ee00c82a70916132c2538405072a01d421380ba845716fc11585ba8b530d2c2d447d9858e293a3e9c6b304ca122c5b747cb8a16251a332c14b0d66199424486708f870d6462746bf8d6621041bf837d02a2098c017467f8ac6159421488ce8bb3225c3228a8a87671ab41d940138752176433f85a30d7e060c0c2817d13a61b4436b842f085212c41f6806900251e8e322884a8f1b152c1a586a88f13054c35984628aeb0c3454d4133938e04cc567445b891e00ec22d85748ef305f40268a328597054c165838283bf077c4cb47778a4e30b2019c49309c2137c19580c50066101a3b8c1990a69190e53e83e7105518263048309030a28fc40f45c58c860d243534491827e21fa242c547022a1592023c0471531013633f86830099032604b80c918b1038626284b881ab1a1c248407d8b8a1212007c07d001d033e067800e81930324007409981aa003a039c073001d01d603a800e80830104007400b80160382004c00901311dbe3bd877f15361e1a3b6c78b0f6626dc3e0450589261412299c0810a6622aa3b5c05b153112460f78b0109221f1a3b4c54111dd1d9e13f820b80f20a4a06fc109123a149c03e820b01bd128633f868b0942167a1f8c08307e10e164e38327105e2672090c08314b104161c2837d0242041239cc10704260a3c19c44d789ae1f4a07dc60d14b502ae05582a8812f025c0074055864a2a74179805501f6037a330c1530d660e1230ac5e30ad108261bd861504120bb230ac61504d118de12e8be282d71654342816b0b7d100603f8a0e84f3003413c42cd80fe0b1c14942ad880218845678743108e042c39c407980f2003a0bdc6370e6902960448292814707841484071859a2f42021c0a3014a010c03841238cc2197c2c581230b01034615681830b96163447685a315620a1c21683a30d0605ea02ec069056e182402e84ad113e1a0c068405d80d20adc55b859d00ba0a2c07b8a548ecb17ec23085fe8ec710fc25f476186ba2a3a0abc22102ad1d7e0f982f28e93191c1a686a6829f1acc0a7473d8b26270238bcb8d17851b962d885af033a21aa10ac21503411a6e1ab803e8cfb0b3c4c28841043919c65d683570701034607b80d08b0b161c2c2848b09a119a610482688ca7131450343d1899600641e844a5894a28f2309c0830afb131c1d7447d82fa000455b828301e626aa235c6a5045a1aa2231c2d510e1113e2f38890887b188434b85af087e22a2218ca230d35109622084b8884712e425e84411571037e19280df15d11006192874287fb150c4e643f7884a12a21f4c01107d10fbe44b864508a217021eac6210dc90f4e27284230d150f4624585e908050ece2988b1e875f14c425e4397805207ac32e433d8d5e25aa13ec33b021616d421f839718be00ba0acc33b0b69011e2498a9b0d1612a410380f3085a1b5c36680270dea1cf43b3833d008e01b413e81590d09011e0018047075d0cf624984a9085a0ea4309432b800601142358a01089e101a029c76900a6194a152c77d0fde238c3e442a18a6219c212ccba905dd0876565802e8433181c59141e1833a00ba0e7c3d307aa20520d3c7f70ff6200427e87ea82f71a14519828b04e61af418586d682b3297c309413386760b7a057c21d0959029e01788271251024e1fe80a70992024c099832f02b20fdc1f980af00ee00ba057c2d5115e108403a832b001e02bc19782d517fa073c1bd835b10ea00fa0acc133065e0ff405384c901260b5400c815904be0964017817b00ea0cac00781a7188e071c0edc35b055105ee16a88ae82b304cc1d683fd05e2065c01782d50032076c099832f014e01d405782190e920a940d3413381260b540bd805b127604cc0f280a70992132c0ac85e9002a0cf43fa87f7131215920d3c3b3007e0f643b0415982f6016c0ac417b85aa05ec1e881e103ca074c1328b55034e24643f841e1814e05ec1f783f309960b5400c8075015e078440682a1031a0a3c00783d9007e0a940ed82650d6a0d6c1bf42a5838e0a92150c2a105e105ee0bd82618bce19f20bdc0a7080202bc03a83fd0992132c16a801904c20a840ed82f102de0a3c0bd86b511b5100605384c909960794130815887fb024c16a807f029a24ea152c35b0cd10a8613281d284c317a400a82a483c3024c00c82d5016e09643a4828f05e105ee16a801904c200bc00c848707fe0ecc00740a781261c5c05381490541029e053801903c205ec00a83fd04be00bc23e840b18c210121fec09300320b5405d801500ea07840ed82f102de) (q (ReplayFast.packedGroup 6 0xbc20684688edf0c445624763857e27ba104c153058e0c641a9837f0d6608223a9c0370e491cce2f183c3098a122c38f84050332006a38fc4c5171a281a38dcba914361dc4175470f8586122424187c30d7d1ac613287528cd70dec335837e8bfb171c57d8a951085158609e8564894b09cc06242498f1a277437140fb849203ea17ac1f105e90426084858a88b7150c354846b168a138408b87308803011407380c4820304040ae4373894a10e422d409981320bba0dbc78d08d6204a0b7c16f036d04a62b0837080c7018c035882281bf115c2fe4055865e1ac44d48861025210045fd891d03d62ee402a837301be22ba200c9a90c42206c3138985010a19f41b98a9d14762ba2094c52702fe034c094436190c21fcc3eb86b10fde18ec358886111fe1fb42938af70c061ddc20983608153020405442b5856a1c3a054c2d50151048600c82d308020482387c183050d0716186828b147e016c2d1839b038902ee2f480ba8e1b304c24184890fba00fa19bc109066e0a4a365c85514351b1e2a084f5131104be0978b628cd319a420346a1831a2a7a348c00f0979051634881451035041643e86a1123a098c08246698e1a204a330c08305a6066c14a45b3858a16ca0f0c1e1180d08460d982108cb7122422245b78e7216d22cfc5e31415167626484c28b3718ec4ec86548977063409340cd95be0332253c0f70a350cd61098191058e0cd2251c4e709c6273c28186da88c70654452445395e6073404187631485056621f8158879b0ea4422859f040a0fd21a6c79907c61e6a06ac0d50d150cd603a8292845f08bc33443038f26177c3f942e785da08bc1bd42e183362cfc2f2819b065a20fa165c7e109fa1fba144c1f303d602640658411005d096e2f48aea844b18143fe41f9863e0cf20dec52f144106a619a84c1078a293414b41a784ca0b545aa4187819e00ba0bdc4c71782020438b4171858a12ea0b6c19b101904960418b43032e2f02081c069116903ae1da84b880af0bac02b817b0c4216bc1278171086630ec48e806080af015c09240e5841a14d2063c9d9049901be4ba81a9110e114c1eb406585a21982018c02f171a21ea00ac03106060054347827b131a012c0c382e680630c0c00a868f037200c40de805185621f22018ca6906061a3c217806f040a09bc36681670e0200c200ac015060609bc347834d00a21454075818705ba1e4c1a2826502da1fba028ca6906061a3c217806f040a09bc366870100ca012c0dc816700631a1416580310002058c16d82e1069e031a018c06f14d20814181868f085e1b7c38f86cd0e0209bc48f8051018e00c408b81f880cb01bc53483030d1e10bc10286d7069a0054137855b0d66054c0c381670d0a1e4c23183450f76228c0b184db13a6146a00ac225060609bc00a878502d20b2c15b8a7500c90056081804b0372005416583030d0e1a3c0d3849f04b61dfa00ac10300960c0c3478a690c0601bc0bb84d5002a03942db839b079a0a24505801d101d039626a830302061a3c534806f01ca2fdc2ce8289079b143c44f878085130c0c3bd825b856e0196516806481cb127c0818a690c060c0c34784fb01ca012c00a84d504ca01bc0bb82c903ae06cc020877d00cb29a4181868f085e01bc102822504de0adc03286cd0dbe146c3a887010e3e05f448f8a77018d040e144825b06061a1c16c868f030e040c173c1bd05cd040e359827b0556040c3c942e784de01bc181868f14d210bc0b38685040a156c14284a30596146a0c3c06f14d20814181868f085e08940c342898ab601bc112830314d21a3c21782050512061e0c382b5037a1d42144c289059600543bf42cb80de29a410283030d1e10bc38784a6851301bc534820506061a3c217826f056e29d4032851b0e1e1b6a12dc25b0ab6111c0378225060629a4347842f040a0054165849f05121dfc28587510db6060c387428980de29a410283030d1e10bc13782b700ca0a2428d42cb80de29a410283030d1e10bc343826f0ede0adc53a80650fc60a264d8887284b7120c3598a690c061924339410384ca1f0c1c1810302961f4c01f801d04b507ee24189670cf625a419d865a82db1acc165406f84de0c0c144868f01ea24440b684a3009207ec15b806e83f70c0c3478a69085e09bc37786f50df61b340fd8a1305c20d3c26d80c682db0c0c48882b704de1a14534830305121a3c07a842f044a0b9c3a881fb14260b8402285950b261b1c36587010dea1c7c0b68a9b00dd0b9e181868f01ea29a4217826f146e28cc36686df0e021bd438f82e7123e141c2cd434d8fe6089640e864f14d2181418983030d1e0d340b4873301d60f341128163151a1c6a399ca690c0a0c0c347842f062609bc36686df02ce1c04388871f0d0a0624112805102c6312a2cdcaa306061a3c534826f0946018c34280c7022e166a1a6c3030d1e29a4217831304de244414482b701ea1b3436f87010dea1c7c17384a300c61a142cd816d869a0d3c0b687328b371eec451859b02d92076181864f0d1e29a4217831304de2a6c28586cd0dbe1b6c37a871f02d21c3c4888289056e0b9a387c3030d1e142c534842f04de1c3c40e41f983f21eea112c30304de0b741e6822503f120760b3868482070df45f48102902b16343f8480f8bca099416481dc8e1f136c4e781630799) (ReplayFast.packedGroup 6 0x14c429384fb05490b5e35285430fdd0a963f7854305490a5e16b887d0d3d04ce50d869f0c3605fc042802b02661aec14b8293058a17ac10a4415882a1d4a318c85d0fdd06d604181b48c2713044aa824e8bd700345c745b7949a0c9431a83c50b6e13022e5c80f005d16761d3860888670e9c27b41a9835209ae3e481d9857a1df20d4c86f0a72020c1f885cb035218c42608433049d06d61df859c835306a435d81328353184c43883250a6221bc0d48739098210cc220824e835321bc015802d05560e840188871089206d431a81a90e2d06d600e85eb10da07640da826a90e314c4437802b02fd21be1558a4d0fb20a4c1488085005e065c1d0486d803a17ac0ee484b881e003a31ec58d0c7a212a09cc139048921ae433824309ee13cc219856c90cf12f42608571086613c2432c5b502ee0a2a06bc52702fe286c06b45e9883213c2274c9b3100104260178b5905261344084437582a20dd427441d783aa075c2f4801c90bf2ed40074299849e182414c485b874e17fa42cc0d310ae25fc2d64857882617e2427c3a71871211e3b2846d83d6306c34d84ed08d91fe620c869a84bf14343fc84b08407097c18d81eb040520fe445803f0a9e13c241ac4190ab220d241ec0350a9920de41b85f8907317e430f8837874e00ba126c475049a145a335c89b029a0c743354835880620c620c87538a4613c2063c5470a8a1a8c32c8c4313b21d4c0634825874e13c2411c6390bf116ee19980a687af18ec2e685bb0d0a23bc24a849708a2151c1eb47ed81a613da329c41b0ca51d8e15b877c8b0313ec539851e816b16b427940ab8b0e16045e280b501551196163855c823b2b4c08e44038a3a148401743df880611941ef423b84ba08ec33c423784ba08dc33c474581b2153c27946718906148c2c344af8bca1acc132814b111a19c2022c045095d159e30a8567177901ce0a680728d332e9434c852b17511cd61de85ae8d9f14b436747338b5a13da38fc5430ac50d0e24383428d9f14ac01746c1854e21e44094657864a2ba4437808905260a5c1628a3a8c5f1a6434b852b10a918262788c6b09ed173e264887a8b970c943ec459f80461a821ebc3d70e821d1436081ad0d9d14ce2cf8533113624022cfc7330e3e18bc2cf45bf8b5e16d42f3875c8123024401f427784f60adc13b80150f0d158632a84290cb1094e0f885be839f173c0e740c7818e094a037c5cb00dd11f6138847c809f1a0c02745158a2a1582144cb39051117b609282d48ab300a42f644d589aa156229ec4d50a79002e26a800a883b135420e455389aa154a27bc4f70fd913ce27987ec8b5b25ec3f645518cae1fb220ac4150fd9149629287ec8a5314a43f6452d8a5a1fb2276c4ed0fd9034e06987ec81b303643f645278a4e1fb2207c40f0fd914ae29587ec8a9f15443f645238a9e1fb2290c5230fd9147e29087ec8a3b147c3f6441b8a3a1fb220cc4190fd9102e20587ec8827106c3f643a788261fb2019c507006501be002806e86e70e9c1b9432b8a0e0caa157c2af0b590ac615886088063131401842178bca085a2f0c5e10ec5198e2e3884288a70b4422940bb858e02ea312c02d0cc50876163821c815313240544533899214ca259c5e70965061e0f981868b7b189439a44f980a21e9a278c4f10fd913d627a87ec89cb13e43f643f392020f0c26488bf11350d762e685bc831f00bc03c8c37031e0682027c4df09ca0464027414f890616040a783f285130a242fd426d83e20d7413644e380fa11ba251c4a309fe138a2c1c7c709fa1f3222ec46708ba160a212c4430849126e4ee81b6826f04dc1a5836c893305f450f849909361b042a1885d0d4a19140db8a110f6503ae48e80ea88c317fc2fd84610b7d16461588a64870f18642fd89010bf2115c5ee41858b8e16341588b970bfa061413986a30b461b041c3888884472c3437182230187242c06186d684472f2c5948222843b2934166821c81470b1c52682cd014502be057859107460472410c08318511c2e34f86d385da07ac48e46c584e61b121f6c5bd0b82164c1eb4059875216342e3847511862e540c1818502fa01641f6805d13be1b4a126cc4304991b0e2fc84570ced1af62358770873b11cc361433d86320a5c14982cf03410c2e197833c81e328d432140218562008418589f100d60a2c341827104e612b425583a9073a03c435e83710e16092c0c441cf8c761a0413882730b8a073c2dd477783d614d21d8cadf078a16d414784c0813b02742e883b0896f131c16384b681d703ac3bb46918786019a20bc0eb0d210a262fc818783e207ac144803f081a105c0c3469b86aa1a6a40fc265059e0df240ec70d02a2254a0abc0891799047e16187c306f6055c08f803902de0aa2407c8650d2106f60a984c7037a210460143eb90c61b8c1f547e3925e26023eec99b146a1f4e53b85a18b1a176432142d581260486264812103450a062d082810d19028607980a0816f196432a8205085220a2039c2d500e602da3ddc7eb118a1f1a3bfc5ff0bf6087c2308b528eef12e425e83bf18f51dc624288770e6106a60d484b50b6908ae2c6888704562bc21e9c50907a51b861d583a301a201f4031469d897a12e404083c50d39158e48585630d161a3c4dc8429173111e637e840087430e8423c43f392a62e7c33986e107e6))) (q (ReplayFast.packedGroup 6 0x28cc060806280071b9c4098a330b8e16440c2822b000604c2024c0810892002c3e387a500a21f9c49e85370f6e0d1c13782f9119626944e68c31152a0122040c61b0d5a0202024c2db050a05f402484dd01ce044205bc5c70fe1018e27d85350b0212a40fb83a300c5029e207844481031a5c28f84490c361ab429b87430d2e029c48d80810a69029e3568b1f01ca10c2040c2130eca17fc13e841c80971ab428f8b1e804331d4099862100420f842ad8081016e064c31c87f30d4e1f241a2804b1772179c053802b0e35012e18187930d4a1904125804a832718841cb85fb0a6a16fc31f8a1a82eb1e344ee85c515e1050e0a18b2a82bb0dbc0ff836c826704cc63a41458a8217a207ec56101f904d640986e3105208641d5890e82671f243f8813301d62edc3f987a700a2175435385c50ef20d2c40a8be70bb22bc40c186e1140904ce5db800b0d4e0d145dc8535026902de192889d0eee1182010c7c90266305c3f980210c76095a010c00b0c420d241a583450ab6020431d86a50fae1f842a485dd0a0a2ee436e88130a6a1c1c50d889d05ee1e9c0288021048a02dc36a83708267305c3f9834106920d2c31d80eb02661f5a09ac3250cae0b340bf41338fe2156c1d481330d4a18f4076413389260304352829d0a921b8c12282190ca904062a7803e81fb26d432c40eb80161f82065c55b1509030624989e28163206c41b4091833617c2040c621106a147c040883f074e2ea2040c51f0d3d012e2a585611482171423b400d872e247431080fc80171f2404080eb01960244099800b001a012c1fe87b8809713e40b087bd05f2012c2f2828302ee0baa048c1330102149c04880c0810302c406581330016003408085430c561aa416b80810a220d1431c832717520ca44c189590bca064a098c2710d89040600587ee81fb1a7c17b8ba9078a130402d886481d704cc3d340cb8016003435d8454801b002c00682df0266003429380910f9203064e687b8812315043d387c90f7213cc1a380c081031aa41a2870a801b02c4099800b001a154c1c280910d760204075861b0d3e2ea419483bf090e057417684c08007000c1c78990810313242e784bd1752020414b40b18016149c1c286bb0c361a7c0438ba8811b2554304400d801a186c058808d001604cc27c87a705ae18c45ce8c65045a1a8c05989bb03021264141828705ee03cc34f84fb123a21dc24281f7105502ce0d487cc8163149c046800d001604cc58f861b0d3e0bdc06b83391226083410985a7098212e402d84d3016202cc416865f03ba235c5b0879f09f20a2a046c08d0123149c48e8327001618c41a286d2811b003400581330c361a7c5d48329010e154c043863105ae0d1431c89270156023425e84c109a6255421c860103e20ba41ed8c5908d20242046c927004a0232055c4110bf10236269810104862cbc4d384b90262255421c860103e20f6c4b74087874e13dc020c85901b22e7a006c00b0d760034293891d0a76271c10682d70c721972006c00d00161aec4e386971036041c07e84c112aa1b1c2b9400d80161aec1c2400b876604cc005800d0a62131425c83b5075e01040408025006205fc40d81e90e721dfc0ba4041875e016c0d2400d8a6213141d785b7010d002e63a800b0a6200342638538801b002c29881330c42286c1938ba906520f1438b808d0981002e00584c70a6204cc2be84b90102003440d817f067208342d3400d8a62002c26384b912aa15f415081450fbe1672005c041026614c4065800b123604d42608b8f176600344aa86011022083c0b98b8703ea1a4c01e8039091e1354055413582660104005891b020e2cbc1e48134801701040658531138e05fc0158029039e016c26084bd171e15fc006810d001600e40fa8bb30c01073e02081a5826606043d387630f9206943dc4135826614c402081810f4e1d8c3e487b905f22f82065c5310266032c06b83391036083434b85a7098215b409a40d7820e03f4260895509ed032e29889c70196255406b83f4819718242788571097901060998531019601041218761011a12e44aa81cf16f600fc22e85f8839f00ec61c408d870a14c42bf857b0ae20bb2020c13306d614c4065869f1752107c19484c1129e2554571804106821e9c1ca876118b2023404b803f0fae1f243f987f10efa2054223878d056223440e7873d06010e564aa893685db1a7c1948ba9048612d44d387610aee103401f835f0261032e09983850a6218a440d882f0c4e10dc12180cb09822e3c4aa839505da108c2f981f10af615c44b742ed8c022c2c176443785de0d1460b436b870a14c41b5843702fd16de1c285cf028a2eaa2d3c9550bfd167657180248a7312e434e83c50b4e2eaa075c4bd010f090c29c8107064e021c075453982fe1d7c01480ea886f1fb4069895507eb15b4279436b8a622ea443584371496252c27b4135848613ca099c133149a14e409a81b5010616dc19283f10c4e184a0d4c3470f7905960b283f4826b1f241b5813502660c940d4436b826629341b583bf0a720c942ce84c086d704d40998a4d064a134c09c82df8f9206a66388630827314e42ce84bc826b1124099832518e604cc526841f05ee06a416f87f30efa19043e4836b06da04d409c42df949a14e419283a70c1214e4260886708820b7a099c7d90266) (q (ReplayFast.packedGroup 6 0x15406040018fe2008400180170002013446b81b906c6017440a87a704de01641eb405d8f4a29b44318a770dce1c7437187210baa283449e86a50e4e09341c889a4809b000400b804d00060d8c3cf87b700b21634442863b00d61a92000c0210002005c026800300ba235c1b084c90152240c293813910aa05fa02ec0170f720136481808c802f00843f74001804201f402687fd0f061eb43f380691366000404687be80030adc034816910c629dc382826f14da204c37186e714ea239c37586d10dee0bfc0c4882b13be0004258808f074a005a026c02100fa000c06388d7009a017418f83530e322ee453d81f1030e018c075813280c70364069803f103600bc2fc846700c501760258b6112c61e2c3ba879f11ce01a4072404d8baa012c3c087ab0fca1e5c0348183056a0134340805d118d031e010807d018e044c06388ef0a8e1ee43d387e10efa060443182b70251044e001831f011a03ac3f040c7837217543c087ab0fca0adc3bc89e10b1a214c5f388ef0bb208a408d8af080fb1fc403e87630f4d01f603e81130042000c1b18c1714da031c46b878b079e04d447740c780fa305c00181b906c604dc3be886314ee175431d86a50f4e031c38284e2827b149c1da84130c12130209bca6d06c622144778229026b151c398407d822600843c087bd0f560adc0b4870510c6175403e858d10a622142ec89b1069e2bc43038b328227000c38c824300061c641a9831f12662ee448e817f09820d841da80ce822311d406340eb892613f445640e5921a1a0402ec05d0bb5030600188191772022419e40b38a4e018204fc5e909e6036401f408d80c2000c296852b103600bc0f5884680c3000c18f869f02fe1fb420c85f50d3629ea02bc08d0979012e3b9879280430944001400b89261f82001c00b00c2008402b804b0c36000c0be854310ba1a941a28639013e02cc088808189fa0202059c28904b1027e30a89590bca039a001c4f90fde000c04f87c68007150c42e878d07fa03943d287e7000621dc4718565036e04f41b286fd0dd21634059868303a102ce27084a50d09000e1fe80e50fce1e942a1850309fe000c34184db09b21644251882908fa12440db400389fe140c1fe80e50fce1e943c6854308d6217449e89dd09361a14374882904e62ac41848003048e13ba030c0570042002c03087c70f9a027e2c180818a86124c24281130952137c23589dd071219a2030c05700161f84030800b00ae00843f08081016618c2040c05709260084025861b064a227427d84ab00b60a4c16382a480c30ff4072405780960084005808102ea015c04f88d700c1027e0ba861b0bca245417182eb0b5e18541278199076e085c20c852d0aa21a7c0a387db0192155a030c09f0095015e30d82ad00ae178c3d483a71876018438a813681031f240258081068e027e0ba87b88103012c0ba864f004203ac0be808109f205e446b89cd14ee1d2409a887903721b0437186f10e4203040ae87ad0abe17f404f41798f7e1e7c2fe8a930b8e1de443c82a71606279a040c0eb02fa012c0c982bb057a061415580810096186c354854111fa18e442b81790a5a14ac34a802f0522065c19a83a0830b05d430d878b0eea08741d381850a82208c355419384f605d430d87b9139a29dc09a874910f215040bc84fb0a5a14ac01781f70fe2027e37186ef0b8e16344fc86d703be027c0e541858a56186c0bc417d80421fba0bcc06300c105d630d804102ea14ac04341758ec22ea417782f306be07ac01f802f083214b43f6414780c613cc09bc52d005d04d609e82fb06d904a62c685c7168a1de45418684822714341fb41118fca1f1c1fe87b681cb13f42a1849b0f1a1bf424980e482171b3c34f40ed892e125436b8abb0e7e274c422806e81cb12ac2008a0081a32c5c31986ce80c714ac412404b80421aec00580630c420ab43a186970216034431c80e50f9a1e8447f804b0f660ce423882130ff5039601086bb00c6034431c843d0b86002c15684f90c421a5c27d874302160bdc3f7813711fe23f402588070f821e7c19c811303ee083410987650ff619343b6821b08de29ba068c6210d2e1d0c08585fb0bf20834490406380421aec00580630f8e1f343e887cf13ee24d404087a10d4a0164442858d00d7151c2a286a707ae08a4137873080c72024010800b01ca13e403580d10fe61f8403187ad0d4a151c2a281130d4e2c0c08880ec8227051c24641118a1a11cc53740ed9056091462183090251018e005802101ca13e403580d10fe6018c3f040d18c76039401085d70016283427c806b10121aec401893501a228543e081130a5a14ac5d4895081a3191c32285470d461de454985fd13cd01ae40487e50ffe27843fe87ab0b8a1de42c68be710a61764352807d069603b409a817500d60342072c0210d76002c040811101ca04ce50688fe81cb2b3c27d887701c9044601086bb0102278416b40e78c4217ec2fc875d18762332031c0210d7623fc04084f900c61e9a072cacf010213ec15383fd0a8626cc5008479036d0206567852d0a562e0a031c5d5056217141538a6d0ef2204c4f389cb0919012e5d286990a5a209a024c5c70f0500863e480210a6e0124040844900961e3458189dd10261bc403183470f4e030613782f902f2232a031c49308921ab43df879f163e) (ReplayFast.packedGroup 6 0x22c3dc40d180aa2f32063c54109c902ce20c84e4811701541b1877109f610cc560404180d2014c02080130116193c0dc80b3083600dc3d080150f6603063a2805509e6150429186a905ea00fa01bc5c7166229f42c680db006e04541a58b1b0db2057201bc5c70b1a176459885a1006e0c4439280e90d1d02ce2e3858d166229f406d80b10f91022e02082650d66014c00980b308361e9c00a808b0f7102ce2e3858d01b6176404687a70f96190c087854b173e1aa41a280b2817f304c3868489016b07c433340b384ca1acc3dc82c904da20741c1408d811a0c1c556408d946a171c2c685d914fa190c4d88aaa81171d1402a8b9f09e613dc1fc8523074e022a020c00100a61e9c0e98b9b0026010451b879303060234263894d0b421f24157877c811b060c0e287c880df1acc5cf86730cea120c4d640418f262e6c53e858d0bb21acc1b1864f002a127c0c188ed0c061ee403785ef0fae163c046841b008102360c18a370f961b5c41487470e46101c04681c080df060c502839b14fa28dc24f83e101661f2c2d086d70db6152c39f873b0d5201bc1198117139e139a020c74500822e7c27986750a4626b2059c41b01c102c61248aaf0dad02a630585090d15028e144840d1581026633984570bf1023e04c803e811b169451b87cb0d9a1c0436d80150306163c008813108fa0ad414189cf00ff1a244c7407d81ea03dc145400382a2000a035c51707d901a600081d280c703bc41485d9089a0fbc3898595148206ba01ac6a7023600d44ec82290cb20d742e083930a0e1532030c03513b203f2009c00103a61f843f8805300261e9c3f7850f0b8e2a8c24280e30c222d14321401380261f8202ec31512861a3a02ac0d312a60102009c7f10f4e0174029858d0d922a8c02a8a3300261f5a02ec7a700c2018c02985c700b9018e028838d10920f440d3812f0f1101863d380530b8e1d8c02ec7790b1a015651b8aa311621b5c4e9868504e629540df85a280a700043fa404b8b462e541028164801b13c420980b480070c7400640018006094400040218af20e02000c0010042000c161804b00061abc068889914fe0cdc221853c8097000c19786af180626140824021800600040fc8c5d000600841cf80030002008431585e5159a1abc1328053093a267a010c00100aa000c357861b004218e4025862e8043008430d800304ca1abc33c825b08ae295a02ac00305920c7c1a9872c8097000401080030616015447f804b0fc9015600188610001014e00186af0c560acc21d8a24809723fc3fe81610b1a2b4200bc14b06b60e0a006c69b07010026168814d00fe02fa003c3bd0aa1000601080030002001c004832f075a20340518195033a01d431a8a1b015601343674009801a0004010800900aa31740108001001a0024003800309661b3c029400980120034000804b0012008400680010c42005c04780538006188450d885506620ccc1d380b11872087c11e85e88097005c2f882e2802f188400180610d9e14ac02c40098002003429380030012286c42a83c5074e0f52006c021002e1ffc00680810fd1005e4818016801b000400680210c42018c3ae804d0bf500360048000800f0004001800d065e20340ce80070d9e286a003c0070002000c00683ad00b600843ff89b303fa1fa2006c0070002008402e800d0ade0154025400d801a0174029800080bb008400387ff0f0a1ebc15b800113ae01743f4400780020084001800d000e05b41d6880d058602240ca819d00d21b3c27b84f308be062c2aa87c301f101a6001800d000e0eb40448719000220340ce819505860084001832f0c42286c5c48337086a14f202ac0030e32015406980d9104e2fec36784ed03c6079c01f85ad07b2256a025c0030e320154069875d104e27fa003c021001a00042cb862100d60234029804b11ae258c3cf87bd0eea1e2c03485df079601f41f0863b04be02a450d84fb096220cc463838b000d02a600182f710aa0f04432407d8f16177c3cf80690b2e1a1c07387b50c72040c23a8af704be04ec621861680a7023400182c900fa179c17581990d9e014a03ec621000618bc00e807d1436023e367852d0a5606ec61d83c70bf230e410f8467168e139203ec00310aa0cc41bc885b074e05cc12781d480d7008400682cb12061e043d589d50fc9003600080030c4200240fe80630eba003442d85270d9500360008621001207f4031875d0bf618e447f800c80c7000c46683c306c1003600081fd0012012c01087ab044e0b5c3de86390019017600481fd0f5e15bc059800d0c7223fa02cc46d08321562029c5bb143500263108003089e0d82000c7f30002014c00487f080a7000c40683ad065e008416687d9103605fc0298a3b00b206442ff843516b1016651d8075034200b42ff853d0825014e001832f059a05fc40d880d075a008410e818d0a5601d4055804d8c720b5a004c00300020b0c40683ad009a005c60b8345120601640448053166e008c154852d001204b4279405394760854029877f05510166001832f010a149c0bf404d809a0b640018001075a0b0c1978077002e240c02c80890ed2051a02cc003065e0d8409e885e809b000c000880d0042013451d87b900ab000c1a98a7a809b000c4068177065e01dc0c6804d0f7a18ec47f86630c06042a026c00306a6)))) (q (q (ReplayFast.packedGroup 6 0x1a94030830d118a205c581842f00ba2c440388155145e01ba001c003002a202c3d087af0bae1e9407d885306920c5c588806280df17645208167147d014602987a7093e00d42ad801500a201840128313118a205c217805d861a16a42e2863b0b9a02c402e851b04961dba02ec0b10a360174340827106ba17645784061802a1f2201ac0530f4e009400a83130fde1f244a485c5054e00d2020c51d0c460e9c41a883e806b29b440989bf1051006632080a91055005602987a7008204ec03782b7071a009400a80190efa1f2c18983e30c760b642e6855b06c61a9435389dd0a961cc44ec859b0ac2180c36b82030eae00d40bd87e080831e9c0ae8025002a01bc1b1855b0082165c16c87cb0b9a02a4189863b10a61904352811b10521b5c36f86db0e5e204c37d87470e22166c0d6822900c2273c1ae81890d02164c1418287080e01fa037c015004a0574429863b0d4a0b642ad836300e61f84038806e80e718ec3528541068a02d2038c313062e2a8c414406f82361cbc3ac883d06a101862e6863b10a61a942a58351163a06ac030875b07ca1702035c745106200fa00ac0530f4e005446b80250fde0d8c2e6863b10a61a942a38545062625241ce806b0e6100560dc80250fde000c60b831306c600544a48a6d0b9a18ec477839d0a8e044441487310e8208a41f6402580061fca00cc00300d1004e60b86a50fe61f5c08887ee80071e9c00c8003071a0144155806f00060adc1c6805100261e0c2c685c7056e03d415586b3071a099400b813305020d4c3018b9f0115004e35982650f121ac40a987c303f6120c2f28013098e16242c5833b182500663d38003056e1df400182ab09f20e3404c8019004a133403986190bca09941a986c3173e02540a48071017a07242d840738132006400184f9071a00940a64019800613e404c8619071a179413282f10032069c2598025011e03ac077807305b201f427e813480e703bc0d98173010201ca047c38d004a0e342f2864f02761f84098807d811e019a039c85b049e00bc209842700e500961f981370bca099430c80670e6a16c409e83c5084e00940cc8217084207d40648b9f01be01f204cc00309f2004c029801506c61ee407081390fdd01f630c8b9f0ced01ee4cd87d280b314043f2400380b201ec2ad80410b2e193c001809900a61e9c051807d118a141c04e40a38f92127c2ad85970c9e027618688c50d1a028c284850b13ba2c0c12487370e9a1b5c23d820516561f5c04e828a81471f2c46288170f1a2c0c12485090e06050c36b40998006016403d80410f4e014c327853300fa15d4069407d82621f1a010c3e9002206ac0e185c080071e9c04c805900f6193c029800302c201041ab84af02961acc30c807d0042028c4644003813201ec00180408147122433282891581000e5cf80030c32028c2fc4003973e1acc01f869b04ba000c44d808a82c304c43f040d38a661f8204fc68b0d1e0c141838750811f0f041db8bad158215ac06981ed0b5901663d3807b0082026402c80530c32298c41a803f0a9e1f2446284fb013d016604c807b0082186441a869b011e2e7c3a2851d00b2100a037c6b30bca099400b806e82bb04ec3d3414d8bca186412a8066828f174c2e8878e827b179448a413b802a1ee2037c61900dd04d61b181350926116a098c5070926231c023407b8fde193c020807b0276165c09880530082165c327850f165a12143478877040e04f43d08b1116061b8c3a886ef085a2ca425484b1027e072a09eca910f9104c63d280ef0f8e04c45f98949168a0c3458182a70a261b8c3a886ef161a081409f8b4a827704ec3f741358c320d4c09a413b80f602643f0804106a618640408135811e015431c8ac10d4a0e9c063408f80aa06c42fd85f91072215c0f88419063a023a04cc7b90f4e0054029407d8c321a9404c86a880f701ec07b804100fa1fbc07b83870c72192c35286a70a82150c1a2809f01b2015456b407d8276010203dc07b11ae1fbc02087b90c3204d403e80d900b214a401741398a86140435e885c826b150c30c885d0d4a026628883450c72187c144819f13060c74177407b827204d402080f70bca186403385b10132245439a83c503322e7c017807b019104ee4ae8639070d04e602085e50d2104d609a8040826f0d4c16485e50cd6245439a8427004a31642d780cf078a085a09ac2650bca186403389150e6a0f14448821700f603245cf86c280431acc5c6826306360082000c00109d104ce0008276826300043dd412f8002114a096c001172104a600089e8822f00042fb41158002135a089c0010469043e000844a821700040f7410580023072081c0010d6d03f600086b481ef000435c40f580021e1a077c0010fd503ae000880081d3000429f40e780020cfa072c0010f3902d620d80bf013e0e9c05a406b8db62764114871d00d5038e000880512721ff205fc41b09e1010602087f081171acc05f407d80aa01f43fc84f680fb036402a8bad05dd0106034808b008200042e3858d00fa1ec43d587a101b60a9c4b685a080fb00043fa85c70b1a193c06d807d0b421fbc15387c880fb252418a87cd0d1e00dc0c1807c8117014c04587a681c3015406c8ac08117171c00a858d01b601041f387ef129216842a3808a81b3149430e808681171aa41b187710a02) (q (ReplayFast.packedGroup 6 0x2404c82bf0f2500260328095000e005c00480bf011a0292032c0030012005c04d81bd0c9e026200bc003012a002400382ab0e1e030c00b807f00ca01e444d81e11826147431c8b19051901e6001870f0d6617bc0398078802f001c15580090172019400b40a58f320afc3c140658006019406186b304ba098c0548403005e16140768377007e102c05284f4802f1acc00382ab00e6005c345868d09f60bdc1be83590f8602a40a740b98006106c2628081097212f41df8c1080cb000c38786b302a618dc05485870a3a100c420826300c902a62918100811b02343dc4099808e1f8204ac00900060994039870f0d661a3417b80b9103e0d14353863906e901e634682f70cf62c2c1be40238ffa02343de4009817a000c00382ab012a02a40048b510006186405a832d04820a4c06480788013008c04a80a90132133400f8008812b008c0038b9b012a04343dc80f1057e1f743cc40958fde008c02b80070556031c015802d0c3a0e9c4be885b173e05cc04a81da818f000c42080c708260a4419a8b5880af000c3ec83f105ee210451d868d0c06216a011c7ef00060b8413280070556046c02b8023005600b430e83a70b3e2e22011c0031082031c20984190f860a4c1bd80770442008c0c740c7800621041b180c70c120a4a063c01509f603a407f80c70ac5015e001867d0a4a0474269805709d50476001867d0a4a09941df84c1023e0a3c0eb81b3023a003a08fc0030cfa14941df84c110be04762078608823700540dc8363000e026c16087290e561c243dc8a771336050443f87490dc503c653b899b0f062d1407841118bc624c2086c797057e1e0207dc4810c9219da00cc78d003100e601c80fa80b3141c02c40fb81f61eda084c0350f7a285c3ff40fb942e1fa207cc003171a06d401740ed8d66052c2a7858481d712dc00140e18006020c264875481bf011c3f440db844a1ffa062cbd90005029e023877a813b229c0014007800e014a022c68f0d160c3c18889dd0f1a2c0c05886dd07a610b438080450189023e00185c30ba617342d9879a80e328344034007800e01c42cb87b90f920d1c04e4007800e014a01cca9b05ee023a003c00700721ee450b87f2813f000c161898503c200c61e2802d0c4600c404840978a3a00ac04f40078006025c01c87b900e20b0c00380a7065a14841668aed16a2034e03c84130c11032600184130531029e00180710072025c0f0851d013f02841d3809f14a230e204fc03b0a462c5427a40078006156c24f8653000e078420f83c50122180c345868d060a129a048c0030dca02442da409780720d8c04b82d7006a278204bc003007203f403882c30146078452880a1074e17e42158bbf043e230421f8c2109e9019e5288003078a149426084b9112210ac1fd80a7001d00e63dc807100ce02f40648003017a1acc161870f01a600e4001802b0052054419681088073000c05e80d30e1e0b0c359889b03c200e421f828d0a821a9431c86730b560a5402d8a990fc100e600181e1113602f406982e10b2e10ac20f864f007213ec04f403980061c3c161828d088a104422f87c309aa00e404b80f881a7000c38782c305c2178c057801b01a600ac19687670d7e0edc3e183d907fd034e00185e30ad20782064c071017f000c35982c30e1e261444d81e1078a14bc21584c1088a003c20485b50f860a3c1bf8a2706f902f61b180350fdd001e001841b02a20cb4042810d09822c140034067800601c405e86b30e1e02fc061889b03c2019c28e828d0a82148c2a786a50f8600fc31c825d047608dc11f40c380061acc161802b02a2148435f86710f8502fe001870f0586261420d889b03c20f1421584451096130205ec003058601c417080a90132007c266861900122d4405a8029065a2e24576841300f102d600180a103c1002600180090006078444d82c301420e9c2158bbf087e182204cc5e3015e133c00d8343000602bc00d85e3058621040f08c070ece0edc2028459013216ba033c0030586178c13f85bd00ce185401783b71082082a057c0030586178c2b340a980060b0c4c2889b03c20f14292890109d5028e00182c300520cb411082a3046102860168a51074e2e2204cc66d023d00d600a8034811f000c3b58aec811718ec583407180a601c40458c6510a631943df87cf011e0264629409d90a621a4047809996022bec50e408b80e2171c2c683e701b61ee4046807b0115023e1a38b1a81171f243f782fd068e16a4065407180e2014a040c003098a105a038c0710fe101fe001841b10621f0c161898512a61afc001852500fd01c63dc808100d2000c2e3858d01b601ec3f78a7d011a01c4161807304ca1f8428c8793000616342e38a7d01b61b5c07680ae8103171c0468a7d0b1a036c03d80710fde106c04080690006106c41882c300e61afc12e83a7007e153c05f4081868a1f0c0a286a880ff0e9c304824f052901f600a8a9b01422a62039c0030e1e1acc16180170c062e7c33c40718b8e163406d868b0d1a2e5418384a707461b5c250811c80df03543de810b0f662f2c33f406197ee314a02ec003032e06345c685ca80a31ef43df8775166229f452e8b45054e04fc5e586e3018500d6280871e804b1f3c3d987cd0b8e1f7200ac27b0007014c00a84f900a2000c01280350ab60c4c31d85cd10a6) (ReplayFast.packedGroup 6 0x98400140c5882e000a061c33d0005030625d8002817f1a8400140bd94f2000a03bc077000502ee5768002817305c400140b58aba000a059c127000502be6028002815b16f400140a98fb2000a052c3f1000501d603a8002808716cc0014015802a010a051c6e50005028613c8002813f19f400140998256000a04bc1e500050256056800281270a7c00140919682000a046cadf0005021e5708002810b2614001408390a2000a03fc2c3000501ee042800280f3020c00140718522000a037c293000501b600a806c80cf0c8400140658646000a030c3190005016e0ca800280af066c0014051859e000a025c2c50005011e1638002804b0b4c0014023800624ac410401d80a600740118003000e193c04d84650c5a02643ec82f715020ec200ec023003a000c003804108c900760018025000e008c023801f00020b1c232802b0c5a012c2668a5900aa1d8442d801d05ca005a00ec003003a01541d3807505de13dc147827c8097000c23287d90a4a0ec2023c00305a60312018c40301810096011800700061854232402380a6011c01180310c9e009401a8003000e020c26383f10fb228ec1098adf171a130c4aa84410bfd011e01280230c9e001c01a800307e21f64109832301f100960118007004a1a3c17b80550ec2005a012c00709f60302011c0010c9e026c0118013004a00c4011803d8006020c1f887d914760bdc347868d09f6180c2d384c0804700c4009864f007a000404d8b9b008e008a01ec003000e1f6417b8adf150206d2011c7c70f221f9c3f282a7079e28243a780230b4100e600180830992068c25f85290a4a0ed40178c45032216b4312403180a600c401e8003024a00e201ec03d000200c4327809b0096009602380248097000c3ec82f70d1e012628087ee807b000c0188001024200e6327803581360262018c01300a500b600180ad00aa100c27b806b074e033200ec00300aa0072014c003031a08e2009c00700aa1d8400940258d921f1c3f387d50fca24f452e874f0f460a9c598864300472f2c28a401d83e61d7c56f861d10b5004e0098017800e0154177834506be1aa401f85410165004e001800705ee2b7c347861d001313ec043400180060b44003831900260a4c02d866f039a005c07780090046082400040178006001c18c80130cde0824001801d002d008e00182d1000e0c64009829308c601d42ae802302a614743a284150d360b9c01f40238006005e0038319002619bc00b401d8006004c00383190cde07341b1809b0c9e00741048048803b004c00380af0006118c16883190526157403a83bb081e0e6453383dc802f03f400182d106320d4c1be822f0ad5004e0048068801f000c003831901a100260018007039a0c643f0864f0136014c02380d0800f001c0098ba30006004c00382ab002e003c00481e5054604140838ae500c20f1c14f400f8006001c0098017055600240cd81e502e20a8c08784cb010a0074007821101cd00260038013002e002408a82bd022d005e00180130012005c028819b03ca0984087805b0b6a0e6c61d80710ae612c4256854109f6124c27840178006004c0048661024a17b41a0805300460192009c0030052005c0038013006a00b4155805116a200240188025142e025c00181e1108214840698aec806b001c3ba82bf0f1500b6001800705560024009801700a200a45a880fd014600941b18109016900a60298051005200b400b80388053000c0f0802916b100b60018051001203f405181e1005a107c3f980350f72294450b884e806b004c004803d088e09a400480fd002e001c1558c17068a0df417b868d0d1e1834085834f13620fac4cd87e480631e1415f879a802f000c00382ab130a012c0f08017001200c200bc0030096001c1558013002e26140f083c5004a0d8c0868057006a149427540578006012c0038013002e0434155898503c200941b1803500cd012e0098007002e002401285c9057e0d3200bc0530006002400980070556005c00f8057009603f42f887d901462c4c37240578006054c47a404b80a600241b180130212015a009c0530006012c02882a31082004c01cc0090072025a025c0510026002404f40138006012c00480fd03720d8c00382ab00c21be402882a301462104269806f16a2004c0948109014101be1e2842501210186001817100a30024034404b8006002404986f903720d8c02582a30cc20bdc029801313c22a9c506404b8012044c08d80528093011c01a87e4804b039415f80f4801300240038ba300a60024024800300a206e401280090c9e001c155809b01760314364809900c21fc400a8b030b1a29f43dc834705fa27343eb87e101962c441d4811900960b72030c7c5002a1ecc3e787c70b1a21140af8a350a321e8c2d083cd136200140b186a9023209d2028c009004a000c092804984d6001a012c009004a2e8c003402580a6002400382ab00c2000c0378009000e229c01186c905aa009415e80488047000c028802317921f62037c009000e0aac03c806180de03142e3806080df000c004806f114e0182037c0d50b1a18443078b310bb201bc03d87ee80a3001c01282bd00a203c43c040798006002400388a700ca07640124065800604843ec83f1020a04b40cb80d7005d00260048052802f000c264812e8013005c04a864f000e))) (q (ReplayFast.packedGroup 5 0xaa2005c03100ce015406e80308007000c02940059062094c035400380d2000c00980050fc1000e003800b00060034000800f0f92006c014868b0d1e180c10382f70622008c00f8b8d03d61182011c001004e008c216842913d500a6003800b000600343e48509004f2c0c0588a5d0fe1009610082050571008e3c685a0803f131424580c516722e7c09183de801f000402482a4801b036402a808d05e60bbc51d829b00e1002e001800700c215ac51d80ae800b124c283800705b20114006400380d2003c00181b90c9e007c0098001000e0b643e4800b0a0e2a6454d80a716220c3c254868b00be10b43fb8751004e1b34002816b0b321d2c380803308a2008a00fc0010ef61f1c00f87e68047101c027400f80061f841b1800d001e01a2006c507001a1a2a00ec35503e202f2006c4930a0e001c16c868f0952081c216807c8007008c00e800302061a2c34684fb05ee003428081130002001c025802900ee01bc040807b019a00bc1dc841107320f7401d897908fe2dec2c3400d800e012c014807700de003403d80cd12ae00bc1dc841112f20e642ab808107b9000e0018007012a00740258025171a1a3417b806f00f603344a9802f0772104432d4025804a1a340bb82f700e1009642180e28047001c0288085016601840008353179a2acc55a81c706fa0dec497857f00b9007600e86050fe1007600e87f2803f0af401b401d8002007c00e826a803f00743e481b9006e1fc200ec007012a180c000806100a20994060809f018603341dc841101560e6441d8bcd00e61f8a001c007000200b404a80d900aa023404f802f05de01ec294815a8003014c00e87e100022de400e8039000e032c20f8001006a18343f085070016000c3474001800e00e406580410001007601c80eb0001000e04d84ab01e6009c36d874b0de60cac03640018046007404d8039004a1e4c04787ef0002000c06f82d70ca22d32001c01d0072009404780230f26000c000c001003a00f2001c001003a008c02380070072032c012800300560eec1e0801f099a17c452c80a100e900f659687c70fd228344704003803a001c60b83450072009406586030006011c544884f0552299c21340258046009201cc01d00d1008e05482f7004600e401e80070152019417b801d01c217c444980a2807b007442681128073001c054808d00f2149401c84c1078a00f2011c0070152023417b80a500f2007402b8023017e036c34784fb0a0213041d383b90e65009600380250192015c06380b505ee024434686030b6a30ec1dd8ae300e9000e215800281a30a8c00140cd90be000a065c465000503263378002818f) (q (ReplayFast.packedGroup 4 0xc0478000800b001400180010012051c00085c3000e02b430c86150222298c2d88267011a00bc02d80fb019e00fc1af82ee8013000c00085c30085001600980030002170c02183030dfe051a001c0b70003014c00480050556000c00080130742002c00681030006034417b80970002024c05c84d106e60164347400d8006000404e83a08017000400983a1012e001c06880890556015c04383a702b213da004c0050006003415580030002001c1d0805701a2021c17b83c511290016001800d000a00243e48b1116061fcc18b808b0c76018c42940058fc20024001800d0f92001c581800b000a2abc3f9808b0031002e00e80110fdd0016020841b011a0012004c00b001e2c44004850715362de44ee878d0f2a081c58189c88013000c30c800714c6005c17b808d00121a3a007c00f0f9100465818b45027e0a9c111400b8fc2000c30c809d001e193c2cb800712021f240058aaf0036156c4ee878d16061b7437a801d0f261f5c0088021002a007c35383650d1a1a3c0128a1c803f007c58185b90d46178456d836901621424347401f8d4a1aa42dc83670bc10076000877c803703dc02683868017015400580d901ee0e1c37680988027001c030800102ae02ea007c003001b001c0418007003a018400080af00fe0d4c5e6816f1566) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434438 : (runProg 6 (evenMask 217) (s2434438,get4 s2434438 0) p2434438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h43 h44 h53 h58 h59 h61 h64 h91 h122 h123 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u51 := (R (R (R Z4126 u43 43) u107 107) u115 115)
  have u117 := (R (R (R Z4127 u43 43) u53 53) u107 107)
  have u60 := (R (R (R Z4129 u43 43) u107 107) u124 124)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434438 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4145,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z1849,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨Z460,Z1280,Z2043,(R u57 Z2927 57)⟩,⟨(R u70 Z670 70),Z1487,Z2332,Z3446⟩,⟨Z858,Z1637,Z2482,Z4024⟩⟩,⟨⟨(R u6 Z261 6),(R u7 Z1118 7),(R u6 Z1912 6),(R u117 Z2784 117)⟩,⟨(R (R Z551 u44 44) u140 140),(R u91 Z1365 91),Z2122,(R Z3210 u122 122)⟩,⟨(R u71 Z720 71),Z1512,Z2358,Z3545⟩,⟨(R Z894 u66 66),Z1698,(R (R Z2563 u58 58) u178 178),Z4050⟩⟩,⟨⟨Z368,Z1163,(R u70 Z1950 70),(R u63 Z2814 63)⟩,⟨Z580,(R Z1396 u27 27),(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨(R Z760 u8 8),Z1532,Z2382,Z3644⟩,⟨(R Z975 u148 148),Z1731,(R (R (R u51 Z2619 51) u59 59) u179 179),Z4086⟩⟩,⟨⟨Z428,Z1202,(R u71 Z2000 71),Z2891⟩,⟨(R Z632 u69 69),(R (R Z1453 u61 61) u157 157),(R (R Z2299 u61 61) u173 173),Z3380⟩,⟨(R u1 Z795 1),(R Z1584 u127 127),Z2444,Z3811⟩,⟨(R (R Z1027 u5 5) u53 53),Z1799,(R u60 Z2667 60),(R (R Z4113 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1086 70),Z1879,Z2766⟩,⟨(R Z469 u66 66),(R (R Z1294 u58 58) u154 154),Z2051,Z3178⟩,⟨(R u70 Z677 70),Z1492,Z2337,Z3473⟩,⟨(R Z868 u2 2),(R u1 Z1647 1),Z2486,Z4032⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1127 7),(R u6 Z1921 6),(R u117 Z2788 117)⟩,⟨Z557,(R u91 (R Z1369 u89 89) 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z727 71),Z1517,Z2362,Z3581⟩,⟨(R u51 Z902 51),Z1707,Z2580,Z4054⟩⟩,⟨⟨(R u1 Z377 1),Z1178,(R u7 Z1965 7),(R u117 Z2835 117)⟩,⟨Z607,(R u91 Z1406 91),Z2264,Z3324⟩,⟨Z771,(R u63 Z1543 63),(R u63 Z2396 63),Z3663⟩,⟨Z980,(R Z1742 u66 66),(R u51 Z2650 51),(R (R Z4092 u43 43) u107 107)⟩⟩,⟨⟨Z437,(R Z1212 u72 72),Z2005,Z2897⟩,⟨(R u6 Z641 6),Z1462,Z2304,Z3386⟩,⟨(R u1 Z804 1),Z1601,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u117 Z1037 117),(R (R Z1823 u44 44) u164 164),Z2692,Z4119⟩⟩⟩,⟨⟨⟨Z161,(R u70 Z1097 70),(R u117 Z1884 117),Z2771⟩,⟨Z501,(R (R Z1317 u89 89) u122 122),(R Z2061 u72 72),Z3198⟩,⟨(R u7 Z688 7),Z1497,Z2342,Z3495⟩,⟨Z876,(R u1 Z1655 1),(R u57 Z2497 57),Z4037⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1144 71),(R u70 Z1935 70),Z2793⟩,⟨Z568,(R u60 Z1388 60),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3306⟩,⟨Z735,Z1522,Z2367,Z3610⟩,⟨Z925,(R Z1718 u2 2),(R (R Z2589 u113 113) u122 122),Z4061⟩⟩,⟨⟨(R u1 Z386 1),(R Z1187 u8 8),(R u7 Z1976 7),Z2862⟩,⟨Z613,Z1413,(R (R Z2273 u107 107) u124 124),Z3351⟩,⟨Z781,(R Z1555 u27 27),Z2412,Z3703⟩,⟨Z992,Z1746,(R u60 (R u51 Z2655 51) 60),Z4098⟩⟩,⟨⟨(R Z446 u2 2),(R u57 Z1225 57),Z2022,Z2903⟩,⟨(R u6 Z648 6),(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),Z3413⟩,⟨(R u65 Z824 65),(R (R Z1613 u64 64) u160 160),Z2467,Z4015⟩,⟨(R u117 Z1045 117),Z1828,(R (R Z2698 u115 115) u124 124),(R (R Z4125 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z187,Z1105,(R u117 Z1892 117),(R u117 Z2780 117)⟩,⟨(R (R Z522 u67 67) u107 107),(R Z1321 u122 122),(R u57 Z2081 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z701 7),Z1508,Z2348,Z3519⟩,⟨Z884,(R (R Z1687 u105 105) u113 113),Z2547,Z4041⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1153 71),(R u70 Z1944 70),Z2806⟩,⟨Z575,Z1392,(R (R Z2164 u105 105) u122 122),(R (R Z3313 u124 124) u127 127)⟩,⟨Z751,Z1528,Z2372,Z3633⟩,⟨Z951,Z1724,(R u51 Z2613 51),(R (R Z4080 u43 43) u107 107)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1194,(R u71 Z1991 71),(R (R Z2884 u64 64) u184 184)⟩,⟨Z622,Z1428,Z2281,Z3373⟩,⟨(R Z789 u72 72),(R u91 Z1565 91),(R (R Z2434 u107 107) u127 127),Z3752⟩,⟨Z1001,Z1773,(R u60 Z2661 60),Z4105⟩⟩,⟨⟨Z453,(R Z1237 u27 27),(R Z2034 u8 8),Z2909⟩,⟨(R u70 Z661 70),Z1482,(R (R Z2328 u105 105) u125 125),Z3427⟩,⟨Z847,Z1628,Z2476,Z4020⟩,⟨(R u6 Z1063 6),Z1841,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4149,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),Z1850,Z2753⟩,⟨Z463,(R (R Z1291 u58 58) u154 154),Z2045,(R u57 Z2928 57)⟩,⟨(R u70 Z673 70),Z1488,Z2333,Z3469⟩,⟨Z860,Z1638,Z2483,Z4025⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1120 7),(R u6 Z1915 6),(R u117 Z2785 117)⟩,⟨(R (R Z552 u44 44) u140 140),(R u123 (R u91 Z1366 91) 123),Z2124,(R u63 Z3231 63)⟩,⟨(R u71 Z721 71),Z1513,Z2359,Z3546⟩,⟨(R Z895 u66 66),Z1701,(R (R Z2565 u58 58) u178 178),Z4051⟩⟩,⟨⟨(R u1 Z370 1),Z1168,(R u70 Z1951 70),(R u63 Z2815 63)⟩,⟨Z596,(R u91 Z1402 91),(R Z2169 u122 122),Z3320⟩,⟨(R Z761 u8 8),Z1533,(R u63 Z2385 63),Z3645⟩,⟨(R Z976 u148 148),Z1733,Z2647,Z4088⟩⟩,⟨⟨Z431,Z1204,(R u71 Z2002 71),Z2892⟩,⟨Z633,(R (R Z1454 u61 61) u157 157),(R (R Z2300 u61 61) u173 173),Z3382⟩,⟨(R u1 Z798 1),Z1587,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3813⟩,⟨Z1032,Z1800,Z2685,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1089 70),Z1880,Z2767⟩,⟨(R Z472 u66 66),(R (R Z1295 u58 58) u154 154),Z2054,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z679 70),Z1493,Z2339,Z3488⟩,⟨Z872,(R u1 Z1649 1),Z2487,Z4034⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1129 7),(R u6 Z1923 6),Z2790⟩,⟨Z560,Z1375,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u71 Z729 71),Z1518,Z2363,Z3586⟩,⟨(R u51 Z905 51),Z1710,Z2583,Z4055⟩⟩,⟨⟨(R u1 Z379 1),Z1181,(R u7 Z1967 7),(R u117 Z2836 117)⟩,⟨Z609,(R u91 Z1407 91),Z2267,Z3325⟩,⟨Z775,(R u63 Z1544 63),(R u63 Z2398 63),Z3670⟩,⟨Z981,(R Z1743 u66 66),(R u51 Z2651 51),Z4093⟩⟩,⟨⟨Z440,(R Z1213 u72 72),Z2011,Z2900⟩,⟨(R u6 Z642 6),Z1468,Z2306,Z3388⟩,⟨(R u1 Z806 1),(R (R Z1609 u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u117 Z1039 117),(R (R Z1824 u44 44) u164 164),(R (R Z2694 u115 115) u124 124),Z4121⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u70 Z1100 70),(R u117 Z1886 117),(R Z2776 u53 53)⟩,⟨(R u91 Z503 91),(R (R Z1318 u89 89) u122 122),(R u57 Z2070 57),Z3199⟩,⟨(R u7 Z694 7),Z1499,Z2343,Z3500⟩,⟨Z878,(R u1 Z1656 1),(R u57 (R u51 Z2502 51) 57),(R (R Z4038 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1148 71),(R u70 Z1938 70),Z2794⟩,⟨Z569,Z1389,Z2154,Z3310⟩,⟨Z739,Z1523,Z2368,Z3611⟩,⟨(R u91 Z926 91),Z1720,(R (R Z2591 u113 113) u122 122),Z4077⟩⟩,⟨⟨(R u65 Z396 65),(R Z1189 u8 8),(R u7 Z1977 7),(R (R Z2880 u64 64) u184 184)⟩,⟨Z616,Z1415,(R (R Z2274 u107 107) u124 124),Z3352⟩,⟨Z784,(R u91 Z1561 91),(R (R Z2429 u107 107) u127 127),Z3746⟩,⟨Z995,(R u51 Z1749 51),(R u60 (R u51 Z2656 51) 60),Z4100⟩⟩,⟨⟨Z448,(R u57 Z1226 57),Z2025,Z2906⟩,⟨(R u6 Z650 6),(R (R Z1479 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3415⟩,⟨(R u65 Z830 65),Z1620,Z2468,Z4016⟩,⟨(R u117 Z1048 117),Z1833,(R u117 Z2730 117),(R (R Z4128 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1110,(R u117 Z1895 117),(R u117 Z2781 117)⟩,⟨Z527,(R u123 (R u91 Z1355 91) 123),(R u57 Z2083 57),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z706 7),Z1509,Z2351,Z3521⟩,⟨Z886,Z1693,Z2548,Z4044⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1155 71),(R u70 Z1946 70),(R u63 (R u51 Z2811 51) 63)⟩,⟨Z577,(R u60 Z1393 60),(R Z2165 u105 105),(R (R Z3315 u124 124) u127 127)⟩,⟨Z752,Z1529,Z2374,Z3635⟩,⟨Z952,Z1725,(R (R (R u51 Z2615 51) u59 59) u179 179),Z4081⟩⟩,⟨⟨Z421,Z1196,(R u71 Z1993 71),Z2887⟩,⟨Z625,(R (R Z1450 u61 61) u157 157),Z2283,Z3375⟩,⟨(R Z790 u72 72),(R u91 Z1566 91),Z2435,Z3754⟩,⟨Z1002,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u60 Z2662 60),Z4106⟩⟩,⟨⟨Z454,Z1269,(R Z2035 u8 8),Z2910⟩,⟨(R u70 Z664 70),Z1484,Z2329,Z3441⟩,⟨Z849,Z1634,Z2478,Z4021⟩,⟨(R u6 Z1067 6),Z1842,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4151,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1076 6),Z1851,Z2764⟩,⟨Z466,(R (R Z1292 u58 58) u154 154),Z2048,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z674 70),Z1490,Z2334,Z3470⟩,⟨Z863,Z1639,Z2484,Z4028⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1124 7),(R u6 Z1918 6),(R u117 Z2786 117)⟩,⟨(R (R Z553 u44 44) u140 140),(R u123 (R u91 Z1367 91) 123),Z2126,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z723 71),Z1514,Z2360,Z3550⟩,⟨(R Z896 u66 66),Z1704,(R (R Z2567 u58 58) u178 178),Z4052⟩⟩,⟨⟨(R u1 Z373 1),Z1172,Z1952,(R u63 (R u51 Z2823 51) 63)⟩,⟨(R Z601 u5 5),(R u91 Z1403 91),Z2260,Z3321⟩,⟨Z768,Z1534,(R u63 Z2390 63),Z3651⟩,⟨(R Z977 u148 148),Z1736,(R u51 Z2648 51),Z4090⟩⟩,⟨⟨Z433,Z1207,(R u71 Z2003 71),Z2895⟩,⟨(R u6 Z635 6),Z1456,(R (R Z2301 u61 61) u173 173),Z3384⟩,⟨(R u1 Z800 1),Z1590,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u117 Z1034 117),Z1806,Z2686,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1091 70),(R u117 Z1881 117),Z2768⟩,⟨Z474,Z1307,(R Z2059 u72 72),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z682,Z1494,Z2340,Z3489⟩,⟨Z873,(R u1 Z1650 1),(R u57 (R u51 Z2490 51) 57),Z4035⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1130 7),(R u6 Z1924 6),Z2791⟩,⟨Z565,Z1386,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3304⟩,⟨(R u71 Z730 71),Z1519,Z2365,Z3602⟩,⟨(R u51 Z911 51),(R Z1715 u2 2),Z2586,Z4056⟩⟩,⟨⟨(R u1 Z382 1),(R Z1184 u8 8),(R u7 Z1968 7),(R (R Z2857 u115 115) u127 127)⟩,⟨Z610,(R u91 Z1409 91),(R (R Z2270 u107 107) u124 124),Z3327⟩,⟨Z777,(R u63 Z1549 63),(R Z2404 u43 43),Z3689⟩,⟨Z984,(R Z1744 u66 66),(R u60 (R u51 Z2652 51) 60),Z4094⟩⟩,⟨⟨(R Z442 u2 2),(R Z1214 u72 72),Z2016,Z2901⟩,⟨(R u6 Z644 6),(R (R Z1476 u89 89) u125 125),Z2311,Z3390⟩,⟨(R u1 Z811 1),(R (R Z1610 u64 64) u160 160),Z2464,Z3866⟩,⟨Z1041,(R (R Z1825 u44 44) u164 164),(R (R Z2695 u115 115) u124 124),(R (R Z4123 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1102 70),Z1889,(R Z2777 u53 53)⟩,⟨(R u91 Z506 91),(R (R Z1319 u89 89) u122 122),(R u57 Z2072 57),Z3200⟩,⟨(R u7 Z695 7),Z1500,Z2345,Z3505⟩,⟨Z880,(R u65 Z1670 65),(R u57 (R u51 Z2503 51) 57),Z4039⟩⟩,⟨⟨(R u7 Z297 7),(R u71 Z1150 71),(R u70 Z1940 70),Z2796⟩,⟨Z572,(R u60 Z1390 60),Z2158,(R (R Z3311 u124 124) u127 127)⟩,⟨Z745,Z1525,Z2369,Z3613⟩,⟨(R u91 Z929 91),Z1721,(R (R Z2592 u113 113) u122 122),Z4078⟩⟩,⟨⟨(R u65 Z399 65),Z1190,(R u7 Z1978 7),(R (R Z2881 u64 64) u184 184)⟩,⟨Z618,Z1418,Z2276,Z3353⟩,⟨(R Z786 u72 72),Z1562,(R (R Z2431 u107 107) u127 127),Z3749⟩,⟨Z998,(R u51 Z1752 51),(R u60 Z2658 60),Z4102⟩⟩,⟨⟨Z450,(R u57 Z1234 57),Z2028,Z2907⟩,⟨(R u6 Z651 6),(R (R Z1480 u89 89) u125 125),(R Z2326 u125 125),Z3417⟩,⟨(R (R Z840 u89 89) u113 113),Z1621,Z2470,Z4018⟩,⟨(R Z1051 u69 69),Z1837,(R u117 Z2736 117),(R (R Z4130 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u7 Z1113 7),(R Z1900 u69 69),(R u117 Z2782 117)⟩,⟨Z538,(R u123 (R u91 Z1357 91) 123),(R Z2086 u43 43),(R Z3208 u125 125)⟩,⟨(R u71 Z714 71),Z1510,Z2356,Z3522⟩,⟨Z889,Z1695,Z2560,Z4046⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1156 71),(R u70 Z1947 70),(R u51 Z2812 51)⟩,⟨Z578,(R u60 Z1394 60),(R (R Z2166 u105 105) u122 122),Z3317⟩,⟨Z755,Z1530,Z2377,Z3641⟩,⟨(R Z972 u148 148),Z1727,(R (R (R u51 Z2616 51) u59 59) u179 179),Z4082⟩⟩,⟨⟨Z424,Z1198,(R u71 Z1994 71),Z2888⟩,⟨(R Z627 u69 69),(R (R Z1451 u61 61) u157 157),Z2289,Z3376⟩,⟨(R Z791 u72 72),(R u91 Z1571 91),Z2437,Z3756⟩,⟨Z1003,(R (R (R Z1797 u67 67) u107 107) u115 115),(R u60 Z2664 60),Z4109⟩⟩,⟨⟨Z457,Z1275,Z2038,Z2911⟩,⟨(R u70 Z667 70),Z1485,Z2330,Z3443⟩,⟨Z854,Z1635,Z2479,(R (R Z4022 u43 43) u107 107)⟩,⟨(R u6 Z1069 6),Z1847,(R (R u117 Z2750 117) u125 125),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4163,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1077 6),(R (R Z1875 u5 5) u53 53),Z2765⟩,⟨(R Z468 u66 66),(R (R Z1293 u58 58) u154 154),Z2049,Z3158⟩,⟨(R u70 Z676 70),Z1491,Z2335,Z3472⟩,⟨(R Z866 u2 2),(R u1 Z1644 1),Z2485,Z4030⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1126 7),(R u6 Z1920 6),(R u117 Z2787 117)⟩,⟨Z554,(R u123 (R u91 Z1368 91) 123),Z2135,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z726 71),Z1516,Z2361,Z3553⟩,⟨Z898,Z1705,Z2579,(R (R Z4053 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z376 1),Z1174,Z1958,(R u63 (R u51 Z2824 51) 63)⟩,⟨(R Z602 u5 5),(R u91 Z1404 91),Z2262,Z3323⟩,⟨Z769,(R u63 Z1538 63),(R u63 Z2392 63),Z3661⟩,⟨Z978,(R Z1741 u66 66),(R u60 (R u51 Z2649 51) 60),Z4091⟩⟩,⟨⟨Z434,(R Z1210 u72 72),(R u71 Z2004 71),Z2896⟩,⟨(R u6 Z638 6),Z1457,(R (R Z2302 u61 61) u173 173),Z3385⟩,⟨(R u1 Z802 1),Z1595,(R (R Z2459 u64 64) u176 176),Z3817⟩,⟨Z1035,(R (R Z1820 u44 44) u164 164),Z2689,Z4116⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1093 70),Z1883,Z2770⟩,⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z1312,(R Z2060 u72 72),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z686,Z1496,Z2341,Z3491⟩,⟨Z875,(R u1 Z1653 1),(R u57 Z2496 57),Z4036⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1139 71),(R u6 Z1925 6),Z2792⟩,⟨Z566,Z1387,(R (R Z2142 u58 58) u170 170),Z3305⟩,⟨(R u71 Z732 71),Z1520,Z2366,Z3608⟩,⟨(R (R Z919 u3 3) u27 27),(R Z1716 u2 2),(R (R Z2588 u113 113) u122 122),Z4059⟩⟩,⟨⟨(R u1 Z385 1),(R Z1186 u8 8),(R u7 Z1973 7),Z2859⟩,⟨Z612,Z1412,(R (R Z2272 u107 107) u124 124),Z3328⟩,⟨Z778,(R u63 Z1550 63),Z2410,Z3696⟩,⟨Z990,(R Z1745 u66 66),(R u51 Z2653 51),Z4095⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1223 57),Z2019,Z2902⟩,⟨(R u6 Z647 6),(R (R Z1477 u89 89) u125 125),Z2317,Z3412⟩,⟨(R u65 Z821 65),(R (R Z1612 u64 64) u160 160),Z2466,Z3868⟩,⟨(R u117 Z1043 117),Z1827,(R (R Z2697 u115 115) u124 124),(R (R Z4124 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u70 Z1103 70),(R u117 Z1890 117),(R Z2778 u53 53)⟩,⟨(R u91 Z512 91),(R (R Z1320 u89 89) u122 122),(R u57 Z2074 57),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z700 7),Z1502,Z2346,Z3517⟩,⟨Z882,(R u65 Z1673 65),Z2541,Z4040⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1152 71),(R u70 Z1941 70),Z2797⟩,⟨Z574,(R u60 Z1391 60),Z2161,(R (R Z3312 u124 124) u127 127)⟩,⟨Z749,Z1526,Z2371,Z3632⟩,⟨(R (R Z947 u67 67) u115 115),Z1722,(R Z2593 u122 122),Z4079⟩⟩,⟨⟨(R u65 Z405 65),Z1191,(R u71 Z1988 71),(R (R Z2883 u64 64) u184 184)⟩,⟨Z619,(R Z1427 u124 124),Z2280,Z3372⟩,⟨(R Z787 u72 72),Z1563,(R (R Z2433 u107 107) u127 127),Z3750⟩,⟨Z999,(R (R Z1768 u3 3) u43 43),Z2660,(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨Z451,(R u57 Z1235 57),(R Z2033 u8 8),Z2908⟩,⟨(R u6 Z653 6),Z1481,(R (R Z2327 u105 105) u125 125),Z3425⟩,⟨Z845,Z1627,Z2471,Z4019⟩,⟨Z1057,Z1839,(R u117 Z2742 117),Z4132⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u7 Z1116 7),Z1905,(R u117 Z2783 117)⟩,⟨(R (R Z550 u44 44) u140 140),(R u123 (R u91 Z1358 91) 123),Z2117,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z717 71),Z1511,Z2357,Z3524⟩,⟨(R Z892 u66 66),Z1696,(R (R Z2562 u58 58) u178 178),Z4049⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1158,(R u70 Z1949 70),(R u51 Z2813 51)⟩,⟨Z579,(R u60 Z1395 60),(R (R Z2167 u105 105) u122 122),Z3318⟩,⟨Z758,Z1531,Z2381,Z3642⟩,⟨(R Z973 u148 148),Z1730,(R (R (R u51 Z2618 51) u59 59) u179 179),Z4083⟩⟩,⟨⟨Z425,Z1200,(R u71 Z1999 71),Z2890⟩,⟨(R Z628 u69 69),(R (R Z1452 u61 61) u157 157),(R (R Z2297 u61 61) u173 173),Z3378⟩,⟨Z792,(R u91 Z1572 91),Z2439,Z3810⟩,⟨Z1004,(R (R (R Z1798 u67 67) u107 107) u115 115),(R u60 Z2665 60),Z4111⟩⟩,⟨⟨Z459,Z1277,Z2039,(R u57 Z2926 57)⟩,⟨(R u70 Z668 70),Z1486,Z2331,Z3445⟩,⟨Z856,Z1636,Z2480,Z4023⟩,⟨(R u6 Z1071 6),Z1848,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4143⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434438 ok2434438)
