import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2457643 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13503584176538449985582) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 12080701492) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 47834259308566)) (node (node (lf 385031) (lf 8389492828) (lf 385031) (lf 385031)) (node (lf 3837174991453258285064) (lf 98967321215016) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1144019321196298398) (lf 123709890977997)) (node (node (lf 84023517546408279848181766) (lf 3211535) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15906250925) (lf 128657893703776) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 141302345490653)) (node (node (lf 2214830107) (lf 3211615) (lf 2214830107) (lf 2214830107)) (lf 30239992635415) (lf 15906513101) (lf 66527500754985))) (node (node (node (lf 73733) (lf 140203773452495) (lf 73733) (lf 73733)) (node (lf 3020202019) (lf 15704580202) (lf 3020202019) (lf 3020202019)) (lf 68723570860077) (lf 136903762043033)) (node (node (lf 139273) (lf 69826438225983) (lf 139273) (lf 139273)) (node (lf 128105521225897) (lf 119858847760436) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 53332690034719)) (node (node (lf 18143619768341) (lf 3244315) (lf 18143619768341) (lf 18143619768341)) (lf 11879702699) (lf 128107132035271) (lf 843875)) (node (node (lf 12684894365) (lf 3252619) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 14027448523) (lf 136904835670185))) (node (node (node (lf 1630343) (lf 17248919729) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 12483436602) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971869) (lf 423388948615282762)) (node (node (lf 5570256915) (lf 141304359002361) (lf 5570256915) (lf 5570256915)) (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (lf 5167980613) (lf 123710025195735)) (node (node (lf 101715094446217) (lf 3195179) (lf 101715094446217) (lf 101715094446217)) (lf 11879702697) (lf 50033081278531) (lf 59380608024644)) (node (node (lf 6375858207) (lf 12080685108) (lf 6375858207) (lf 6375858207)) (lf 66524279119897) (lf 123709085573321) (lf 131407411765419))) (node (node (node (lf 630829) (lf 2072825) (lf 630829) (lf 630829)) (node (lf 127005875314855) (lf 16912621692) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148527) (lf 53332555817037)) (node (node (lf 86321931657363) (lf 3260675) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251173) (lf 138551887888456) (lf 3020251173) (lf 3020251173)) (lf 56630151012419) (lf 8265145767599913156766)) (node (node (lf 10404368998033204142098) (lf 3162439) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140480991253) (lf 1053955576194228418) (lf 495452590436827174)) (node (node (lf 53328528793625) (lf 15704563818) (lf 53328528793625) (lf 53328528793625)) (lf 1116994424628740264) (lf 6241804357) (lf 15906726093)))) (node (node (node (node (lf 9518817198302440767492) (lf 16040943823) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422871587) (lf 12483354682) (lf 3422871587) (lf 3422871587)) (lf 104466222637210) (lf 119311441649815)) (node (node (lf 9961593105864873607174) (lf 68726725247036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 117659019165736) (lf 92919941079177) (lf 92919941079177)) (lf 4228358177) (lf 139103053766813)) (node (node (lf 118207768879251) (lf 3326223) (lf 118207768879251) (lf 118207768879251)) (node (lf 8707709976289488486564) (lf 128658296356966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489772093574) (lf 141302345490641)) (node (node (lf 2214830101) (lf 3342687) (lf 2214830101) (lf 2214830101)) (lf 252231819058266134) (lf 8707854109071898132676) (lf 7047028777))) (node (node (node (lf 1122437) (lf 17248936173) (lf 1122437) (lf 1122437)) (node (lf 3557105701) (lf 16912539772) (lf 3557105701) (lf 3557105701)) (lf 8389107765) (lf 136903761928345)) (node (node (lf 1187977) (lf 69826371108926) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 69825498701903)) (node (node (lf 18143619751945) (lf 3244321) (lf 18143619751945) (lf 18143619751945)) (lf 11745452199) (lf 128107132035269) (lf 7181492323)) (node (node (lf 14832607389) (lf 1105925) (lf 14832607389) (lf 14832607389)) (lf 66524279136309) (lf 13893198023) (lf 61030211084363))) (node (node (node (lf 79791760533807327459983364) (lf 15638077617) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540153895) (lf 14362484822) (lf 56628540153895) (lf 56628540153895)) (lf 1135011022429847708) (lf 423388398255423514)) (node (node (lf 10403111059) (lf 141304358969569) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 123157785346106) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 123710025162959)) (node (node (lf 6789122479188201341064) (lf 3211569) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959857203) (lf 12175328513094859710530) (lf 59380607778852)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 15101206733) (lf 129758144315562))) (node (node (node (lf 1679505) (lf 2039929) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 8389369947)) (node (node (lf 810733704834072708) (lf 3178761) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094042157) (lf 126458199326806) (lf 4094042157) (lf 4094042157)) (lf 98531217785703672605851654) (lf 1843297)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524986900) (lf 5436448837) (lf 131407143297191)) (node (node (lf 6509830169) (lf 16912523388) (lf 6509830169) (lf 6509830169)) (lf 1531963) (lf 6174687300) (lf 16980484301)))) (node (node (node (node (lf 1204359) (lf 16040911023) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 118761685827734)) (node (node (lf 1302663) (lf 141304224653533) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 128654135607336) (lf 128104984289447) (lf 128104984289447)) (lf 34088887451696) (lf 1008927827197264028)) (node (node (lf 100615985488019) (lf 3277077) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228259887) (lf 136355146301546) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 141302345474257)) (node (node (lf 6241361941) (lf 3244397) (lf 6241361941) (lf 6241361941)) (lf 101717107859607) (lf 6376005711) (lf 15638257865))) (node (node (node (lf 1105927) (lf 16040927409) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 10201735192) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810909) (lf 9150593986187843141784)) (node (node (lf 1204243) (lf 141304358756543) (lf 1204243) (lf 1204243)) (node (lf 25841543503907) (lf 109963377180726) (lf 25841543503907) (lf 25841543503907)) (lf 13624729795) (lf 52232909938719)) (node (node (lf 252219172996694024) (lf 3195173) (lf 252219172996694024) (lf 252219172996694024)) (lf 16040452263) (lf 8560262142083443769540) (lf 7181459491)) (node (node (lf 2214846487) (lf 1187845) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 16040714439) (lf 61030076801099))) (node (node (node (lf 7379382255801213173892) (lf 1071986469257216176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 15033573472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228341807) (lf 122610245001371)) (node (node (lf 1677893651) (lf 17249018081) (lf 1677893651) (lf 1677893651)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 112163609419908) (lf 140202833862815)) (node (node (lf 7969822190145161576584) (lf 3162419) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405347) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 14966579355) (lf 14362386518) (lf 14966579355) (lf 14966579355)) (lf 101717107875993) (lf 745555) (lf 7315742797))) (node (node (node (lf 1417373) (lf 16712016089) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 117657945423896) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 6510321741)) (node (node (lf 47830433718291) (lf 3326217) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315365933) (lf 139652339056726) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 53332555735073)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (lf 12685090997) (lf 7315497029) (lf 127558852591782)) (node (node (lf 123705863954585) (lf 1187847) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115739) (lf 6174572564) (lf 69826438324327)))) (node (node (node (node (lf 1597587) (lf 131407411994831) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (lf 8389107771) (lf 136904298930391)) (node (node (lf 1695903) (lf 16980353213) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 100067638165556) (lf 128104984289445) (lf 128104984289445)) (lf 32989107322912) (lf 1826911)) (node (node (lf 6715326495144419672198) (lf 3277079) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (lf 468418346611163144) (lf 9445746397716005191840)) (node (node (lf 10537361557) (lf 3211631) (lf 10537361557) (lf 10537361557)) (lf 104465954168982) (lf 7449731147) (lf 128108608430249))) (node (node (node (lf 581639) (lf 17248919785) (lf 581639) (lf 581639)) (node (lf 810740302977712260) (lf 12080783412) (lf 810740302977712260) (lf 810740302977712260)) (lf 139100906021045) (lf 52233044189259)) (node (node (lf 1812127763) (lf 140754602934462) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 126456051843126) (lf 58827831861283) (lf 58827831861283)) (lf 4899512387) (lf 69825364418591)) (node (node (lf 119307817394327) (lf 3211559) (lf 119307817394327) (lf 119307817394327)) (lf 3288719401) (lf 8560262142083443769480) (lf 6644342821)) (node (node (lf 4228112411) (lf 10201636888) (lf 4228112411) (lf 4228112411)) (lf 3825639449) (lf 53331750412361) (lf 486447590205374506))) (node (node (node (lf 630801) (lf 811091) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 15704662122) (lf 100616656707747) (lf 100616656707747)) (lf 4228309023) (lf 120960977551514)) (node (node (lf 1946361877) (lf 3195139) (lf 1946361877) (lf 1946361877)) (node (lf 1053944578930204834) (lf 123158724870216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 3309875) (lf 50031738724379) (lf 50031738724379)) (lf 92484965266054652776169490) (lf 129206509461699) (lf 495453140528414790)) (node (node (lf 8191210140627843104918) (lf 15033475168) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 5839151171) (lf 8389501005))) (node (node (node (lf 253969) (lf 141303956185273) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 128653061865496) (lf 26940786647049) (lf 26940786647049)) (lf 140200551833775) (lf 68725987057693)) (node (node (lf 47832446984211) (lf 3260685) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 53332622835744)) (node (node (lf 120409073868947) (lf 3195229) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 14832738507) (lf 8121032807)) (node (node (lf 1008894837821472912) (lf 10201653272) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 279256166205571098) (lf 47834326425623) (lf 69826438324271))))) (node (node (node (node (node (lf 286739) (lf 13503584176538181550126) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 12214255623) (lf 3422855203) (lf 3422855203)) (lf 103916399583387) (lf 51682885550102)) (node (node (lf 647175) (lf 8389492796) (lf 647175) (lf 647175)) (node (lf 3837174995301750325256) (lf 100066832859176) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1144019321196232862) (lf 139103322218715)) (node (node (lf 84023517546408279781031942) (lf 3244303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992677) (lf 136354475212896) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 123710025179345)) (node (node (lf 1946378261) (lf 3244383) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 14832738501) (lf 57731273269289))) (node (node (node (lf 172037) (lf 140203773452463) (lf 172037) (lf 172037)) (node (lf 3557072931) (lf 16643981319) (lf 3557072931) (lf 3557072931)) (lf 68723570860061) (lf 136904298930377)) (node (node (lf 270353) (lf 8523726942) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 123157382692916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 53332690001999)) (node (node (lf 13745439023113) (lf 3277083) (lf 13745439023113) (lf 13745439023113)) (lf 11879702695) (lf 114912455614601) (lf 876643)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (lf 3825655861) (lf 14027448519) (lf 1117020816129196200))) (node (node (node (lf 1122313) (lf 15906513073) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 13422362641) (lf 56627600613411) (lf 56627600613411)) (lf 851282596235411612) (lf 423388948615282714)) (node (node (lf 3025491222364862709779) (lf 17249067261) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129204361732267) (lf 109963645616186) (lf 129204361732267) (lf 129204361732267)) (lf 5167980613) (lf 123710025195727)) (node (node (lf 119309428007061) (lf 3260715) (lf 119309428007061) (lf 119309428007061)) (lf 11879686313) (lf 58829979639883) (lf 59380608024612)) (node (node (lf 3468267126628559306774) (lf 12214255621) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 3825541145) (lf 14027448521) (lf 130857723322570))) (node (node (node (lf 9887797121271134814212) (lf 2039989) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 17046683665) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 68725987057755)) (node (node (lf 99516071190675) (lf 3293443) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009387) (lf 139651399532616) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 10404369013426501156891) (lf 3211591) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339638464533) (lf 1679437) (lf 131407277777095)) (node (node (lf 6509830175) (lf 16643981317) (lf 6509830175) (lf 6509830175)) (lf 1116994424628740248) (lf 6241804309) (lf 15906726061)))) (node (node (node (node (lf 1204357) (lf 16040943791) (lf 1204357) (lf 1204357)) (node (lf 3422904355) (lf 13422362631) (lf 3422904355) (lf 3422904355)) (lf 855787295844155546) (lf 122609976533143)) (node (node (lf 1302673) (lf 17249050861) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 4228259873) (lf 139103322218701)) (node (node (lf 100615985504407) (lf 3178773) (lf 100615985504407) (lf 100615985504407)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 123709890961617)) (node (node (lf 4093911069) (lf 3342697) (lf 4093911069) (lf 4093911069)) (lf 279253966913847318) (lf 1695823) (lf 66527500509225))) (node (node (node (lf 1220741) (lf 16040960209) (lf 1220741) (lf 1220741)) (node (lf 3557138469) (lf 17046683655) (lf 3557138469) (lf 3557138469)) (lf 8389107757) (lf 1117015867454570696)) (node (node (lf 1319057) (lf 69826371108926) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 3615931174303144902723) (lf 69825498701855)) (node (node (lf 31337759285257) (lf 3277089) (lf 31337759285257) (lf 31337759285257)) (lf 12819226795) (lf 128107668906181) (lf 6913024067)) (node (node (lf 8117414157133615939732) (lf 1089543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825655849) (lf 14966972619) (lf 61030211084331))) (node (node (node (lf 79791760605864921497911300) (lf 17248690353) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724199971) (lf 14630469649) (lf 30239724199971) (lf 30239724199971)) (lf 1135011022027194524) (lf 122610379350219)) (node (node (lf 84672462880915) (lf 17249067233) (lf 84672462880915) (lf 84672462880915)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (lf 918844288368394372) (lf 140202833862871)) (node (node (lf 7969714099905612644488) (lf 3244337) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187619) (lf 12175328519692063703115) (lf 1892455)) (node (node (lf 14966595743) (lf 13422362629) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 15101206729) (lf 130857655943338))) (node (node (node (lf 1286277) (lf 17249018089) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 100065759117336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672815) (lf 6241869853)) (node (node (lf 810733705035423876) (lf 3211529) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7315267629) (lf 128657222615126) (lf 7315267629) (lf 7315267629)) (lf 98531217821735768226848774) (lf 53332690051153)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (lf 252230719546621972) (lf 6241787981) (lf 130857454854342)) (node (node (lf 87046200935750735069642768) (lf 17046683653) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638710399027) (lf 6174687252) (lf 16980484269)))) (node (node (node (node (lf 1335431) (lf 17114718415) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 14630469639) (lf 11476967587) (lf 11476967587)) (lf 4094124085) (lf 999917878962077846)) (node (node (lf 1433735) (lf 141304224522429) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 136350717116456) (lf 128105521160359) (lf 128105521160359)) (lf 34088887451680) (lf 1135030266232520860)) (node (node (lf 118208171532435) (lf 3162391) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449485359) (lf 138554169589866) (lf 7449485359) (lf 7449485359)) (lf 468418346611163204) (lf 141302345474209)) (node (node (lf 6241624093) (lf 3309933) (lf 6241624093) (lf 6241624093)) (lf 105015642742935) (lf 7449747535) (lf 15638257833))) (node (node (node (lf 73735) (lf 17248936145) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 11274616849) (lf 99517413499043) (lf 99517413499043)) (lf 95509714816837451367415836) (lf 1117015867454455960)) (node (node (lf 1543675923) (lf 140203773386943) (lf 1543675923) (lf 1543675923)) (node (lf 58827026571307) (lf 117659958689846) (lf 58827026571307) (lf 58827026571307)) (lf 111063963566275) (lf 69825364451407)) (node (node (lf 252219172996677640) (lf 3227941) (lf 252219172996677640) (lf 252219172996677640)) (lf 16040583343) (lf 7969930299079227113608) (lf 7047241765)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 66524279136297) (lf 16040845519) (lf 61030076801067))) (node (node (node (lf 7379454313395251101828) (lf 1153052362329948336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 15435874321) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341791) (lf 122060556427466)) (node (node (lf 1946329107) (lf 1157564759124410592) (lf 1946329107) (lf 1946329107)) (node (lf 837765199746654370) (lf 139650460008506) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 122610245099727)) (node (node (lf 7969822190145161560200) (lf 3195187) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405331) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 12819095703) (lf 14630469637) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 680003) (lf 7315742765))) (node (node (node (lf 1679517) (lf 16712016057) (lf 1679517) (lf 1679517)) (node (lf 22542605918217) (lf 119856968712216) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866551) (lf 8389402717)) (node (node (lf 30238650343447) (lf 3178765) (lf 30238650343447) (lf 30238650343447)) (node (lf 3984766962290204688420) (lf 123159932829786) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 127007083520195) (lf 53332622934096)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (lf 12685058213) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 123705863938201) (lf 1105937) (lf 123705863938201) (lf 123705863938201)) (lf 2287666513556575436826) (lf 1761367) (lf 61030076833871)))) (node (node (node (node (lf 1597603) (lf 131407411994799) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 15435874311) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 123709622509721)) (node (node (lf 1695919) (lf 139104127525053) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 102266661453876) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 53332690034775)) (node (node (lf 7895918115861830975622) (lf 3326231) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243495) (lf 139654889193596) (lf 4228243495) (lf 4228243495)) (lf 468418346611146760) (lf 9445746397716005126304)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (lf 101167352037526) (lf 6375989319) (lf 16712016073))) (node (node (node (lf 1122439) (lf 15906709713) (lf 1122439) (lf 1122439)) (node (lf 810742502000967812) (lf 12214255633) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021037) (lf 52233044189211)) (node (node (lf 3422740499) (lf 1153061708313116862) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 128655075131446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5167947843) (lf 105784551419033653416149022)) (node (node (lf 101715094462601) (lf 3227943) (lf 101715094462601) (lf 101715094462601)) (lf 3288703017) (lf 8560262142083443753096) (lf 7315726405)) (node (node (lf 6375596059) (lf 11274616837) (lf 6375596059) (lf 6375596059)) (lf 8120639541) (lf 53331750395977) (lf 495454789460115498))) (node (node (node (lf 630789) (lf 811059) (lf 630789) (lf 630789)) (node (lf 127004935774371) (lf 16643981329) (lf 127004935774371) (lf 127004935774371)) (lf 8523341879) (lf 122060489179290)) (node (node (lf 3556974613) (lf 3219847) (lf 3556974613) (lf 3556974613)) (node (lf 1053944579064422562) (lf 126457259802696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 50031738740763) (lf 3178813) (lf 50031738740763) (lf 50031738740763)) (lf 1482805) (lf 129207314800843) (lf 495453140528414758)) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 5839151123) (lf 8389500973))) (node (node (node (lf 385041) (lf 1153058409375531192) (lf 385041) (lf 385041)) (node (lf 57727649128457) (lf 136349643374616) (lf 57727649128457) (lf 57727649128457)) (lf 140200551833759) (lf 8389369933)) (node (node (lf 47832447049751) (lf 3293453) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 53332488618016)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 15906480331) (lf 7047274569)) (node (node (lf 1008894837687255184) (lf 11274616839) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 270248416591036442) (lf 52232641372183) (lf 69826438291535))))) (node (node (node (node (node (lf 548883) (lf 16040943847) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 12214919222) (lf 6644080675) (lf 6644080675)) (lf 105015911211163) (lf 122610110881991)) (node (node (lf 385055) (lf 8389361724) (lf 385055) (lf 385055)) (node (lf 3837174995301750308872) (lf 102265856147496) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1144019320927797406) (lf 123709890977949)) (node (node (lf 87421443301523) (lf 3260687) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 141302345490649)) (node (node (lf 4093878299) (lf 3277151) (lf 4093878299) (lf 4093878299)) (lf 279253966913945638) (lf 15906480325) (lf 8121032777))) (node (node (node (lf 303109) (lf 9372022478413690945710) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 16644104312) (lf 29140078370853) (lf 29140078370853)) (lf 4094074925) (lf 123709622395033)) (node (node (lf 401425) (lf 8523726910) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 126455917625396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 69825498701911)) (node (node (lf 31337759301653) (lf 3178785) (lf 31337759301653) (lf 31337759301653)) (lf 12819243183) (lf 128107668906183) (lf 811075)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 31339772813353) (lf 14966989007) (lf 1925227))) (node (node (node (lf 40134926082057) (lf 17248886993) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 13422960712) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022429913260) (lf 423388948615217178)) (node (node (lf 10134659219) (lf 141304359002337) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 117660227125306) (lf 102815948431523) (lf 102815948431523)) (lf 598085) (lf 140202833862875)) (node (node (lf 101715631349897) (lf 3309867) (lf 101715631349897) (lf 101715631349897)) (lf 797232803100295312) (lf 58829979607107) (lf 57181181870116)) (node (node (lf 10805829787) (lf 12214902838) (lf 10805829787) (lf 10805829787)) (lf 8120639529) (lf 15101206735) (lf 130857723322538))) (node (node (node (lf 1286289) (lf 2072757) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 17046839422) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705591) (lf 53332555816989)) (node (node (lf 99516339626131) (lf 3326211) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234859) (lf 119861129461846) (lf 7315234859) (lf 7315234859)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 10404369013426366930962) (lf 3227975) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 33538661720085) (lf 5167996997) (lf 131407277777063)) (node (node (lf 2214830105) (lf 16644087928) (lf 2214830105) (lf 2214830105)) (lf 1116994424628641944) (lf 5570600981) (lf 139104127639757)))) (node (node (node (node (lf 1335429) (lf 17114718439) (lf 1335429) (lf 1335429)) (node (lf 6644129827) (lf 13422878792) (lf 6644129827) (lf 6644129827)) (lf 103366643761306) (lf 122060287959238)) (node (node (lf 1433745) (lf 17249050845) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 123156577386536) (lf 101716705222823) (lf 101716705222823)) (lf 4094107681) (lf 139103322218653)) (node (node (lf 118208171548823) (lf 3195157) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719403) (lf 138553901154406) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 141302345474265)) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (lf 105015777091751) (lf 5436465227) (lf 13282196222757367775272))) (node (node (node (lf 1351813) (lf 17248936169) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8389107741) (lf 1117015867454570648)) (node (node (lf 1450129) (lf 141304358887647) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 52232909938767)) (node (node (lf 252219172996694036) (lf 3326241) (lf 252219172996694036) (lf 252219172996694036)) (lf 16040452267) (lf 128106595131529) (lf 6913024035)) (node (node (lf 1302559) (lf 1106053) (lf 1302559) (lf 1302559)) (lf 3825655833) (lf 16040714443) (lf 59930565173323))) (node (node (node (lf 110512261243017) (lf 1153052362330144976) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540137507) (lf 14630920282) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 122610379350171)) (node (node (lf 1220629) (lf 17249050873) (lf 1220629) (lf 1220629)) (node (lf 129204361715875) (lf 128655343566906) (lf 129204361715875) (lf 129204361715875)) (lf 109964384813188) (lf 123710025162911)) (node (node (lf 7969822190145161576596) (lf 3260721) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187603) (lf 120410416455883) (lf 61029942616135)) (node (node (lf 10671579287) (lf 13422862408) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 8265082710607389065360) (lf 1941613))) (node (node (node (lf 1417349) (lf 17249018073) (lf 1417349) (lf 1417349)) (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672799) (lf 68725718605901)) (node (node (lf 1237015) (lf 3227913) (lf 1237015) (lf 1237015)) (node (lf 4094009381) (lf 136353804124246) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768159698950) (lf 53332690051105)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (lf 270245118056103956) (lf 7315529805) (lf 130857454854310)) (node (node (lf 88521357631641) (lf 17046741118) (lf 88521357631641) (lf 88521357631641)) (lf 33539064487979) (lf 5503483924) (lf 1135037413930401964)))) (node (node (node (node (lf 1597575) (lf 17114718383) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (lf 4094124077) (lf 122060220711062)) (node (node (lf 1695879) (lf 16980484317) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 138549740404776) (lf 101716705222821) (lf 101716705222821)) (lf 34088887386144) (lf 1135028616763637916)) (node (node (lf 118209782145171) (lf 3211543) (lf 118209782145171) (lf 118209782145171)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (lf 360328107062231048) (lf 9445746397716005191888)) (node (node (lf 3394471143134332141588) (lf 3342701) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 855785096552431766) (lf 5302214727) (lf 136904835915977))) (node (node (node (lf 188423) (lf 17248936113) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 11275477032) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 1794139)) (node (node (lf 1812111379) (lf 140754603065566) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 119858981978166) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 69825364451359)) (node (node (lf 119307280507029) (lf 3309861) (lf 119307280507029) (lf 119307280507029)) (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 7315677253)) (node (node (lf 6375612447) (lf 1187973) (lf 6375612447) (lf 6375612447)) (lf 66524279136281) (lf 8781650092566125297862) (lf 495455339820105802))) (node (node (node (lf 237585) (lf 1153052362061512880) (lf 237585) (lf 237585)) (node (lf 88859811120685952352403462) (lf 15436226662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8523341883) (lf 999920078253801626)) (node (node (lf 3556941843) (lf 3162371) (lf 3556941843) (lf 3556941843)) (node (lf 1053937981860438178) (lf 117661166649416) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 1269787) (lf 3227955) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 129207314784459) (lf 56631493189671)) (node (node (lf 14966579351) (lf 14630821978) (lf 14966579351) (lf 14966579351)) (lf 136901614297241) (lf 679955) (lf 68726792478797))) (node (node (node (lf 1679533) (lf 16711884985) (lf 1679533) (lf 1679533)) (node (lf 26940786663433) (lf 123155503644696) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866543) (lf 6510321693)) (node (node (lf 47830836387863) (lf 3195149) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 53332622934048)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (lf 12685058197) (lf 14027432139) (lf 130857387475110)) (node (node (lf 725166411895472272) (lf 1187975) (lf 725166411895472272) (lf 725166411895472272)) (lf 279256166205636650) (lf 52232641470535) (lf 61030076833839)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485263) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751766563) (lf 15436144742) (lf 2751766563) (lf 2751766563)) (lf 33539064504349) (lf 136903762043081)) (node (node (lf 927837191354318982) (lf 1153060608667254972) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447385737) (lf 109963242962996) (lf 128104447385737) (lf 128104447385737)) (lf 4765294659) (lf 53332690034767)) (node (node (lf 7896026205551422750854) (lf 3162395) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7449468967) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 14832345243) (lf 3309935) (lf 14832345243) (lf 14832345243)) (lf 855785096552431766) (lf 7449731143) (lf 16712016041))) (node (node (node (lf 1237127) (lf 15906709681) (lf 1237127) (lf 1237127)) (node (lf 810742502202318980) (lf 12215001142) (lf 810742502202318980) (lf 810742502202318980)) (lf 139100906021021) (lf 51133398278171)) (node (node (lf 5570224147) (lf 1153061708313116862) (lf 5570224147) (lf 5570224147)) (node (lf 10994736874783114616866) (lf 136351656640566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167947843) (lf 105785658228184424664121374)) (node (node (lf 119309428007063) (lf 3309863) (lf 119309428007063) (lf 119309428007063)) (lf 11215841098488869093392) (lf 1663051) (lf 7315726373)) (node (node (lf 4228112407) (lf 11275378728) (lf 4228112407) (lf 4228112407)) (lf 31339638497305) (lf 12396576851988690042896) (lf 131407546245323))) (node (node (node (lf 368669) (lf 679987) (lf 368669) (lf 368669)) (node (lf 100617059377319) (lf 16644186232) (lf 100617059377319) (lf 100617059377319)) (lf 8523341871) (lf 1810525)) (node (node (lf 3557007381) (lf 3227907) (lf 3557007381) (lf 3557007381)) (node (lf 1417261) (lf 128656283091016) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 50031738707987) (lf 3277117) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834789) (lf 129207314768067) (lf 468430992672604198)) (node (node (lf 2214846493) (lf 15436128358) (lf 2214846493) (lf 2214846493)) (lf 136901614182553) (lf 6107586627) (lf 13429788191944845393964))) (node (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 2066251531580122365960) (lf 138548666662936) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 860289795624386718) (lf 8389369885)) (node (node (lf 84022336846697872777953286) (lf 3326221) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 123710025212121)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680295) (lf 14027432133) (lf 7047274537)) (node (node (lf 1335331) (lf 11275395112) (lf 1335331) (lf 1335331)) (lf 279255615845777434) (lf 51682885648454) (lf 69826438291503))))) (node (node (node (node (node (lf 548899) (lf 17114718443) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 12482723847) (lf 2886000675) (lf 2886000675)) (lf 104466222637226) (lf 122610110881943)) (node (node (lf 647199) (lf 68726725247036) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 109962437656616) (lf 97318121824421) (lf 97318121824421)) (lf 4228358193) (lf 139103053766861)) (node (node (lf 100615582834835) (lf 3293455) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906349229) (lf 139653010145376) (lf 15906349229) (lf 15906349229)) (lf 8486466154191170060422) (lf 123710025179297)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (lf 279253966913945622) (lf 15906611405) (lf 8121032745))) (node (node (node (lf 565253) (lf 16040960233) (lf 565253) (lf 565253)) (node (lf 3020234789) (lf 16912449543) (lf 3020234789) (lf 3020234789)) (lf 4094074909) (lf 136904298930329)) (node (node (lf 663569) (lf 8523595838) (lf 663569) (lf 663569)) (node (lf 8560081976655523119240) (lf 128654940913716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 53332690001951)) (node (node (lf 18143619768329) (lf 3211553) (lf 18143619768329) (lf 18143619768329)) (lf 16040468655) (lf 119310502125705) (lf 811043)) (node (node (lf 14832345237) (lf 57349) (lf 14832345237) (lf 14832345237)) (lf 31339772813337) (lf 16040730831) (lf 61030211084387))) (node (node (node (lf 79790579942186610048679940) (lf 17248886961) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 14362001425) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022429913244) (lf 414381199000682522)) (node (node (lf 10403094675) (lf 17249067257) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 119859250413626) (lf 129204227498147) (lf 129204227498147)) (lf 630853) (lf 123710025195679)) (node (node (lf 119309428072601) (lf 3178801) (lf 119309428072601) (lf 119309428072601)) (lf 3691421747) (lf 12175256455500821782594) (lf 59380205125668)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 8120639513) (lf 14027432137) (lf 1071986469458493610))) (node (node (node (lf 1417361) (lf 16913465524) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 92369177608216) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705583) (lf 6241869901)) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703013) (lf 123159664394326) (lf 3288703013) (lf 3288703013)) (lf 98530627489893313900199942) (lf 9371950412022486253726)) (node (node (lf 87421711769747) (lf 3260743) (lf 87421711769747) (lf 87421711769747)) (lf 270246767524986916) (lf 7315497035) (lf 128108608413863)) (node (node (lf 6509830173) (lf 16912449541) (lf 6509830173) (lf 6509830173)) (lf 1116994424494424216) (lf 6241689621) (lf 139104127639725)))) (node (node (node (node (lf 1597573) (lf 16040911055) (lf 1597573) (lf 1597573)) (node (lf 3615787041520735256611) (lf 14362001415) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 104466155389082) (lf 122060287959190)) (node (node (lf 1695889) (lf 17249050813) (lf 1695889) (lf 1695889)) (node (lf 97318121824393) (lf 126455112319016) (lf 97318121824393) (lf 97318121824393)) (lf 4094042145) (lf 1135030266232520908)) (node (node (lf 118209782161559) (lf 3227925) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 123709890961569)) (node (node (lf 4093878293) (lf 3195245) (lf 4093878293) (lf 4093878293)) (lf 105015777091735) (lf 5436465223) (lf 16712016103))) (node (node (node (lf 1613957) (lf 16040927441) (lf 1613957) (lf 1613957)) (node (lf 95119098552483) (lf 10200743953) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810925) (lf 1117012018962432152)) (node (node (lf 1712273) (lf 141304358887615) (lf 1712273) (lf 1712273)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 69825364451415)) (node (node (lf 252215324504653832) (lf 3178789) (lf 252215324504653832) (lf 252215324504653832)) (lf 12819226791) (lf 128107668971721) (lf 7181459523)) (node (node (lf 2214846491) (lf 139269) (lf 2214846491) (lf 2214846491)) (lf 8120639543) (lf 14966972615) (lf 59930565173291))) (node (node (node (lf 6198790635083801870468) (lf 1153052362330144944) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 15033171985) (lf 56628540203047) (lf 56628540203047)) (lf 4228341815) (lf 121510733373595)) (node (node (lf 29138736029715) (lf 17249050849) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167055019) (lf 136351925076026) (lf 129205167055019) (lf 129205167055019)) (lf 112163408068740) (lf 140202833862863)) (node (node (lf 7969822186296669536392) (lf 3309873) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959873587) (lf 129206509478091) (lf 61029942616103)) (node (node (lf 12819095707) (lf 14362001413) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 712787) (lf 8389501035))) (node (node (node (lf 1679493) (lf 17249018041) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 68725718605853)) (node (node (lf 30238247673875) (lf 3260681) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315234853) (lf 138552827412566) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 53332689952801)) (node (node (lf 120407060603027) (lf 3244363) (lf 120407060603027) (lf 120407060603027)) (lf 270246767524872212) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 123705863954589) (lf 139271) (lf 123705863954589) (lf 123705863954589)) (lf 33539064487963) (lf 50583038361620) (lf 1957999)))) (node (node (node (node (lf 1335443) (lf 140203773485287) (lf 1335443) (lf 1335443)) (node (lf 93469629776035) (lf 15033171975) (lf 93469629776035) (lf 93469629776035)) (lf 4094124061) (lf 123709622509769)) (node (node (lf 1433759) (lf 16980484285) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 139649252048936) (lf 97318121808009) (lf 97318121808009)) (lf 34088618950688) (lf 1135030266232406172)) (node (node (lf 118209782210711) (lf 3227927) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243499) (lf 138555109113976) (lf 4228243499) (lf 4228243499)) (lf 468414498119122952) (lf 8302034753247350751392)) (node (node (lf 10805813403) (lf 3162479) (lf 10805813403) (lf 10805813403)) (lf 104465954168998) (lf 6375989323) (lf 136904835915945))) (node (node (node (lf 319495) (lf 16040730801) (lf 319495) (lf 319495)) (node (lf 774711505958748292) (lf 12080021521) (lf 774711505958748292) (lf 774711505958748292)) (lf 103916399665309) (lf 52233044189267)) (node (node (lf 3422724115) (lf 140754603065534) (lf 3422724115) (lf 3422724115)) (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (lf 4899512387) (lf 69825364418639)) (node (node (lf 101715631349911) (lf 3162407) (lf 101715631349911) (lf 101715631349911)) (lf 1450033) (lf 8560262138234951729288) (lf 7315677221)) (node (node (lf 2080595991) (lf 10200743941) (lf 2080595991) (lf 2080595991)) (lf 3825639465) (lf 1712209) (lf 495455339820105770))) (node (node (node (lf 368657) (lf 1153051262549885104) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 15704342545) (lf 96218610196643) (lf 96218610196643)) (lf 4228309039) (lf 122060556427418)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064430763) (lf 119860189937736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 32437539397651) (lf 3277107) (lf 32437539397651) (lf 32437539397651)) (lf 3959840787) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 14966841503) (lf 15033171973) (lf 14966841503) (lf 14966841503)) (lf 101716973658265) (lf 6107619411) (lf 68726792478765))) (node (node (node (lf 918828892453732484) (lf 141303956185305) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128487) (lf 126454038577176) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866527) (lf 68725987057741)) (node (node (lf 47832447000599) (lf 3244301) (lf 47832447000599) (lf 47832447000599)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 436900847076114464)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (lf 12148056213) (lf 13758980293) (lf 1908841)) (node (node (lf 1008894837821505680) (lf 10200743943) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 279256166205636634) (lf 52232641470487) (lf 69826438324303)))) (node (node (node (node (lf 1089541) (lf 140203773485231) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 15704342535) (lf 29140078338083) (lf 29140078338083)) (lf 68723570860085) (lf 119311441666201)) (node (node (lf 1187857) (lf 2089087) (lf 1187857) (lf 1187857)) (node (lf 101716705222793) (lf 117659824472116) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 69825498701915)) (node (node (lf 1253401) (lf 3195163) (lf 1253401) (lf 1253401)) (lf 7449600047) (lf 119311039013063) (lf 9445746396616225063072)) (node (node (lf 10805813397) (lf 3342703) (lf 10805813397) (lf 10805813397)) (lf 104465886920854) (lf 7449862223) (lf 15638012073))) (node (node (node (lf 1368199) (lf 17248919761) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 12482723857) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 52232909905947)) (node (node (lf 3422773267) (lf 140203706269886) (lf 3422773267) (lf 3422773267)) (node (lf 10994736881380318609451) (lf 138550679928886) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 565315) (lf 105785658223678075989245982)) (node (node (lf 119307817394325) (lf 3162411) (lf 119307817394325) (lf 119307817394325)) (lf 11879702701) (lf 58829979623499) (lf 7315431461)) (node (node (lf 6375596055) (lf 12080021509) (lf 6375596055) (lf 6375596055)) (lf 66524279119913) (lf 12396644407632502292496) (lf 130307900137643))) (node (node (node (lf 630813) (lf 6577340466) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 16912449553) (lf 127005338443943) (lf 127005338443943)) (lf 8523341855) (lf 6510321755)) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703019) (lf 136352864600136) (lf 3288703019) (lf 3288703019)) (lf 47834057990211) (lf 140202699579551)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661834773) (lf 981897982156300482) (lf 495453140528185382)) (node (node (lf 2214846489) (lf 15704342533) (lf 2214846489) (lf 2214846489)) (lf 833265998702641304) (lf 6107586579) (lf 16980484331))) (node (node (node (lf 253959) (lf 68726792364093) (lf 253959) (lf 253959)) (node (lf 3837174995301750325284) (lf 139648178307096) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1144019321196298414) (lf 105181121531399715726917660)) (node (node (lf 84023517438318590189256710) (lf 3162383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685025453) (lf 126458870415456) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 123710025212113)) (node (node (lf 1286173) (lf 3162463) (lf 1286173) (lf 1286173)) (lf 34638307680279) (lf 14832771277) (lf 66527500755017)) (node (node (lf 2617548835) (lf 12080021511) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 51682885648406) (lf 13503516619794991923246))))))
set_option maxRecDepth 524288 in
private def p2457643 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x268c4b54447895e15dc2674445888e01c42224c8984c20aaa643c81104ca1db262bc50118ad32162c380770d1a1fb2641c4ff19021dac30a8811101e045c04e4c81803613fc3b58771102209aa63fcc7f15b2186456a4c7f8c3a188c5734c7d8b06133a63dc81110a931e605580af1492294430c871c98ef019c03480af0fda215a63ac045026531ce6398adb0f122a3a639c77b0efa2a1a638c65b0ca61854064868902f531be307851f0c292d663448b5898db16b42d08854917b205445e4c6b8c4a1c72634c4f70ed5319e2e5871e98cb13e43084c638f221db2630c699187d317e12f82ab064e1db262ec5cb0a712f761d48bdc98b3215c193884c97b7095c154405b97b6016c62c83c5137531665ed805b18b20eec4df4c5b84b20e6a62ccc4517b6016c00089b701da316430f89cb0f0a0ebc4e18bcb04c22f5262ccbdb01da316c30889cb09a631643c289ca98b7016c1d08001136e03b4026814f01c6184402d8bdb01da26a400f84f1003a316c1d789c298b709645e54c59804e008428b4c0d8d9213d4309405b981a016c4df4c57901e1daa62ac7930ed9314e11f877498a31a6c37a4c1189a61dd2606cc1110ca279c6228001136e186c6064c4f901a1db2626c7cf13bd312e1898496982321944f38c4501da30446064c4988b62292623c23f0ed9306e11f839a981b2f944eb4bdb97b6278c60683a10746270c6228001136e03b44d889a90c42306a5edc9e317b631165fa89ce983b201c5c44bdb90c626fc00089b701da00940118621188a30745ed4c45800226dc43189bf004a008c1ea8bda98871a9461f4c4188522f0a61fc45b114d2f565e389da974313743ac400197ea000202dc02500460dac42e8bd4800300045d089e3078e273c07680270046008409981db03d2275c2f88c11174e197430b89d313961b0462140019742278c1e38023004200044f5813303d2232c4eb40019742278c1e38c3f139e03b402d89af004e008c0108001134e04cc0d881e90206275c48988d712e6304430b87051396185426985150b7e30562c88c14987f03b45d089e301e6310461f497f934625fa61fc3b5139e009c01180210266076c0f489d7187e27ac3658c110c2e17c44e5865d1887185438d84d30b6e145261fc02100460ed409981e917aa21745d38c3e97cb009c0118be498832e8407989e3076a009c0118021026607a44eb85ed174e217461f88cb13d530fe4d789a708b6229445383850b3e1aec18e89099312239e04488e7121130de20f83f697432fd45d04be782f2196a5d0c9cf01da30dc5f383a1183a2e844e14c37939e30dc5f3c61917ce275a5edcbdb138530de0768c37139d30f62088408986f30dc60889d6987721bc1cc4c398ff6228a61bc023004207a40994c3582f2103a619c699114d2e861d38ba096731fa459c4c318e42217a617c7210eb130b6390875c985709843b64c2988e61022613c6a5114d309636e8c23904222d2610c4f90ed5307e3fe88a4983b26c44d48c1b8c1e18441cd839903ae16bc60cc32f0139305e35486f9182b164c4514c138c2e183a608cba713a6303e360860e981b26fc43189e298171fc43b0491d93462472604c1d70909301e30c860e980b229c2cf88a498071b2c45c4c01811205844808bff934a247a5fec5fd17f716744514bf98d5e229a5fbc43908112fd6013802317dd2fce2e2885297e31b3c5be4bef8b9e17b25f6c41911092fae3698be98ab6196a5f3c027004621844f38be58ce617c25f1c80d116d2f8627f861497bf09841cd4bdd804a008c5edc34706d52f6634f88a697af1b5c30a4bd5804e008c2f64bd388260fd25e8c3d307352f3e2ae865a872b0f2c1ca4bcd901a22d25e5c3cb07352f265dc89be978f1c8401380250e892f1636a86149787198c4424bc189b61d625dfc44d073d2ef64d0893a97771e44406877297730094011836a976f21742f64bb589ca17f45d9c59f0eb12ec626985fc975f13e43b84965934225925d6c72910bd2eae2eb86ad09ca17f25d4c4d30eb12e9e0138023174b17442f64ba3901a21525d0c863137d2e7e1e7839a973b248c4a1c99b12852e6e1a383a506d52e662628744972f1c843a14b958ba2217a5c9c30d05752e2e2d88b8a97230b443e54b8f900a1f2a5c6c7230f9e1ed25c5c33301392e2646388b4970f1574168801c970b1c8c3dd4b838b5a194a5c0c2c108152dfe46188b896fb230c5bdc81311692de607d80f916e92dde53a80db15452dd6126824f16532ca40044b7388ee1b7c45f4b71918622d25b7c8c3116d2db620481d70cad2dae0bc865696d312fc3a04b6781ee0e1a5b2c4c50bd12d8e124838496c3161c3e14b5f8fbe1f0a5aec8c3100e22da5adc8d900112cee004822b16752d66343807696af11d42074b558f8a1f2c183857b00ed2d4e3ef87c496a30cbc10b4b4f900e1f125a6c219042d2d2e03181eb11ea26944934b4992022d1e03188db11e92d1646b80d5168723540044b418aba1f2259fc0dd167b002459dc06311aa268c47947e78fce23fa59cc7eb00ed1f9e4d189728fcb1f9c3f28076966f156c59ac6d90ca52cce23288a4966310a44414b2f89f21832596c4c515b12cae2ab84b29653022446c89a512012c9e4808088964b12bc3e14b23821e1842590c4f904c21dc258fc3c515052c761d783bb1531) (ReplayFast.packedGroup 6 0x1bf634c865d011e022c37e8a650dca1b9c341864d14c2229c442844d08aa1044693c40914811bf603480650dfa1a5c36286948dfb1bf469388df111a346a698c5cf1941348605780a9011e27d403489b50a16133c29a46fd9492197405580a90dfa348468880cd029634be51880db1a5b219451c4d2b815602a41d083c702a228c2694c77710aa20343bc8a549a4f292469086990cba294405580a91a4a28c40a580cd1a2134960f486f49a431a646904d2390c62972690c0ed1492347e2e785fe9a3b03dc2ff4d1b815e02b440387df10a534662e785e89a2f1fbc3ac4d15815a02a41e98c889a27134c29a4d118b9e17aa0f0c1e10df1343e5d08a54996f02b405483a1076a32da686c2670ee9342e13387709a13158432d4d078ac21962682c7f10eb1340e35288a29a030d3c1c34cff815a02a41e982ac99fb1fc43ad4cfb89861d0267cc4b909aa145a67bc5d9168533d63b2839e99e71f3c4414cf184921d72677c67519db174c2ea8b3c99d71c8c3e884c70e8133a613c813299cf174c6724c9d815e02b464e4ce593e226c404f80d101b22cf2671c34f10bd33863f7876a81af079406b812c99bf002449c8b5b934a236246dc8db097e2d6a66ec1e716932d240444cdb89a6180266cc0f70c01335e05780ad00d2019c4068ba30fda214266ac2ed05ce1262667c347070d33363dd87b70ace151a665c7f1189133260f18459092d2fbe06d8bee992307a437c493b8826124a46fca59192221844328a5d147233246658a5511be2994666893b146933363bc8723015e02b4045806504522e5c3e688c310a622743f7875b047e092451e8cbf148211cc20488b9073e0324326817c997f0eec1a4841306cd24ee46f8a651922218452e8a590e4602bc056893b0fde230c42988550f9a1e7c65f493b9276237c5328c9110ca218452e8cc9199629543bc8a590e4602b4054875b0eb208fc2698ccf04320a9c1518cd519b2333466b4cd9815a08fc0548a59192233246658a5510c229743bc84d3199e086415386151492137466bc79f1489335609e838f07c5333e39180af01521d145cc84b5148a1e7c29a493b91be2994648886114ba33246658a550ef2296439180af015a02a449d875b0eb208fc4618ccf054e215c10c8cd38f9a2e5a667c79f1186291466688b892771fbc5b748df992221944308a5d1992332c52a877914b21c8c4f8809f011a019c3f8875b0eb2228c452823f0636166c0e0844d08b611540448a3d1482240c1cf8397080e237c09e82d512760f9c0fe826f04a1332e4308a5d14b2332c3bb87850f0e291451a8ba314ca1c8c05780ad199e222c467885114a21fbc45188a50d4a116c5248b211479333e05780ad10ae21543e687ef0f6e2294157844d08aa33425d1c0af015a230c5d14ccb90ca28e44308a5d0776296405680a9199e08641148ccb146a334c3c982a699a70234033823f04b6098416a8a3d070a11342278cd1880e2902667c723015e02b40548b990e861d1452287cd096a330442b85351186233c26984f914ca294452485cf0d4a17f2664cc9110ca28e452c8723015e02b444788971992330442b4ccb868e28f442e80ad015208641148361146a17b413082a7098a1e645224cc99922223c44b8cc9015e02b4047808d104a214a664cc9110c229744328a390776104403380650886223c44b8cc514b227c44d8809f199611cc51e83471991332e6658a551922218452e886514720eec208888f112e331452c8723015e02b445c88b70fde1d6c3ac8857047e3334522879f146a08a4124836f147a036c1cb839f027a28c2666c4c509ba292436a86cb149a29442e8865f0bd1332e64888651472223c03380650886332c1a38a3d08e62f8a665cc9110c229744328a390776104403380650886223c44c8a590e46023c0348367172a08a45268a3517c6100432b865911661b1436a85610c5612c43cc876a99931c8c42f836906ce17542e985e501ba088c11580090e8223543e888d7198f23cc0314cc5815e02b43bb885699871a6438d4cc18eee1e443c98a45146a08a45cc4cbf9962291265ec723015e02b43e68857101a1ddc3ac8a54997710444424cb9883e221265bc2ab04c228f265ac5cf193d32465308a590f9e3244659ca51194b19cc4404c9194c22964652886d14ba32445248617148a1c8c3e78cb18f0a323a657c8cb14c932466578777194a1c146488a5914c202bc056806900ce1fb4465885114ca1fbc5c688a30a7a1abc3298a4c995f32943828c9114b229844d8809f0b9e1c8c3e787410e86217c4408883098e0bb410186690cfa2934031865311e614f446b8b8d0f7224fc1f68cad86320aea655c34d168532a625a8534994f1fbc4514b4391ae2d0a652cc91015e02ac38d869914b22984056806900ce326c3348a4d0d8a299445187ef0fda214a651ca55194313742fe4c9b8f9e2202648ca5914c227c44d8809f00d2019432e86970e1a324452e8c95148a185c3128a491462173c64d87230f9e17a42f584c7097e0364068885f0e86221c10182ed1679327e06d85ea993b1f3442b4c9b8eee31de0568c76992b1e1464a8a58993310a44424c9781b60da264ac72319271f3c6474c91815a2184438886d18ed323e2628740991b02243ff8907130e2672645c2b50572190c320815902ba151429f8b3c92d7)) (q (ReplayFast.packedGroup 6 0x352c315862d0b9e02bc05485e9096a131c29a85eb0562299446ac8c31b0d0ac627184e5023e1a942ff86f30dea02cc0f181e70a1a1c844f8809f13621e7c2de8a3512e625d44d189a511aa23fc47a890d0012022403180df0486088c1a582b1041d361e68d88de9adf0d241b34d4b9a96299439087790e96173c2f989f1015e02a404f808b00ca27d44d8808f0bd212d426284bf19ce29142998bb50eba1804285823f01da2de400c84b1147a196c0bd8d6588e60e7a6a5c5cf0d4a17a425a85fd19cf02bc05484d309ba359264ac3770dfa0194034865d10c21a5c4688863147202bc055871d0c4e32d45184c79900a1daa5c3c81711690dde1bb8a5d10c22e1a5cdc22917352e1e1bb8a5d0dfa363437488d118f11d8e390877d1aa10dde524876314c2352c1bb806500d21a5c64a865d1102221417887cd0d221bf44da89f50e1a183c3068115021e2fb45188a41170e13fc27c801d148a07f426287d90bd2339c2f84b8789a629543bc8a550e4229944da89f51ade1d643f88a590f862e1c3e24d6f94aa1fbc6174d4b992a299453086910dfa02bc05680ab011a01944da89f5011e01a432e8881110a1f346a5841110a6215c52a88250fde1ddc452844d17da349c520864f02f2101c168801d0d2e1c8438e87590c2e134c26884b286ef32545328a610cba28f41bb80af015a22043e688530fde31226a5c0af015a1f3442988050f9e29621bbca3d192a299437e806500d219741d783770d2e1c34307860d01da13e422d8a45070e21745b24377947a3254532845b06ed34de0c586f499531ca43f88d3e86ef0ddc07686fd00ca01a4307870d0d2d0dde64a8a6110d21bf4046808b0cba1214469870d0c1e28f41d78bed1482221464c8411147235bc1c58a55015a02ac054823f049228d41eb82a306ee054a3b1ca4919521d8a629c7ef18a51d8e64a8a65147a1bf43b1861501da361c4328a39198b0d1c1d483868ec7325453284d30ec63312654ca490dfa32a430a860f1a6e223405780ad112a237c40288529a6f134c64a8a65198b29544468d7d1a6e1ddc6174ca9949232545328ca909a61d8c52a888d112a35f46628c2e8ec702bc056888d112a214c3b188569953292408786910d0621a437e860d0c6632a43c8891f1a9532a65248c9519521ddc4468d369953292452a8d95021e21a434886830dfa1834319865d1952364a6cacc9514ca22346be4ca9815e02a442c8d57195217a26c9ca49192a29946ac8a550eb608fc08788690d221a0c37e860d0c6632541cb888d10ca34dc3cf83e69ab311344524c958dfa32544618d1b1a5235fc45a8a550fde35643ac84d31b23237c3064d8f81da185264aca611b1a1bf405780ab11961c7445a8617100e32545224d8d80ca01a434b4d8b803203246844d899462043c51e4d8788b628f26c2c01909fe046430a4d179a2e1f0a6c1c7ef0f8935be04589f50232032420447b183d21bea348c6fd015e02ac03280690f621a446b786949b0308a41b54d7f91862f326bec0af015a1fbc3f888530fbe296269bc0af015a02340478d4b1a6e215a6bdc0af015a1f343e78851100a29626bcc25b0ed935de3f788a49aeb232c38e4d7391a22972693c44d08aa349a6b7c8cf0e391ec6526865d1ade1ec45248617148a35c62e88b649ad31154452491f900a237a3d8c7b114ba01a403288610d291ec65268d6f0e1a1bf403280690cba1ec435786ad0d62299448f86949a5f1c8c3a14d0f87061d7a48fc91f1169328e1c38b790709247e6518625148a35a448f490392060222651c7ef10d2175c2f989f1015e02a404f89b1146218bc694880d1ab2295468885e9172a1d643ad80d1096a12742698209001214d446e879f134228d448182470111247e3f7880d1ab2343a480c4dd0c011ec652685d713e2027c32e8ca314ca190432188a3114e17f42ff831f0b3a06f425280b9011224044d2891f12da34442f481830aca057c2a483f10f62217a651cd6f149a175c38686fd0cba35c46888d2f0c4a328c5224d7180ca01a434a47318e62217a6b7c06500d21a42651cca3116935b63ef88de994720346514d6b8bae1a6c68e4d29815e02b46944cb7879232dc51a4d698eee1dfc5d18a549acf00640bc8d089acb14cc5224d6381da0e1a6b0c7c10ac1357e07685fe9abb11cc45b4d5b94b2201c4294d59901a201c52a872914b1355e3c8872114a933c63908cf09aab11344534d538f9a22026a7c0ab0152043c1ea81509a671ca43ac48f3868e0d9a46bc4890de9226e1148b968dfb01a403286fd11361b2c36a8690913734cc34c806900ca299444d8a510d22192c46b88f31a9d354611487449a9f02b405787df1a9b329c42948f391e61f7c41687c291e7329c6a548d794b2299432e89f11362027c45188a70fde0c7c3fb87f114aa352452e86f50366022447f88d711e6352c3bb8791148a1c8c67584c5173232c42f882ef0312018a6a5c0af015a215444888509a9302bc05688cd1a8f1e3c42a4d458f9a1d026a1c0af015213e43ca861d0a71350606d836a9a7f09243ad4d3d868e217a69dc22906cd226e44d8a649a7320143e14d378fbe209244dc6fd0d8229342e887011a661a6432e80af015a190c45188a702aa1fbc22684551482102444d88529a6b043c0a84bf797ee2902699c6fd00d2019434b86c10d29) (ReplayFast.packedGroup 6 0x259e4d98966807700a401d4031935600c24afc01f12bd26b60168df680a700a4029404f8052013a028c02900a101260508048808f0284023404b8142012a024c0330091011e0198046809700cc025409d935a027200ac0150139004e009809c8023004404e401d94220072500ca05003927f6514801c93f3286400e49f5944a00724f9ca2d003926a6510801c934b283400e49a3940200724d0c9f90039266e50e801c931f27f400e4987941200724bcca15003925b64fa801c92cf27cc00e409381260072048c09100390106020801c807f00fc00e403b80760072018c0310039257e4d4801c812b025400e403d807a0072031c95f00c500264af8008925b257c496491b92be246a478c95f11e102264c3808891c7261c47148f9933623e2472c99b11c923864cd88e092b3266c4b3494d93362532477c99b11dd24164d0890491bb268446e4933934224ca48bc9a1122d243e4d0890e91db26844764951934a25424abc9a5131d25564d2897892a726944b64941934a2502498c9a5126124364d2890c920f268c483493f934624fa49bc9a3126d244e4d1891286b3255c1ac495192a60d62483c95106b124164aa835891fb25641ac4089920e022247cc9050111018e47e806291ef23dc03148e591f2018a004c8e50011238e471800891c3238400448dd91ba0022728c3b51ca139663918b94997b1fbc65e4da98ef636a2641c0151905320600a8c8096eb00dc5ba4dbb808236ea6c2c0151b09395e3908dae81af0ee406b4c0b8e52302a3d0c3dd0f4136e60208db89bdb0f746f6489b8efa226a72ac8c31a5103fe01a80fe867b029419e41eb814607aa116c0250459040e01a810281fb00d407e4101806a0402129c03704a5094601b825084ab00dc12a44e78072139a276c03909d913ae01c84ea89d300e4274404980420122023c021008d16fe05385be8b7b029c2de404b8042012a06fc02301bd37de17b8df69b5702bc6d54d4f8c42353a68dc8c31a3534563cb8d1498fb00bc63e450b8082142a281c0410a05141e02085068a130104284450580821412266c02f0999014e01d80528b9b02bc2e640e9805603a21a2c0ad068907d605581f483f302ac0fc404f8076013a0fdc0ab03f5014601d805097270b7c5c94b8b80822e2a08cc03d0231046e01e811a84d700fc135411d807a0472075c02b01d508f6016823c83ef02ac0fb426d807e09b2267c02f099d132e01784ca89a300bc268423b805a08ea11bc02d046d08e601682389bf300ac6fc4d4b8aee352a223c02f088d394e30c860c9ca303dc1c58387047e217466dccdb0ee5393e118823505a9393642d8351045a1d0a725c1e90772124a724c1a90d2e391e03a844a9c8b156c3294e438a021dd2720c4dd1c1938fe2ad87c29c7b213c2d388569c77156c40c87c29c73013429c4e378ab616d271ac3a716cd38ce27c86170a6138c627c86149c5f11ac4524e2d809a054a715c7bf0cb138a60bb84089c4f0a1c3b64e2585820cd2711c1d1081138863f087e300ed387e164840691ff23fc0444e1d8a9e1f0a70dc2fb05a9386636288b89b9713746e54d3389ba34ca70bc7230ffd385633c84311109384e18f831d070938462368e0f8d56229a47dc063130e23ea706c6af1c17175c2fe4e0990b21d022c0c84f0b022152703c4d30c192d6e5ad80089c0b19743294e0389a6228c34c86149c0303b426986129bff0c4418783849bfb0b3c2034dfb8822101a3d0c7a10c5221ea6fcc0c7033203a26fbc213047537d602681489be708542034df185aa101a6f7c4d30ed537b6026862902a137ae026853a9bd31fbc45f4de7849a1cb43ad4de58f42187443d4de38fe2228a6f0c5bd0fcf1f9c0444ddf8d3e228a6eec2d1080d376e34c88a29bb31b5445f4dd589a637526ebc1970811372e6e587589bab16dc2994dd38822220a6e8c7df10cd373e33188809b9b15642594dcb90b218026e4c40f080e066c5aa4961934625826e3c261072d37161a7846507ed1206133839e88ff120404b847e9b8713743014dc181ee180a69bc6791a6e22126dfc46d1b7b1ae44534dbb8a06168c2d888509b7311c45c5468d8d161a3403b4db78cbe1a7c6924db58d461be42c785fc9b6701cc03a84429b63075c2414daf8ef21d726d6c419159936ae2c085cc9b531c846474da7875636961a78da3889e0e126d0c4c515ad306601f8c189b3f205423a88b69b3b0d0440a88549b3711ec45c4d9986920d1c5574d9788f61b7c45c4d95944a02726c9c1d30c2936363908723161123fe4d188fe9a9712bc2b04b7994aa265e1588a6106ee19742e785e9098a291444088f58f2235ea46cc9a3132d0ac61588c950d221a0c52a83770b9e17cc05780a90cba17a446c84b5098a18b452287910a75236652a83770d22173c3418a510cba17a425a84c7098a12fc2f588d90d4a2de453248d9819a291408f8a5513e202bc05580a9013e26c42fe85ff0de61bd426980ed0166163c0c48535029213a43cc83a112c628d44d288f5121a236403180df00120894212834b06cd2de637e8d7e85630ddc34885cf0be632543418a5114ba1bf44f8809f136219743bc87211a9618b408f82b10bd212fc2f58759176a1d7430085fd063a2de405986a71b0f022407e890513362462158c37709a61a4464a85f30d06197437e8a5d14a2))) (q (q (ReplayFast.packedGroup 6 0x236a7cecf9115393e6e1248a989f33131428b4f978f2230827cac4c51f273e0c2f44f918c3e183c076810f1a022a627c7c0d901a23e3666384bb16b53e2e27c877491b73e1c42f874506aa236a7c3c7270e4a2d6a1b1c3631f0d3e263f88b009f0f3a94546436386c63de27c2cf2b193e3e0e2e985d516b53e0647f8b27120623746638f2b09753dfe10a82d29efb23740db892102c13dee61385cf0d4a11346af83989ef33a9454a441b845232fa1b1c36308353aee06e80d5198e23dc5a188ed04860124140436386c63aea7bac4131c953dc62e78af09e9b113c5604ebb952e3aec4308b189d770efc5318a2b13d63aea1b1c8611e9a3dc45498ea71eea0d8c4534f77821e31921b1c3c114ce1a643528a89021e185430784d30c3e2a1c3c284c50a261bac2f485f110b20d8c5cc4f758782299c1d0844d073203b40878a891ee71a9468f4f71876e3d327b7cf6d04ce18543698f3a98cb187c6324f6d84ce140479d4f678f123d9c5cc4f6b898a17b27b4c0a1014a0a127b3c7230e421ffa7b2c1550cad3d8e26287891ec317a442c8b989ebf0c4c18e827e9ebb128c42f4f5b8bd617c478d84c7198d3d6644e86571ea310447a84f5791fe2c9c6638f2b098e17c27aac8ff12062c9c6638f2b09763d4c46e4ebb869208a43c38f291d753d4e2ea80d50bd512ee2e984bb0bd13d460aa83f69e9b104c6b782291e993b0e1c38e131d8603fa7a7cc150de53d361a48635146627ec22a8413114a229c35586a91e7e0da41fb83f501aa30026a7ca3d1462353c5244f4b898a1d225cec161173a0af27a4c72315d53d1e26285f09e8b0b1c3e24f4388263d060f184929e7f0d2420e8f3d81ba0da279dc015002200fa79cc04505053cde2dd8f35808a146a799c7231e631f443db4f0f84521c8444d87fd1e1d3ba639187f91dd13cbe1148d6e9da308a43a44c0186323002757c5ab1a95106e20d8aad154626fc4ff8a371542197c2e8869f0c86229c0ad846707e23aba760c9730b79106e7688ec108362c0a796c7ef1bb5106e579841b15193c963fc88a488370efc2e88a4f13ae285c1a4822910be106c1b587250e4e037406a8b43198e3b4e3338eb69d833b04768ced313d628ac5318a9716362bf42e888611da22c62789c5690df53b4e7898f251cee1a7c7694f2b8cea19c45a3441b877e0d2420d4ed3877e21a41a482290f0e3b4c794c36b0bcb21642f287449e4b3c9457d8f278d3e39da792ce770d3e3c82791c21b044a33b2790c86115f13c7e32f8f1d8ba2327a78dc5d30baa2d0a78cc6711df53c5e2e88f158cbe2d92789c34915161a7c453846708d217444fd89bb14663aba788c5df11b93c3e3a28b270ae22d1a786c903122e040a785c7dd00c62652784c49d09d93c1e5298a1b16913c1602281e902613c0e087860e9e03177442f4eff848e090c5944efd8cc23bee2dd86f29df3043c1cc441b88363bde11283669deb16dc3794c8b99160fd2779c65f0bd53bc619c8b489ddf243c4904eed88ca0e1a775c5b10a053ba63a18b270fa22d1a773c46908ce2d22772c1210de93b1e113841506760ad47634ee381da0e62770c15d16793b7e48788f69dbb15cc6634edb933a1ffa76cc0a701461be276bc78f0ed53b163218ec50c813b5639087231596205c5664a4d949a0054008801312f13b4e4e98a1314962a2c57c8ed184520efc75d4ecf8692217a766cc8b0f6d3ac6758815e9d8b17f42ff8ec5036e217c0af834b11ba2482765c1b1017206040af4ec9897e13a2763c7d305e53b1639087271d7d3b0e48b89029d8321845824ebf80721654274800912d13af64308aee9d770d2442f836b1ade1c9439380dd01aa106c5a18cc71d7319c475bc4c70bd13ad634d8ac49d672a8434d8a9e9d632ffc5934eaf8cbe217c2f586430c821c9439386f3016a16345944ead8ba217fa755c6f5182e19c45a44ea9878a0eec5404ea79d4e0ecc1df8a989d4f2a041d48a829d4b104c50c4ea39d463a9457986af15cd3a9634f86a515c93a8e5838af10d362bf2750c34f07093a7e16187c69d3b2c0c3318af89d371b7436f80149d3316942d785389d2f113c74ac41909213a4e1688dc89d2333cc4d44e8f9d1e2a0c1e48a6a9d1f0ed41d98a669d1b1f3c55d4e8b83a205f2744c3c9008a0a12743c787152d3a161968331042d3a0e13287749d0338843e14e7f813616ac3e58a0d05a539f63c8876a9cf7010401e86109cf316bc2854cfd8e5233f2735ce6b1cef11544534e719ce239d63e78b149ce707440bd4e719cce2c52737cd8d1cdb1f3c3a04e6b987e2aba734c9a91ccf1c8c3a04e6588ca229a678ca97161e33c45604e63812e1b92730c09501221b9272fc82d10721f0a72ec1d50235396e0ea811c80a702a40294e4d9c9a2a0c1d68a669c9b0f0c1d58a6a9bef29cc07b8ab4945b04541cc4a2985ea1f12512c9790cc627d2510c07302f52876020803f0ee917e6390824910be1d742fc838894330d2450ac3b71a7528462ae84b2941b1f0c17d87ca941307a41e18498940b089c5cb4a01868e39324fec779178d00764e8801c93f3271450049e993d227f24fac9d913f127ce4f289f493ab27b44f949a993c226a24d2c9cd1349268e4e089a2934326e44d0499b93ba266a4c7c9bd131d261e4e4898692f327544bc409d936a02724b6c9b512d9) (ReplayFast.packedGroup 6 0x3c006800b0c32189c31189d1134241844e6515590c627928a9c7d90cf622028a8c599229f127c2a3514d997610228a5c2cf01394526391885e9f5f1a9c7d7514781f617fa8a1c1772286196a8a2c6db0ca5450e3e0840ea283012c097513f8da222e289ec4111139425e06d9096a247003c006800b0ba2173c891513b87420a8a89cc699117d3d0e2298f42a1e303b408790f09c1f11a470751378ba217aa89ac045139944ce24b818b092144c646288b4a25f15a42b58d18a25b44ac249818d03123442895c193031e3442894c61f0c1d449e1118f82a24b05244dc5123803a1b544bc51219046027288fc41f110544766ff833ca23708ac2128366a23311ac70988a4a22f0b3c3e25115829626e2889c45b0709444629a89a4a21f440c440510d90b226cc4d5801f0cf619f42f087410e8a1f6c10e8ceca217217c884c7390bd9441e2f3836aa20b20147cb510390be1cd42f44d2f845234ba880c80f0ed943fe2e5853aa1fb1e1c1148742a1f700ac01481f103a6052287cc6d10139433686590cd03ed43de07690f583b60522879c1db092543c668f89d0a1c3205487050ef9e3624be497822ca1db1db41918344a1d71dac3b8881104d543a639287271685439e007800d00161e3c3ce90e593361d8c4c750e390b217b2870c8130139437e18f8b48a1bb1d7407a8efea1b73d4c115822321b3037486bc4c721ab12fc59e50d38b9e3472868c10b0291433e0e7847c8e0f07ec0fa8707219b072445c50cb839607da864c7db08562222863c22b1a5d4316124872b071203e446e50c380e601c43f650c18f061d7285fc4dd19b142f63cd853aa177138c2728b28888310fc2208076a173113420450b781b617b285ac4ad0a1537063518dc0a16703dc53f50b188120be420750af862a081c15d50ad885a079424c50ab870e423422c88fea1531d0c853c85b06cd42960e581f4a14711cc20350a194a2004c00889f4a13f195c32d81a90af201da59dc223167510be21787db11054276393834b10bd426e01c8b47212142660798b74a12f107c1b450958dba208445f5093839a0462848c59b211f0704593508d870e0c6c1c4508b8bb21354300508984c20f4c15440cf819e0d341b450878026005401e50858d6630e2797c3bf1e5d420e402876ca103175c42f507f8bb22d6a83ec229098a3f1283dc0a70142146c52150798d66228a83bc5d10c8541d61fa907384020b8415e507189d21802837c0db025d41b606a88dca0d70fd43d588a4a0d319f433d8ee6a0cf0ee464b506581fe0e1a831c51d095a132a830c5cf20bf036c7b5490992121aea82ec4b10b52140a82dc0d51f0d416636686c91e75415e019803704520a0282ac0ab015e0ddc38d505384523da2828c6830e35413e26085128dfb413c05580af0dfa1c7a827c0ab015e1c72826c039006a1802825c8e90091412634186c10e31411e0318976968b2d14663498591f22c9c4c286bb0ba22d1c822c4c10cce17a2821c617165d41063ac88590bf940fe33c903d8846221281dcd371df6331a81cc313063a0a0a210c421110540de1e1903583d2125a819c2730a2d40c630f8f02a05f1cb4121875aa05b12bc2bb84ca9fb311547ec502b89ba144a814c8ed11ed409e7528a96a04b17442f4502389aa4062810c1e703221bd280fc0b301fd40761888282a0373ffc0f547af841a1eba80cc5d90bf9405e3ec90158fb62d1a809c14f02a2067c0fb50118b9e17f2807c795184140367c1896309cd402e30e8b2ea01316a42b05001a002194a802c6652009401e3918b10a00b05643215003808a145a7f9c7f71fe540060e886589fff23e44954ffd8df215ac37a4ffb84d21dd27fcc53d0f853fde2ce85129e13011428c8f090a353fd61248ea09fe708a43c38ee89fe31c9c3928573167930061a4836907ee0fd406a81bb18013fbe2b98b469fdb104c1fb4feb84360daa7f4c0470a313f9e15787c49fcb029c05186fa9fa7108444182e507e93ea62348467164d0d8e7d48fd306c53f8e3ed8a049ddb0d3c7764fe187ea0fe41ab81609fbf21343e18fdd8aea17327edc4191fb307a42494fd78982146a7eaca390022005400989a29fa72a8c7e8c67317d93f3e7b184c50fb208747e6cced0bd13f2e0db80b902c13f260de81b302613f1e0e086a3164d3f16390877d0e893f0e5ff81609f83004c4c74fbf802627ca5eecbdd13853bee33b8efa9f7b180c2fe80bd01f93eee05985db0bfd3ee63f88b0a9f6f16e437c47af8f5e0af2000c023004200040974fb58bb602e42ff4fb3924605827d4c3631f523ec67c68b069f5f06cc37a4fa986c611547c68fa89f5b06ec1fb4fab923a331a7d4c349083e220c1fa88a50f9a1eac15787ef0f8a2c023d9c7b305793e9e3108f029f4b18a43ca887a97fb1adc5fe4fa38b3a17f27d0c6b718713e7e3cd887a9f1b19cc65c4f4f8d523d3a377c8ff1f1a2c9a1b1c363155a2aac377886115513e762638b489f231c8c55348db81b204ca377ca3713fe26fc5518a8108aa1e1c45288a7184e167c34c86ab153e3aa446d821d044e3d9c19c831d092e3a843778a991f2207a45344f919f22043c54e8615098a134c2894f6791fe2c9c7958f830bd617a426384bf198e034c5ad48db946e27fc4df8f5f164e02244ce8f671f3a29a40f48493082e10547ab80d10bca)) (q (ReplayFast.packedGroup 6 0x43cc10d806b03ee46cc8dcc44d16fd46de2cd8758a36717cc10d89d9054627141a383a31366007c1c3836706d2124c2488f9505ce02cc0f18f2b122a03fa7cac21b13b227141d1849303c617cc15189b9068e26ac0158029003e03b40a5861f139a3d4c07f891506ce0e140ff8f94a1e7086c4ec800f001a002c6b1c9e9136b19cc64c421b80da01ac1ad89b5089646cc4f6800b001e003410d801d0d960a8c4dc90f32346358a890c8212241468e4e2806d001e0034005844d089e261c20391a3117d43ce30d802b005207c4086814a9ac727141a383a30016003400789b513d20a8c4dc821b003a358c214861b005600a487951b38016003400789b513d210a415189b90436007430d89c5068e0e8c015802908b60e1c07690f2936b26d44f691b30d3230fc4e251b3938a26d44f6845b068e0e8c6b191b2a36b0ca43e251b3854626e4005800f001a086c00e861b0c1d465e2d8860ca1f721844f25049866612124dac2a31372002c007800d0436007430d86cb118a22d445c8333209226d409b810d232e1c724dac61b136a00ac014814b0c2607c45c55049854626e487d90e08437086c4309048a32b2714035800f001a002c226844f117222dc4c386cf0da21b148ca4b57859e2d5a824c00f001a002c82489e8a3632714035800f001a002c226844f130e22e420486c51d154126214821b001e003400582a3137217cc313904907ba263c4e28347074634ea8d4d0ff21e743cc0a549298cd23262399c457049709141c2421f8852124210dc9c50be61ba415189b9068e0e8c007800d001627cc3998625139a092c4f691a91e7a46bc10f84571bfe125c0f58927125223b410d51af868e0e8c8d6c45901f60e1a10fc00f001a002c4f985f3054626e43998625049627b48d489cd0b9e26cc4d5821f164e13642fe859123571314289421f938a0e8c1a3800f001a002c4f985f3054626e43998625049627b48d48f3d139a173c4d989ab003e086c47488ed11fe13642fe86010b2203e428984c1096e23dc5ad8425043e0d9a79ec4271e79086e2e789b3003e086c2128b47098217b406a83651fe146a64e6800f0eee1dfc4ee880d0ed6140c8bdc6cf1faf232c45a421b86d20d9c06a89b31356007c8bd8b5b0436087c0238fd6a2f726cc00f84b709aa346428985170ad645ec0234d619356007c1c181ff1ac13ffe19b823f005200b43bb8277054e26f2125c2a313721ccc31289cd001e003400589f30b9e27143748347074626cc4d5845b070e44b407d91650496124c24881eb1bfe3ffa125c9c50b9e0e8c8b2845b225a0d1c1c380fb01f226cc4d5801f084a092c5938b47098217b41b287851f0e2e628b2c6b709b217f2125c425138a0e8c22d912d068e0e1c07d80f9070a0a8c4d989ab003e37fc709824b092e22a40f585fb124a249c5a18b4709761e148b251a7919e27a27ebcb47225e3f5a8d2c1db029524ee1d1844f1275468e196809d103a0b528cdc947067943fe4e285f3068e0e8c007800d001603b408e81cd070e074c22790d58812261a399c35b054626e42f9904907c2003c006800b13e643fc4e2834707461ccc1b3836b084a109c06a8ff121aa462626289cc9fe326cc4d5801f1a321d247f88744a1ff003c006800b0f0a43544d24733938a0d1c2e7873310bd435601780290f3e43fa399c223045609bc2e782a3136626ac0178029001e003400f800b0e721c8439287330bda277406e80d516b62d0c4758cc7008e44bc28d89a50f3243fa824c02b0052002c0a78153038e0472151c9c50016003c00683a3068e0a8c8c589e89ac3422c5ad42a3938a0e8c007800d001635844ec919b01b60a8c226845b091227b409688c501ee300c00e42a3938a0d1c06d83a3001e003400591891ac22764824836b045226f4111919b084e10941ad811f07c626cc4d58029003e00b41c3838501da03dc077823f003a0aa41518777066e125c09391a112f2174433390d50bd946863608c0f0c2a185c2698f991399467e4d989ab233b229c6028908a3370d1c64b519996b64242824c00f001a002c8248f1d12f141266b089d90016003400789c507460d1c8c589e90d06036c08f806b192e17ac20985cf130e0074360865702ee07d47a389a50c2e233c82451978b4e02726b0c00f001a002c8c489c506b6047c1f18347074600a401681e91ac20e1424b823f066e0a8c4c78275230f036c0994d6180160034007918713d22714226845b13da358469291918d322dfa6b0c00b001a003c4e2844f130e116c4f6845908ae11341a383a3136626ac00f806f0cba464464b865f0ce219d400e8411084a25e45a386d5080e2c9c32988bf0b1635828cace8b013a0cb42075193900e0b528c8c9c501ee07a41d1918f81b604b28c6c4252135462e2148c96a313002c006800f10c227a48c3c429138a46161a383a3192d460e06d8d809737036c5cd51819f062c9a8bfc81106521db28bec00f001a002c4f08e698f9e39a28bdc225168d45e620891778cba22128bac7f711fd45ce47480db009111b6236838722e306fc453516f8ade22028b6c0b502bd45ae0bb8656a2d3101c19482d4a2cf11b40798386a2cb130c2b58512a2c700bc01485cb0c2e14ea8b0c3650bc9144609985110b79457e0aa8408a2bb23944ae510b8ba2442a8adc5730e91456643089e8a2af) (q (ReplayFast.packedGroup 6 0x433607b838a9fff2714221835106a621744d989ab003e2214440842d08563b7e3ec88f711ba37ee25f85e88887002c007800d138a110c227898708b627b4226821b138201b443289e91dbe22fc40a88071d220b546fd4edf801e0034005821b13823b7c4ec886513d219cc4e2844308b627b4891910e9dbf2714221845b13da232c22189c508b646544f64db58cba1c52221ccdf0885358636790f899bf086c4e089c5075e4552460c9b31356007c3ae875b0b3a2c9c5a384c71f8a1d0410e85731f251cce10d8863138114563348884888727141c380ed04362704035802b0052003c006800b10ca27a422189d90ce6432428a801d0c1e1a648658d252229145610d89c51366007c07b80f9225a346468884a3898e3b7c06f444384362704005800d001e21944f489c5070e03b41c289b3135600ac00f802d0886124c24b8411085a10ac7ff8379094625e460789d101ee03e44dc83d7131e090413890d71fe1128e2e88669221d110e076802b0052003c006800b03b6052c4d080f7024200741518c0f12f10a8e2e886690bd5086e28a89d10436276415189ed188627121c1c7570bf90a8e1ad821b0016003c0068443130e0e0c25182a3137200ac0148733029621d40a447338706002c28a89d106b601b4035811d1cb6074c87f88c11171128e036806b03ee07240e291bb21990e0e221821b13b2271428a89d107461ccc86a8cdf068e26cc4d5801f0b9e3cf41c183891a3e18048e08fc7235246fc06a8d191ac213048c68366870714544e885cf0016003c0068443130e086c4ec89c507461ccc86a844d19be46bc15189b9068e26cc4d5806b005600a400f80ed01f20e0c0a584a303b607dc0e28db50dea1024593841123663caa86ac9c504360a8c4dc8347074601ac0158029070e03b486a814a99bf271415189b9068e0e8c015802908ae37fc846849701da4692399c9c50a2a274410d89d907460a8c4dc834706b6337c13783e121ee1ccc4e283a3068e14544e8821b13b23bdc79e91af0016003c0068443130e26cc4d5801f164e3d547958b470006090489783850712128c37950f78b9e00ac01486a31b6a43dc68f4ef7884a3bda66fc515043618ac4e289d1001e003400583a3068e26f466f84571bfe0e14248824f2241337e4de89c507460d1c28a89d104362764007800d00163cf431591af23860e1c1c280f9238e337c0ff824d06ce44864ee842913d2448434c8d7ea243173c2fe84d32241337e2e789b31356007c7aa86a30bfa42ec26f8cdf04a5471e2128367238b0b9c24851c38a2a086c315850d138a0e8c1a389d113b2003c006800b0b9e46bc2218987136626ac00f91c101f20e0c25185fd09a644844cd90bb0b9e1cb442f512193b200bc014800f001a002c3cc85350b6e1bcc339865f13d225e46bf86db0db2448404e876184be1dca251c44d136626ac036800f001a002c34c869b0bf63f1c4bc91bf1a32128c4ee88bf2242208c40b817705aa103a251c9ab003e1d8439684a316b51d866f48760a38327141d183470a2a274410d89d91e7a173c8d789b31356007c1c48d1f0c021a6c7e386a317fe240c0b18965018646fc68c849d16ea13a28dfc9b3003e1bb47958425236733541b351a99366007c1b491bf1a21030e06a80c2a1e7203445f50d583b607dc0e481c521a93e5621388ef83ce124a221c8ef06b601b403583e90886104c4e2844f0a2a274415189b9074600ac01491a891df086c4ec800f001a002c47788611f1a27a2477c9c50746104c6b7851513a2113c75081ff047e46bc1a38f3d043627642e789b3135600a4007800d003e002c016862b09220cdc1738dff04e23d544de86a3054e17f43cc84e5133514564e285151392113c209893b03b646ca28ac9c5001e0034005821b13b223bc04b835b00da01ac7ca81cf03a207140bb89790cbe145422d89ed117222fc87988c3089543ce036800d2326101a28ac2a313724704310821b11de04344e283a313b23d4c1ad802b005205241f0826f068e3cf430f89cd035a17cc1c3851507093e5647791c308ee43ca28acf95084a14528e1c8ef06b62714036806b0812104422591c308b627b436f8b7ea3870a8c10d88ef138a0e8c1a389d906d203541b381ad0be626cc00f90d5070e12440ed80ff05ce3e547958914a1ab27141d1800f001a002c249893b082243528e0c2a31372086c477810d00d600a4015814b2196183a477c8ef21e727b44e2845b043627642f982a3074638444528c0521e627141d183471c26116c10d89d9054626cc4d5801f1d862c9c06a8f2b084a0da28dfc4251e5543ce2f98347136626ac7a98e11114a301476148ef84362764005800f001a23bc36a89790cbe43cc8decc9913d146ee20488c19182112a87dc2cf081d43ce10d88ef0dba027403581f7118643846cf88b71392113420991b291df43cc10d806b03ee46ec20891a321f6109c21282a31372086c4ec89c5068e0e8c1ad89b3005600a400f886911de0e1c1c280ed1ffe052c0a4861f07c22734137861509a6131428985170b7640a402348ef90d217cc10d89d9054626e44e2834707460d6c0158029070e0e1424b80ed03c6052c0a4861f07c2273413785150baa03547b54515936626ac00f80ff122a24647958b4711de25642dd8f19098212ec0238b5b0a2a09342cd84eca377) (ReplayFast.packedGroup 6 0x11cc45b839711720cc46b051e9a2b219cc8f451bb801a002c0079159001a002c0078863237547a68c5885d193d479607691e4a3cf117c5a451e5889a0e628f1c473130d47862eb869b0bfd477e10d806b027207dc0e48398a3bb086c1cc80ed021e27448edc5cf120147663398d1891e30034005800f074223c44f288631346086c035802b005200b48ec83b7077226f44dc879d05520e4c0a4814f0392189c0fb51d9801a002c00788f113ca218c4d191d9076e263a8ecc21b11e227941d0839707320974006800b001e218c4d1821b077226e4430810b13d202745988c990f9a1f3c33489a912f2475e2ad91d190121f0a844c797211123c61d0802b001e0034005802d11e227641dd91d0a297470c8a551d58b9e217a8e8c9c110ca0de44f484111ffd23c6007800d001647444cd87210ef21ba41d0802b001e0034005802d07760f141e389c1137a26e4432837913d2104487a879f139a32c426287d923a61d6428985170b2616fc02388f112ed474e10d800f001a002c26984dd003a4446087861b0c2143d6390821b005e00a4007800d001600b415682a9066e0d0411f875d09a612541cc810f0216274404e84dd0b8a444224ac21b005600a4226839321ea12528e8c3a1043600a401683c5137a1e4c13082a8a39f173c30051cd8ab62214441865d0f9a472e32991c98b661f0a8e1c81d0db222fa8e0c1b3036a229a8dfc3930c2946ee4da89a2a36711cc8d8c8bf105a22e28d4c0db0545468e087861b181d465623988bea1ab1f345984edd83ea1c72748c32f04d9344e0f4918e99bf0d3442f49c584da0e7a399c21b072e0e7c378c10f07cd1bbe32e8880861f0c6c1874443841207fc1b3430f861e124210dc00f001a002c74889c519be086c4e08029005a344c2488493066e1bc44d291b313a2110c3cf91a3055a08fc1eb90d48887337c748800f001a002c2218d1309261bc44d291b313a246c4248919505d626cc4d5801f131e0ce48d486ef137218944ec81e30e66240c47b86a30ada15cc3794733801e0034005873313e6271466f8e911a26124c8ca849105d61bc44d291b1236627444c7833923521bbc2e78787043626ac00f88ed121e012406f85ed0e7e12fc140824111b91bbe2e78e91138a337c4d989ab003e03dc0ef8d1d071618042cd824111fe3b7437751b38886003c006800b0c3e185c4d081e913b146c674889c5001e0034005844319be0d4c1c380ef01f226e430f801ca353003c006800b0886337c74881e7225a276430b801ca34b0d4c2ea885ea32b344c8ca51a3805200b43cf82a68de3344c3789195801e0034005821b138243fe441918c8de3003c006800b0e6627cc3c28cdf1d22271468984930922086c4d989ab003e0bac87f818d0ae623dc66389330de20e2c1c281b110b60d4c1a888dd09721d1411682790672146c28b858f11fd1bc64d990ff0ae6007c66f8e91001e0034005873313e6344c24882eb092606345a3897512921e14187833d04ea131428d85170de2464e2c785bea1ff337c748800f001a002c689849105d6086c4e090ff0fb2463643289e8a1ff003c006800b0e6627cc3c28cdf1d2227146898493136626ac00f84c50be217a40c4885d0baa174c2f288f7070a07fc46e4d13938a003c006800b0e6627cc66f8e91043627044d989ab003e21944f4842d085643fc43f87d9198e344c3c284c50be217a442e85e51e3645560ff83849a2726cc005800d001e086c4e0841110ca27a4216801f085643fc3ec8b4712ea23dc487887f138a110c4d28d1313b244844dc861f13a2173c688910322470d4c06f512183d2349488ac6fb0b2216f287fc00b001a003c10d89c110ca27a4440800b001a003c10d89c1082221944f4842b085a271439989f319be3a444d989ab003e19cc33d89d911ee344c4e690e31962216c3938725070e02cc46e4d1384362704015802d001600340078379138a1ccc221802f0052185c31285cb13a226841f285cf01ee1e7c6898600a1c713148718cb09d23086c4e08e910822002c007800d138a113c4c3845b13da1134203848910ca27a403690ff13b219cc37a8699117e20548c950ff9d2210444e2845b13da232c8d850f989ba16f287bc7cd11053a46007800d0016086c4e0886513d23a444e2845b13da113440388b711962764007800d0016086c4e0886513d23ffe33988849dbf19443e14cc383b6330a221c44313b2002c006800f0436270443289e90ce63ffa221c9c521ee27b422d800b001a003c10d89c1088621944f4886313e6229c34c8edf21f2221276fc00b001a003c10d89c1138a21944f4835106a6217442d89b31356007c216842b21fe21fc76f50ff936626ac0178029001e003400f800b110232c432e86690cf626944bc88f70b9614cc32988dd09a614f425f84aaa1f3002c006800f043627044e2886513d219ec33e90f713da116c66f89b31356007c44188a5180a229c2498491062606d41758b48a1ef002c006800f0436270443289e91ffe1974339866913b225e487c841121ee232c8ca50f78d8a43da87cc00b001a003c10d89c1138a110c1a7898710ca27a47ff865d0ce6276433489790d8a19ec33e835106a6216c4d989ab003e218c32b89f302ee468c87b842b10fe23dc49988dd097e1d043a38787045943de66f849303b6232c38c50d59342))))) (q (q (q (ReplayFast.packedGroup 6 0x113423991dd08de27b42c583452426268c1148b970f9a0034005800f1346263c47888a7114a1a7c3f789d90b8a46ec4285213936626ac007800d003e002c43289e9114e229435a87fd164e23fc90487db0fb2331c908c42d241719bc44252098efa1c844d9801f110628143a08881085a15bc5a34c3d801601ac3a589c502fa003c0069209187a268a904c00b001e00344bc8865241130f6007800d0016263c01588f104360d6c114920b07aa268406d8c3d06dd483e4d9801f0ae2483625f8c1b198d482e3a5800d0e6609b4194840ea41310244f484110a29271610d800d012e045c4e252078d6a229a902c117073d480e07a80f12175480606d836ea36b46d413651ff82f6195a8dac331236947f62e891fb8cd217a28fcc5d723fd36061148d8110b62e628f8c7df13d1477e3f888a4a24b16dc7cfc33710a1344e25c87250e89306e4d5801f069a12ee1a58b42892b16dc29a402b9a262724006800b001e00ac4d18413069223c410d8495134a306c25d8399072e3a941b489bd01b609748fd89b889772724006800b001e00ac4d1841309763e7c4f988f1005200b42268f2f137a0ab46b0c337092100ae036806b005600b41bc88650891306e25d800f001a002c7cf89f3005e00a42e1853509a613d427b89d11336173c60d4d13897600bc0158029001e0034005802d1ac20de44d19125003a12544d2916313b2344c8ee85c309ea14d2689c8f10436344c1cc51dd843611c4237809c892b12ec007800d00163e7c4f988f1043600a40168785098a439c4de82a904c20ab44cd83370e4232c45cc8223045647ac06d8365137212548ee51259ac20034005800f005a00ac1bc89a309763e7c4f988f1043600a42e79125139a1e1487389bd055209844cd84dd18354496007800d00163e7c4f985cf0976086c89284d30c02306c07689dd07320e6c13484f708e20272892c5f3043600bc01580290a6a14dc2e585c30c5a477c4ec814901da042c8788f73013a1a644f6881508de22fa60dc21b0c02395c0768c1aa1eb16dc2e589cd098a40aa6b0c4110436358487a89ed08e6230c1cc88b71172075487050f5801a002c0078865134612ec7cf89f311e2086c4d989ab0052007c0169125119e47c43ef91f9139a1e1487389bd0552098415689dd047e0cdc390875b21ea1fec72b849117321ff44d084d708be088c48180cf11b947e60178029001e172c8b18535109a16c4402850aa3e30034005800f10ca268c8928f9f13e612ec10d802f005200b44f0872323e21f3465890fd134a26f42e582a904c214d411f899b09a6395a8f8c00d0016003c43289a3224a233c47884bb043647c48fc8399089a11c42378491013a0cdc71e51f9801e003400591fd12f21a0c8fc51fd81da17448fe89d123ff1abc2ff51fd8436003c006800b22c6043c4e6905f134147e610d800b0ca61a6436090f11cb947c6007806f0ac216b42e2884ca24b23c44ec912501da344c7b989d0a24b276410d806b005600a41cc844d08e2392c0fb91249a27086c007800d001603b40878d131341474e0f4812c9ac31044007800d001627a46b091cd91061f3c4f04d61801e002c006841113d235844d284bb043600bc01488830f9a2214339866913b225e42e59163239a14d44e884d30a16173c300880501da1f141ff83989ac312ec007800d00163e7c4f9821b136600a400f802d0f0a13148f888830fb6221432e86730cd219f44ec897900c635848e6897713da47dc28d851309a631e44cd84dd23a600744d086c1008a195c30a89bd039a0aa412e809ca3ef30542df44bb801e0034005821b136626ac036806b0056007c0168777097627041bc8865082211244f48cf3135247c48fb8883110a1f343ed86730cd219f44ec8979198e47346b089ed23f227342628b9910b21c9c39287210bda2d0c4ee80d1100a26e43e283ff059e0e648fdc10b013947e63bb89b3001e003400f800b0f3e1e444cd872123f21f143f788a50eb2228c22e909aa3f3086c00683ff059e09b41cb4d61919635828fbc00f001a002c016802b097627041bc841110ca27a467989a900d601b422483e923ee26943bb91f104360dec4d9800f001a007c0058883110a1f6c39b873f0cfa331c3cf91f5131e44342f651f78eee10448f883e904360dec4d989ab001e003400f800b098a220c3e68737110a197433986690cfa27644bc87db198e47d42f6910d0b9e3c6c4de801d03fe1e4c360899b0cae1d6c2018d82a3eb178c42f80b70406241a8f8c7d90cf6222225dc8f1001e003400587771356007c8dd89bd0f3e1e4c4e6899b098a1c843a08b9905de088c8f580d501b603748f8856d0ae612ec28d8b4323e723a402351f1936626ac00f8b47198e23ac8f7cb43008e47b626b8516a3d726cc4d5801f0bda17c442e8f1b0ae63cf466351bb8eee26cc4d5800f001a007c005822921ce26943c8899b11363f1426384bf22ae0d341a58b4311ba3aec1b78425084e23da75dc4bf098e08a44d989ab003e036c8b98ebb05d60a128abc229136626ac00f836b1dee036c75d50e7845226cc4d5801f098a2e647b18ed110b2216c39387250ae617b479e8ef716893e7e8dd89d911a246ec4ec800f001a002c87389a50c463e7a873d1bb13b20034005800f10c6268c8ab84c5001a002c00788631346439c43d4d618436) (ReplayFast.packedGroup 6 0xbc014870d13b2173c46089c5134218b40f48879134a27242fe8dd50df12726007800b001a263c0ca89d1118227cc4e289a110f22694386862d13b200bc01486990d4a1a6c4f68c3d09a614cc29b8845105e22d2460c00f001a002c4c7802b11e2086c1e783d521fe268a386c00f001a002c4608979032a27442eb800f001a002c4c7877d0e4200ac478821b138a26843868229043a27041e789f3176a376c4e48e570eb63b743be89b31356007c06890bb06720c7c1418129092d272610e8227136626ac00f824704e62c9c47f89c901b23e3c3338b468e1b003c005800d138a06544c7877d0e421d2c0158b99134a3aec4f286230b961c327cec0f10c013aee007800d0016263c7e284bf098e1df439089c5134206544e885d7005623c44d989ab003e21a41f38bb51bb63e743ad90e11d763d7c6888b270cd62d1a7cec19513a2376c2eb800f001a002c4c7877d0e422ed44d989ab003e3bfc0688edd854646326edc0f51bb53aee06880d9050209fc0918f9d1bb71ac468f49c5801e0034005898f0efa1c8401588f1138a086a460c00f001a002c4c7877d0e4200ac478821b118227161ea83cd13e6268c87e82291fb23f145cc8eba918306544e885cf0c6a1ba4007800d0016263c3be8721005623c410d89a1138a0f3c4f98bb5187a3b743ad87ef118203d40788ff11bb608745cb828104fe1f3409183371f3a344433e90f5234e214a7f8c7ef0ffa27b47ebc6c51fad2306478800f001a002c4c7877d0056086c4e283cf13e61ba431a89a11dba43840ca89d10e421d6c3f78c3d0b9e2ed468f8699202e3fc40f288c10ffa3f5c4f650e18676089c13f4ff1832a2744007800d0016263c3be88f1136626ac00f812d026203640688f9d092e09fc18f821d21753e764d989ab003e0cec19c82791f3a3fc280bc6990436003c006800b03be1ae40e089ed092622fc2a091e29dbb30f40ca89d10b9e003c006800b131e1df43908bb511e2091c1218ddb1a3e3b740ef81c1202b04c413a84969dbb091c1218ddb0b9e1df44d989ab003e2c9c85d895501a234442f689c9025a131c13981e50cfe40545cb4ddb936626ac00f9202987b06544e885cf001e0034005898f0efa1c845da89b31356007c3008e570eb203d407882471dfe2c9c25f84ab12a61d042b387a90a9527262e785ed097e1df439089b31356007c097813301ea03c40f28eff05020a0c113833911812716007800b001a26844c788f121c2268a43cc77d09ba1314801470d80d600bc014800f0a7614cc43c850b1cf2026476e4195801e0034005821b032a27144ec91a31342263c3be870d181e468430b91348e1b003c006800b0056086c4788195139227b44e289d90d82468c8cf83cf13e61c3443289e91342263c3be87210e9626cc035801f01da0e3c1c88117187a07d46ed89cd098a2e640228cb11e6a0bbc09787d923ee03648234ddb8e42003c006800b0c2e458c2e5860d0e3a134c27a88471a0a027419a82cf135127164e489ed0436003c006800b131e00ac47889c50ffa1fec6ed89a3202e27941ea90fea02f003c006800b131e27244f689c50ffa1fec6ed89a304521df439088f121fa3f148738fd91d7715c425f8ebb1836455a6edc02b043626cc4d5800f001a007c00583cd10ca26844f481e90ce6349437d888121922214355856d085a2d224e2c9c913da376c10d800f001a002c4c7877d0e4200ac4e2838f175218524e2c9c913da086c007800d0016263c3be87210e9623c44d989ab003e271404d826d073e03b408789a1233e07a443289e90eb61d6445288a30262091c8488275241242b480b49c58e9627144e489ed0436003c006800b131e1df439088f1136626ac00f809d061648544d0919f03d221944f4875b0eb22294451823f21220e7c90480ed0fb61f640988b4704ea42b290ac21b001e46ee0878f030c2a187c282519f801a002c00789a3131e43fe4d090e181b63f66114889b1f8a0dbc1b582f1084e483a61ec9c500da003461e809b101216c416a860d0c2a101c09e887506e20f9a61ec06d00d6003c037809d10160cb42b084070ca622641b8844a93930654386821b0e9611cc36a90e08e1b065431a821b0be6003c006800b131e00ac47889c921fe27041e689a1187a1c344f64c3d8a8211546b48fd909261ff40ef919e8e1b23c44e48541001e0034005802b0436263c0ca90ff13820f344d0877d0e9601ac36a8c3d2376276430b89cd008a46841c78117117205ec3868656a37707a4249844d21c3271487088bea1ff3a944e44c3d84361c8436a860d0c1e134c1c78de90eb1065661e89c9032a150620991bb13810656007800d0016263c61e89c921fe3a944e081950fb646320cac00f001a002c4c78979187a06544e490ff0efa00ac478821b136626ac0178029003e0f3c1e689f313423f1410e85d10bda17a406c80d10ae6197c5a38cc713b22d0c8f689a50c2e150426992138b9614ca2a0c721136626ac72b84ab048e09c42a08b2708a612428f6c04523d906564e487211d4a27040ca8355172906564e4821b0e4200ac007800d00160f340ca89a0a1ff226c4e090ff2377003c006800b0832463287fc00f001a002c87f4195936626ac00f85d1098e12fc42f835711ba23dc335815903ca03640ca4c3d8016003c0068979131e1df410d806d187a)) (q (ReplayFast.packedGroup 6 0x2e5c502806c8a833bfc593827f05d62d1a10dc2471ebe1d6a0cac0f50bfe06d4096409d83b61c6a037c22700db087459e406b8b9e17b41148029097e0dac1b7885b069a44ac3a188dd05e223da015c00b007e00f41a3834913f235944c3402984460d2c1b5401f81b63602007c117073100363ce887a8017086c007800d001623c4015802913720f541e683d113e6268c4c782290f0e007c4f0872321fa1f4c3a288370bca0374907885e803f002c007800d043600ac01489b9079a268c1e8898f04520f544f98cbf130e06544ee801f071a477440c87750b5201b200fc00b001e003410d802b005226e41e689a307a2263c11483d513e623c465f8987032a27742a0806b00de1f3471d802f003e0272017c81b222d007e0ca89dd043600a44dc800f00160034478802b07aa27cc1e8898f0f0e0f344d190e7134a3ddc4e8802f13da08a465f8987136626ac00f81ad021605dc1cf840903b208fc20881db03e2438413f836f13b20ce406e86a51d5501be3c38229136626ac00f87430e92216c39387251dee0d9c1b58427098e2d12035c00b001e003410d802b005226e41e689a307a2263c11483d513e632fc4c3819513ba01ac0378733081205f404c855f100a01b2399c00b001e00344bc821b005600a44dc83d513e600bc4f688f107a2263c3c383cd134608a4208836f06ce216c87e8745139a1abc00e873301ba270490749cd801e0034005821b005600a44dc83d513e60f344d1802f13da0f444c788f104520d9c42d90fd0f9a21741b780b712f232fc4d989ab00de229c451845f08ba1fbc3e1853d0abe1904324858b03223ac22a0c00b001e003410d802b005226e41e689a307a2263c11483d513e623c465f8987005e27b4035806f0d3215047458409114610443f7836710b643f43e687c30b56157a2a0c699001e0034005821b005600a44dc83d513e60f344d183d1131e08a44788787197e261c0ca89dd0a8210441b7836710b643f43a290f101ba483c1cf89c1847e43822a0c00f001a002c2038409059e0744328809d103201b63e187cd166247c2017c00b001e003410d802b005226e41e689a307a2263c11483d513e632fc4c3819513ba01b40358473101a2f8c45f88c313d2112c21490a318523a2c0e891cd043611cc8a5402d902e22da014cdd51dba003c006800b0056086c01689c1079e27cc1e5898f0f0e06544ee89b3135600bc014801f13d227342168e891f1e26947148673221a19ec2a089d9198e27848be8723097e1d0c10e8b430f22172c8b1853513a2134c7ce4e299d12002c006800f110227a22a0c00f001600347c789a5139a1044015821b0a82261c4f4819513ba19a44bc88050f2239f43b684f7071a09a4714809c9f1f3a2401689c1139a002c006800f13d200ac10d842d1dba0f3c4f983cb131e1e1c4d989ab003e32c426290e30e4e1c9479a80d1110215ac59e4e89805a27044e6800b001a003c4f4802b043610b476e83cb131e26cc4d5801f0f9e21fc4d48fcf1fe226924e6c00b001a003c4f48edd11e200ac10d802d13820f3c4f983cb131e1e1c4d9801f19e626a47448f8f215a282444187d90e7e3fc45a389cd21db25d480bc0451e6a464c28b4ff1832a277410d802b005a27041e5806d0f9a20143c890ed1fe13e3e007800d001627a467989a9032a277419b880511061f347c78ff113493e3e007800d001627a4015821b005a27041e789f30796263c3c38e8904f21cfc79a85170b1e1f6476e89b3003e2214339867d208e16fa744c19513ba003c006800b13d200ac10d802d138223c41e789f30796263c3c38cf31352220c3e688051d120cdc7c7874523123fc60ca89dd0f2221442db85cb13b207a47ecc6730df53e3e478819513ba003c006800b0056086c01689c1079e27cc1e5898f0f0e33cc4d48883100a3a2419b87cd0e6a221433989d91f1e0a0402289a50f22172c4284f8f847e09d43ba876d09a61e4428b89cc9d131e1c007800d00163a2413f89a5047e318a76ec00f001a002c6ea89e91d771f6c21588829bab00b443289c09837073408d482b90561c6a4dec793185500b606d88f1187a23c406d802d183626f42f64d818f12360260dc22910ba0daa4dec02d00560d6c08f826f07ce21d4478802d032a2774015835b023e09bc1f3800f0016003426289a50f2a00bc014853b0b9647a44ec48379366007c1b5836f10ba109c2f684c7241900b60ca89dd005623c410d800f001a002c4de83d313e626f406d89b3005e00a4007800d003e002c60d836b1e7a088c01684c7098a12fc5a389a51baa23ac3cc801d009613e4099853703d2185c4ec402d843609840178029001e0034005802d0bda47ac42c85cf0e8232c400e8777134a13e41538535106e1dca0cac02b11e2086c007800d0016065413783d1079626844d180db187a306c1b5800b001e003410d802b032a0f2c4d183d313e60f444d088f104de036c61e8c1b1e7a462c3bc8721136626ac00f82231eb63aec8f587409d7726cc00f84c7098a2d1c47288eb12f6012c09981e9221619fa60dc0db1366007c42e85ed098e131425f8c1b11d2331c02581e5026537564d989ab003e331c5a38b4311d603c48a04c3d884a08ac1b749e589ba27262eb869b0bf9271636b860e9183141430a470d81da0e7a0cac19513a2003c006800b131e) (ReplayFast.packedGroup 6 0x452a86fd0df06ee29243488a61015e02ac046808b011e1c5c30b8a450f0a13144658a65245e1f643ed91572462487c8ee91fd149947763488a61149202ac1bb80af0e2e185c52284c50fb21f6c91887cf14b227c404f89b10cae194c0aa855d24663d1c2f6867d10fe21742e985d511ee23740fe820112da0fec8ee52338d222984374809f1362036403188fb12ee24d48fb8f35045a07f4101896d10be05e42f19208a4632164392872719ca17b2917c4c50f0a32c4871888311021d2439287270cf60bb467252218aba4882916c0631311455e4f8809f136210a490e8c991662130433e9156a1bf0ddc524869114c227c405780ab013e023404589b1011e1bf438d8cb70c2e1a643608a65148a293433485d10bd603642f48515110241dc32088a3114e130417881b90b32437a915c419110548a621584908d23233c3484d6d88b62d9a46ac55d0ca51a463488d6d0df91a4634888d50df91a465328691015e02ac38d8699015a3532913c53d0ca5488e05780ab24461c5a348c6830d2148966158a34a4471b040918a48a44307f44b64d8984523f52695c3af1a560f1c6c4521f8f0a2e6290ec3c12437325c06d8bb6a4330bac248521783260da2149c39f05260e6290ac1790819483e3e78742a41b243c06f520997da2902823d0470b79480e4ba85bca3d70234045808f0ce619a452886c5149947760bc8a409dbf1a6434d8edea34f19cc530516582f219626adc0af015a1f343e78d5aa0ab201c52c4feb8c321bf265bca490d9641525bcc0cd0bd50e5605680a904c20f44155437d815602a41e68150824b0d2c7f5412386fa29541ca877716f232dc8d38a4523ba03b405580a90b9e13148b285e90bda03340c8814b1462049407b80f5024628f428d856b23d547c64328a60a3d727c404f89b1114e228c226831f073e2c9c11f8261168e438451a51e991c20d621cad1a7148a0df452a91dd01da0e545bc8785196e03b44f880ab0152027c4d885cf098a17f42f485ed09a6135406681911f76052c51880f7024628f428d856b0ee208fc1308a3500de0a026f7cdef0bf90e5605580a90729478e0a98151018a04728eec37d16f232dc68f51a786fa29543c880af015201a429c853b234312b42674ce78f9a214265bc0af01561a64352871714a10e561d08151196e28c21becce706fa19741588a51072a2982673c37d14a21a94673837d86fa1bf2673c89f0be6022c0478a510dca339a7d7c5bd0df1339e046808b011e173c2fe8ce7096a111c2f4865f1dbf194c52643958d4a27c404f89b11a6e22046818fa1184e1f6c3ec87fd1f5e2d221bec0af0156233c530837d0e2e31841ca437d8ef21d2c2f989f1015e02a404f808f0cba22043e687cf14b2173c2f585e906fa12d426287ef148a46842994395947a1de47d08edf14721c844f880af0156027c4d887170d32229c451844d08be11743f787f111f2296448c91a7148a13746e1875d1f7a180c076823f072a28d28d3c74b0be602bc054808f234e473629c90b50a75469e3a585f3015e02a40478069107246842998b25099d468628584b10f853b7e2f98edf119e298276fc35b113e02bc055808b00ce0194047887d08522cc464c8cf308961f3432e8a590e2e1a6437388a3114e1fbc76f8d26a33f1064557519987363a441cc518985a21f228b1c435086e01da86ec8e7133d2d463de830516a23722301d0410bfa180c3fd88590bb2176c86e5157896e179c1b7836905de080c1a68b3c9e23161c0d480769c67177478847738b961e4451e84f90c2e38cc8b19157099e111c2c2877322fa442c3668717038e184a8bec80f0d9216d23b9c8110ee60c8c4285163947a1e4427c86170b9638cc63e915780361dac306877110223db28a5c64120ee229c2cc81b9016a060c18f88f912062c9c49188dd1f0e057c8a0c35510bd378634f8ddf0bd2131c2629077114e3d3c37981b9063e3782758c6490c8206e40c38eb0a26b1e4c88bc25f0ed933ee3ec8cfaa21b3bec37986f50b72062c5a4510b947a004c008801513f143fe44290f58dda124a878c8a5180a47041898b26a1cf2b446d18abea1b71e4c13550ad804e00943a4509f8eda1dac27982670081423e8d2835111b9421e39b90a698a711945998c53070941665188013002a00444d05019868e30c27f8c34707460e127cec1e70cea1bd27c7cae91fea2b127c2c49d20313dbe20884988017002c84f4441801611027b6c00b20b13cee00590869dbb002c7b64e9380163cea745c00b1edd3a260058e928127002c0494e6180163982740c00b1d0102460058090807b002c01e40958016025201fc00b007d39ee0058e7a8083002c0204a1d80162872346c00b0d1937260058dc89c43002c7104c858016321259cc00b16712d660058b5880ef002c03b4b5580162d523f2c00b0fc938a606d81e9005230f40998f8511d6012a6ead0db1a212d1635788a2967715dc2af49ed866e0a9a4f0c19b02f527761d488f293b3164484749d1885222224e6c4c7097e2cea4dcc85b016e228c45287590eb61274104831b23310df644288a3114a443c1af81c110b602dc1f587590eb6166c104831b06fa022447e49b3801600fc02087770ef2266c402876e93572ed427188f18a9612aa2a0c72100de01b410d8540906f172c3c885348e6718042cd85fe80db))) (q (q (ReplayFast.packedGroup 6 0x48f411d4cc19642297468a8d43146a1e245224b218eee1e1c3bc8785146a29545908a4486ef1ddc05680a910c629743c38779146a29541e58c8880cb05945288d03114605945288877114a11545208c9514ba11345248377011a022c04786990d3e293432b865302f214f466080ed021e28c40f483c7025a35f41cb8d91080e0abc5c28a590aba01926c8c08d0116023c1b880db1fa935f611f8cd114aa099c4b6855d09fe3642668c7210eb5330630a839f09a612c411f875f12da120452a4c9582ca2944046808b011e21844318a61136a3f5243bc87723d52fde390877d1a7d23364668d7c90ef1fbc43b82b1241228f4046889f011612140b28a51011e48e45268bf70e4630fc52c86990ca6195c2ae80650f8a219444b836319a12fde5fb8a5510ee1fbc6a48a5d241228d443b80af015a0234045808f10ca3f5487e87cd198221425fbc08b011a023c0b28a51147a48e452688770fde482451a83ab08b6227c24287f1049229643ef87c30f8a15740328ff11d422fdc51c4877947a116c0b28a51113e02bc056808d0116023c7788d7710a2214c4698877192a1e3c3cd9239188630fc5268a490d32194c919860c9de3298451e9209146a0eac22d816514a227c404f89b10f9a22044418e11187e30140c986770dda10ac7788496a41302bc05691eb0fde482452e8caf8f3a215442888cd0f9a29845988caea47b02b405482ad04220aaa904ca3d02ca2944621816514a228f48f587ef075e21a422d889f13e2027c4d883772412295439087790ff61ff43f88a5924461e7c522923d14c233ec7088c3f11fe43fc215842d198d48f6045808d011e05945288a3d247229343ef87c30f8a15740328c610cad019604580652476005c168817aa4770234033896d02f20b4a91cc69f187d48ce2588504a447059405780ad10aa21443ef88d2a413227c0b280af015a1e4c42a88511116234a8f5cc49147947764308a60a0d306342494fe988520d1c1b44b7998ea0cf2348c8d9198d0e5645381bd0bfd05963488a6102ca2de430d8625149229142e78cb71a4e0e5265bc42d0dfb19f4442439582ca2de430d8a490b9e32dc532869114c21bf452e8bfd1fd2047c37489f1013e26c48348ebb11ca2d1c47f892b038647740f588a514aa0c4c24b83c5075e28d41ca8a3ca0d305945bc8625148a186c5248cb714ca1bf452e8fe90d22298408f86e9013e26c4474892512e6331c0f59015078a0ebc51a8047147a41a452a83958f260e52834c77f09ba47dc28c50158856220c17584989a4f19ec26085e896f332dc53286fd14ba1a445308165015e02ac054808d0116019c032808f024629241bb92230e2e293434c86690ba22de461f88a7147a043c1e6814b089637e46934b79815602a45bc81529fd332dc532845f0dfa29747f488a68dfb1bf40b24feb815602a4032815302a2031407446fd8c4e234437e4fe9996e29940b2808d0116023c35c86b514920ddc526861b244532de4658cb69ae70ebc1c54ce591d23fa265bcce5196e059437e8625148a351e2628d1899cb1a4453080af015619748f5871a93731f346d44997815e02b44068d4682cb1a445308165132e29944dc8699015e02ac38d865d1ae628f47f585cf146217a480a8601093a17ac44288810ae20bc46728351221d405607b8d73147926e64cb8a6502ca3fac2e78a310d22298405780ab1a3a28f44dc871b0cba35ce45c8473241126e64cb8a650d222984046808b011e1b148f58a4d20ee14540aa8411185248224cbc1650dfa3fac2e78a310be61a4453089f1015e02b4055809f1362265c38d8699114e228c3f7831f10a621543e68777137218bc3c88d570f3e295451a885f17fa1d0c7f1889b11023e8c68e85ff043a41a404480f111f926e67f58a310c461e743c78a45146a21e452a499782ca1bf47f585f3192a18bc2e7869114c219744f880af015a027c4d885eb0bd222044cb87cd14aa215c42987771aae1fbc4dc885e9adb08542074caf90c628e20b2c1651ae51af61d683471ad9059651883c70d2229840b2867b0cd219f47f585cf14621ba44f8809f136232bc51e80f71a3a180439992330856018c66388f7131242ac42d908f09c6405404284570d7a0e2c91ac31d1149405604f89f11362331c855835111f624f45a3909b164e0e2c0ef901504a548ce07b87331a3a1a4453086e91106027c4d8923305d6018c5a38989246a1af40ef923788b2124a91ac9f1013e116c8788492a46727c404f849108ae116c22c909f91ce262435e4caf9fd6173c65788cb1fd61a445308a3110d2022c046808f02ca19a4526865d0b9e17cc4f8809f14ca048c7d187050c5e48cc0e191dd164e229452a83130fde1e44248909f08322dac52052338d2229840b2867b0cfa027c4d890df9d762d1a7d1c0f50d7217fa657cbfd195d23d62cf8fa2838727c404f845d08be2c9a0b2d0df1fd6173c51885f30d22298404f89b111a2232c52e8a65024618bc2f580d101b217a4442888117da15c417888e5168e248c0b281c323ba23d452a51dd93e2027c7d08b2722af117460f41c381ea1ae48e0845f0385437e6578feb0d5e173c4f8809f1362455a7f5ca4921be29744688feaa1bf28c41e38a490d2229844f8809f011a022c4d8808f21be1a6436586c114ca293433485d122af17ac2f488a3097e) (ReplayFast.packedGroup 6 0x194532899714ba0f1c0b28a5103d2230c53085b9008a4384099816514a227c404f89b101b219cc7e78880989f0194532899714ba203451c816514a216e405780ad10aa214c3c987cd146a0f240228281044e32c42628f37246128e60328a650f0a29744cbc8c7132d16e60328a65047e16e43bb8c4e8b73325451e8a3902ca29446318a45047e32bc3ba876d09a61e4c51a8241048a011428c85170b7212e46898cff0261344e4f8809f136203cc0778b2899ff05940f48a5099d31c9c0ff8742995f01944068a64992b0194532880d192a297411f878f0ed932566318a45192a0114137806514ca0f1c434816514a208fc08f81e9026203b41cf839b089a11cc1f38493148210648f84c95811e02340458a35192a3f540328a65078e0594528823f03d232bc1cf80ed231d32be0b28a51089a11cc7ba8a40992b08fc05680a907961e4c1554c6380ca299411f891e94730e9c1da8d231471247e4068c62919b2d0c33a8cc690ef1ff4452831b19a114460768bde86ef0d1c71a40ab8eee1e6c6478a4480cb02bc05680650fde02ac6578a350a22292405580af015201a41bb8a450c3a1e6c85e91a10a710dde0558065119a295439088770a2229241bb87ef015e02b464787cd10a621ac42848cd90ee0dec05585111a9e29241bb80650fde403c5228045098a145c2698ed68a23019405587ef02ca294405780ad0a2228c44668a45192a28d443c891f14a932564668a45015601943f78877015e02b468a8a550e421dec3ce8cff10a225b610c87cd0e8523360b28a510a2228c40f486a510ee0194055808d0116023c466896d079e3f5465a867323b923360b28a511a2a29544668a610ce61bd24b6c5110be621dc03280ab0fde25b4045879b1a42006400d8b21823646624b6c5cf02ca294435287951bdd144603280ab0fde144452a816514a202bc056891f8f1e35244288a610c631f3465245118156059452886a50be602bc054808f0e9634c452286290f36048e85e90b50a7102ae0b28a5114ba247c52a889f00ca1fbc3f88a5924461ff43fd887706f627c404f80ab14921a94091851112da1be4590811f0c6214342de8973192a23fa590c16514a202ac52486a514ba247c52a887706f601943fd87fd113e1fbc3f88a59244614444b686f91642325622f8c26964327c404f890311ce245c4bb90f91f7925b63bc816514a227c404f89b103ce07a40f1890311fe245c6638fbd0eae1374522879f146a0f14870451182ca29442e78eb8815705945288a5d123e29543bc8721015628c40f48b210e8214442b78f128a2305945288a5d123e29543bc80ab14620f1c0f48b21172e335403287fd0ff627c404f89b10a221aac450808911fe125c249894f198e0cf40c78ce88a2305945288a5d123e29543bc80ab14620f1c0f48b21172e335403287fd0ff627c404f89b10a2225b46634511923e2954390816514a229743bc8b210e8202ac51883c700ca1ff43fd89f1013e3bc43f381e90df240842884b2182ca294452e891f14aa02ac51881e9078e01943fe87fb0fe21fbc44f89f1015e02b404f87cd0386214c469887d06fa1f744c6896d9de223fa1bec2eb05e212620e1c5730ada1bea055c065123e29543f88a5d10ee043c0e18d2b0155070e43b810f02ca294452e891f14aa1de403287fd0ff61c8404f89b10c3e291490f8cb11a260bbc45081c31f3a3c645a340ab8e4202ac054809f011a022c4d8808f029605441be80cd07a23f5461e8a35045243f47e2836f0ae2109c2148f0a923f297403287ef10ee0594528889f011a022c047891f192a29245908d2b12da11743fc831314b2125c91181e90f2628c451a810f1ebe0df46c4496d992a292452e8b211a560594528887713e2027c4b688a7180a1a643558089129e3c0c307860d146203b427c81e90262291424b8493008a3306174833c92db32545248a5d08aa290422f80651142059452888770fde247c3a589f1013e26c47ce896d198229142628f191a86239c47f899f198e0bbc70b8cb09a8716e47fb496d92da3e5c522496d82ca2944046808b011e13145cc8f4b10b2216c39187cd220617b452c865f019a29343e287c305a215744b6923b022a032a590cc95149205945288a5d10ee01943f7891f13e2027c046808b1362023c6608a451a8628c40878b211a261134450845f1f3a0e641cf83a1079a0f4411f8fd5146a43841148eab091609fa689c4c502ca29444f8809f1362344c87185f10bda19d442c88a7180a2e6435582ef1ead344e262816514a221dc4f880ab0152027c046808b1362023c0668149079a0f447ea8a35045203543a28d130e4e229c60288dd0d56240a590cd43146205945288a5d10ee01943f7891f113e27c404f89b108ba0c4c18e8b210f2628d41e290e11ebe12448998219045208742088a39079a0de40668865234e3d6a6a1ca5d192a29246608a4502ca294443b80650fde0dec44f81e9078e2c843c98a35008a04cc09880b31de23c346a1845d18953c363548fb69de305945288d918d5635f622f88a69a8727c404f8f0c998301943f78f96992b297409181650be601943f7889f16421e443154b21a446237a48fc7770f0e4892032c87700ca1ddc1bb8a49192a29743c38779024628d452a891f18550dde3bb806706ee2c8452e8cc114aa1df451a83d319fe)) (q (ReplayFast.packedGroup 6 0x3bc277fc72123a9322e39081d71916397436e8aef1def173c80c4c8b8d320d1c2268a5f144e279c6cf8ad123aa2bbc36a8afb0cbe17446454e9390d221845828e091492218c5558c1d100e075c7498e5d1b3e3bda749c69910c621845558edf0b562bbc3e187cd1a623a4a77bcc1d03ae201c1a383a308fa026c19587c50f9a226c54a879d1b3a36ac3d08ef1992e29f2704c44d10c2297c51389e710c62aac23d847908e639745688813082638241a488b515de1a6436c85ab0b9e2bec32f8c8b07ea2c4c15787ca9d7f11e475f4eef88ee104c5684edf8dba3b1640e88b49af7218445c8d7b0dbe397275fc81f116d3a4e57090d314fa1e8444d8a949cff13d43064e6f90c22c344648e6f1cfe22d41998e9310263972755c4e319453a4e4648e7f116a1fbc22688611b822bbc4318aab10d211ec0e48477149236641d18e9316ce29f2749c7210c4e1c742e58ae109ba1dec3ac4e7f90c2370457785cf0e42218c55586cf03ae397423c84751b32217a737c861119222dc45c86cf0da2205472ec0650026005400889e89cab019434c886115de173c5868397073e0f4c43a887307aa013c72e8ca100322b842858e358a6e14e42be84ce9b8323246e08c029c131b744318861155638247818e179eea29f2704c6dd10da2dea6f7c3250555370603286190d96183c45a860d1b13074c5c54d7b8dba22e445f886d232d356e02682aa9aaf0cc451e4d4f822e183a51ec0651479352603286df1d36004c008910b007e00f41cf45f98efa17e2629c34f18a5350e1de91829a5f0f0464b4d1b86b6346a696c7a51cdd1a4e3e990c68d1f1a3c03986929a57175c7624d2990b6423a037c02500dd273601289cc9a4700e485d4d21804a3c8a68dc89f06c5345601b8efe9a270d2484b4d0593b63c1a680c3b9231533761db8ef6940b1df45024cd7894a3afa65ec5b31cfd32ce3948d04995f1df47f14c77902244d24ecc0a713b131a601c9090989f205c3ba47af85ca1eba60dc3291efd30662d49232974703248494a6580ca004c0088015133529866348a5494bb13dc73e4a598192306a52ac065002200540098a1c94a307541cf4a49957e218455e4a45952609845854a4180ca306251ec0131d2528d658d8f7315dd28c61a78bac93e3119475049b1885223ce1d188f2932f255c59348df83c63372251c473072d0ac608783cd073502b600c817a811f037c777815e811b1aa461c408b8a261bac650406988b63fc2033c2ed05d209fa032c06514ca019c463806900ce0194532808d0116023c05682b11faa265c63b879d195e2952158c86300cd059613c851a815b2184033406980ce01a468991dc80d3019c03288c714c9019e0328a6500d2230c03340ab842608da04fd15d0865019e52e8067078a292451a40678946298452488df00d232cc3ed87d90f9e29640568e5f015628c41588165146a0d6c41688390f8a27c404f8067136222145f68411085a29044728b4705a22444475823706f20f3451e8fcf148a01246ab8791234a295406f82490be21cfc1404165815628c40b28a5113e2027c046808b1362023c06680e30ce632dc2f582a3198e3c6c9108a4c949302ac51884a314c202b415887930f3e0f5c52a8a450e42237c44284111732131410c89b38be203341bc44a394c20234045808f1faa10a40b28fff14a102be16887c4815b32cc0328a65015e02b43e687cf20aa2142158ca5d01560194532816514a2027c4d887770ef21e1472a878714aa29145308a351af6335c63c891f09f213cc12d8a49136602c43398889219227446888d19085a128a034ca5d00ca299469480690562298246fc1650ce62942158cd13196501a60348a5c8153113c680406980ca299405780ad011a022c0478d1b14b201a452a8ba3101a1e4c4298a350f9a21946978fd480d332f4522874b00ca299468d8a590e460ac405780ad01520234045808f00d2219446f8fd51a2a134c62784f10eb2133c3f7853b10a61e7c3e68cae9a2b02bc05485390a661e7c25a8d51146932f60328a651a36296439182b1015628c40b28a5113e202bc056809f011a022c4d8808f10ca237c7ea8feb19622e6411483bb0456088c3e68a35113a214c1e884110fde32f451e875b09b60c3c7b381e3246d344e0328d5b14c933fe3288408993b13946e045b989261264188833c815702ac158806514ca02ac2dc8a550e42218452e83c70ef2346c05780a919fe291464e874111be12d429d879f146a226c6964c9d80ca2994461808d0116023c3e68c9d113a1e7c4328411146a3f54114920099ff019453280ab118616e452a872110c229741e3808d0116023c65884c50f9a2274432841124363f52055c5b914aa1c840328a6514c233fc4638d5b015631de0328a65015e02b442a880718ed33fe0b28a510ce616e408f806514ca027c4d8808f193629644038cb30f9a1f6c3ec87c31a4a1a6465b8b4712ea448428684c5246618cc68c860d149132ce0b28cb2995f226c51a4c4f9492173c269816514a20234045808f1492142c2fe84b11dbd16e62dc8a450f22313a64ace090bd1313e62785b9148a0194532811f101a059405780a900d21dac61084f30c5a133c29d4c63868e0e22627c065132e299251cc0f3026116e60328a65132e297462788c314c216e451a87931af648ba2dcca39189e) (q (ReplayFast.packedGroup 6 0xca41908a9b249f0a941b14f1390c6218455588730c1e41545538117022639ec1688f12a47b21cc30e860d09ea183c4319055154e307455687ef10161f047ea8117039a074c54c840f23e32ccc54d51dd90e6187430684f109ea183c4319055154e04340848fd5059a39ea7cdc06510c6415455387cd0f8a218455587db0fb221cc30e860d09e213d4307879b0e4228dc4df89ff10de213442785c706420bd42af80771faa05fc0b581170226074c663800b153239ec20481fd15363c6c671487180ca218c5528873153a1dec8ee87cd247a47c4438886d10ea18840288f9b183218549279253909a49462d08fdca49f218c3bd9055154e1c8451b89bf0fde202c4048fd50eb233440d6811709b6135c54c91a516e93e6e4319055154e21cc39087c30f921fbc4058809135a3f543ac8cd109a608fc30a82a9022e3e6c54051f190c62a74552877b20aa2a9c439872123e149362f485d1154148f64318aa5153a1dec82a8aa710e61c8430c91f18c1a134c60c8d16a3bb218c5528da915390416082809090d721c4435871490e7218c4399055154e1fbc34c880711462ab2899c363153521ce4319055154e47c43e687c30f8a48f42d591dd1faa0754926913315320e6443983d3109e491e17a8344a267218c9238aad0d3244cc8a6ce65153544ce4319055154e47c43e687c30b5647747ea81d1247a21845559133229949364319055154e47c43e687c30b5647747ea81d5247a491c556869910de0e6461f8a98a3bb218c8f887cd247a491c556869920aa47745535249817e057a923d13310c6218455588c7116e354c91e52458b9e174454f86d5154148f60eb886320aa2a9c3e187c50b560cac7ea523793721f1290dc875055547c6899886310c2220455550b58f1e48c282ac86323e2218c85a88c7171222e44068813102a3f5482a81d3039e173c2e88a9f1542183c30a865b2413187460c50b590c6218455590b52403490c55150b590c648f4431886115561f3c3918a9d098a42d4552877b0e8142d64318a9d248a2a8c43188d1246e480455688611556491c54f9209216a1fbc7ea92491542486c0bb924b9ad22a6a90dd21b0cb549263348c9aa48f218c468878f246e48044308aab18ae18647ea860f038e48ec38c524590c6218455592438f9e3292920c25b055148fe0898175019548de431886115561f3c91b8ca5154548de9008863246e1fbc4088aa5247e2a7484884d309ba394c54f523f90c648f6468920110c22aac2e586230e2a48ee32e8c9aa46f218c4689201155a1e949048a9f0c3218342699237154a1fc48488a9d0b961c543cd806510aa213419f8c84a46f218c4308aab0f9e1c8c63b8f9715022a7426287890e8147c689991f0a46709a43b65201a40244ce4318861155619cc551866922662a843608a9ea463075c3b6876b245f16bc520522590c62184555865d0cd2194c5504b5180ca05e40b881770ab615542ae8fd500ee268c1668b510f8a0ccc74292238606101a910c20b0579482643188611556326c3d292090cba44cc4318861155619a45508653243714f45c6520990c644cc45a8aad154e17cc4308aab0fe22a943c7876b240219743348aa10ca616a425885610a06171c3118714a403218c8f8c86119362aaa8f5c863226622d455688a7089a47725a8c0650aba15540b8817900ee2d4404951dd90c637248cbce77153544d63e28aa6a267218c4308aab226a44cc55688c90d9e1b4436288b71faa2a8423a866923072fb454d51338d32218c8998aa523061e6c6988a9ca3171b0c7ea51838d3244d44319133154a218455588d12316460c8cb884d0f9a47748f58fd4a3bb1b0c8ee51eb90c6218455587cd0d8e477655091d38cd222028cbc86310c22aac1929197109a1f348e98dc924562a6a8e9c863234f378c553519790c60d04540832306420c94439883d072e1f1454c8aa7231f1fc45fb51838b9e21543cd9182a317173c2e5918399422a72899d1350d32173c899515d914e228c320831f0b32323289ac69910c6329c55685b30da220547ea513397623b5a87ccaa10cd23462736c7231cd9431e2ae8502a177137461750b58fde203c8498aa4a12f42f429c84ad18f9424e26e90918ef630ba847c79b0c4614c282ac33310c6307440688131b1a3f5423b847b1536338c54c500f95360d3c54c4ff78af215827f5c69b0de53f8e1148a849f9f0e8c1db8a829f6f074c23e4f7f8cb6194c0ce817a9eb701c434b4f37819205ea791c0651172362445a4f13953229a454d8f0d875a113c7ed4f0780ca004479d4ef18ce619a45794c8b918e322a777c5d304462cfa749c4470cb6194c0ce85830d2d39be12e83969cab036c1dc91d29c1307dc0fc819f009a053a6e4c065059e37226bdc1a50895322e4308e6f160a2c343908a5f144e218c5558c8b116e22e42d988150d3235ec72e8aef03aa072c36d81d10b9e2bec32f8d3115c2382472a8c9f1a2234647a98a7d019a03744e6862906ce0e840a64e5590c239740e881d510c62aac1a38349157e2b4472a839907a6103c10a826c9c13173c20884091d9e2b42645c861160a218c55588691c1229246458eef068e1c842098ad108ea397440988b50dba47545774c8b90c621845558869160a382452483471d262c4c64588b50666204c72e81d307463bdc577860f0c42) (ReplayFast.packedGroup 6 0x113445386b5114a1fbc60285d117f2222c54e8a37137e27fc185832b164e240c47689650f0a13142f485ed0cd6261489a8f4b1962089c39287211f0e13b406880470a2d44d63e687d322693e2e32b808f155a2d4e2268c329117222c0478aad089a35da445c3eb10ce3e2c54f925d1546023c556844d17f22a84341888b24c62a9c3e2832b1faa2d4c8a65263a3be2a943c885cb24c3233c426488b80ca023c556844d1f162a7c5fc8aa124ba2a8c341888b114e1a6432b85cb1672065c38d525f82e2103292ec08f155a49562268c26a06b0b243e24f8ba4aa3e2c30f8a6924aa185c0478aad089a3f540eb81d30c2a31bc27c8525154a35dc1f58aa9078e2a8c0478aad089a477c55383eb10ce1f7c4288337206949567c58fd503ae49527c5c08f155a1134199832f06563e2c55291df154e1f140478aad089a477c55383eb1ba1496e3bc8aa4a4b30c94428525583a6183a927c79f0a7149163f88aa69ab71e7c6ad518b83ae45360e7865696a7075c8c5408f96a62a6c239808f15313aae20c851496a73aac5a986d915421b7454f85d70d321b3c55190050bfa491455388b3229a1c8c42f835506ae495492792578cbe349292aca37137e27fc3e987d1198e2d0c24e865f1a31493e4df89ff0e82127447089110cbe037c2f5408f86f63aac5a986d915421b7454f85d70d9e2a8c04d81d70d3211f41f485ff1a3a03e407d8f9d0cbe17ac0479076a48b3aac5a985ab11661f0c36c8aa10d9e2a8c3e68dcf0fbe2aaa5a9ceab1166075c7ea832b08ea2a6c9228aa70f8a1f349278eab03ae3f5419588b3248a2d4c5535245a47a2a6475581d71faa11d454d834f248a4522926c7cd24553aae1f58aa9246e495491e8a99075e2dc41f58aa9249a2a943bc9255247a2a64390844d146e26fc4ff87ef06661d647ea84d303a611dc30a8a9b153e0d3c2e78bb51d5549565be9236a49b35fc91b523d88f611e47ea516d8c8e19040dd916ca46f0fac43352258d9e2dea8eec34f172945361f58aa90eee1de49188aa4a2971e7c42b4d5f9abe0e7a87cc2af0611415619f8852a00708fc6684fdf953e2a6468bc5cf19c52d463918cb090e71974341924c8c631e2480143eb90c60fac3c79055154e20143b68c7910e63074556863116a221b44688aa30d4a2a7c62b84ff0c1e345c3e687c5065208547ea8f9b8226024268bc86316a223445518861194a2aaa5a8c86307d61e3c82a8aa7100a1db44308aab16a2213442a87cd0646345c7ea91dd1101345e032886320aa2a9c1f588050f1e2d444268e210fc618c43b68c7910e630745568d17154205ac32d8657001612c43df8685034e10345518a9b0d4a2a7c91f809104b60d8a68bc6af0d3e2a7c551861903de1c725a8c86310e621845558b510f9a3e6c032886320aa2a9c3f08e2107d61e3c63c85a310e612c42af8d170cae05ac0b78fd5190e268a68bc8630f9a21843778aaa96a3019443183eb0f1e41545538c790b4620143b688730f861f1442784b10aea0ca410a82f51836157c7ea809100ee2d4432b800b034e1024438c1d3019518c643183eb0f1e4154553880510e22a7c62b8f971a2e18644368fdf10c621845558871153e345c30c863115453c4e3e685b71099345e0328d1710c621c454f9055154e0fac402878f18f213fc4398c1d155a183c08b811303a62a6473d8e892299345e1f588630f1e21c454f8c5720aa2a9c402876d10e630745568a411faa37241348a9b1cca2a62438c86320aa2a9c2e783eb0f1e2ec463c43eb90c621c454f9055154e21cc60e8aad1a2e218455589bf146e2a9468187ef184e113435286730b9e1c844ff885f1a3234444408885097e452c3e6841107d62a843e18a9b16a2102268bc06510e2218c4399055154e2a8c4688d17153a1e6c31185cb10f61c5438e81a31c42213442b880b10123f540f88123824638fe032829f009d345e4318aa3154a3c4c71f8fd5035a36a44318861155621c454f84c50f9a345c91290f89a2f218c4388a9f154a13743bd9055154e1c8468b522590c6218455587db0fb22a9482a8aa710e630745568871153e3e8451b89bf13fe346432e867d0cae331c5a888ff153647ae2338c1e9c7f218c4388a9f154a41545538873183a2ab44048d311b521abc3e68e3f15414776439886320aa2a9c4308aab0cd248942ad8aa09e27218c5529055154e21cc60e8aad10e22a7c7d088d1146e27fc185880b23d61abc35c88ff246e01944318aa120aa2a9c4058aa510c22aac51b89bf058636a43e687d90fb61f0c663855502fe01da438c86310e62a944308aab10e21874307860d09ea3c4c8ee923d1fa94776032861d10c61e6c439860d09ea13c478991dd20aa2a9c40587c50f961f8c3f0855f24aa2a6c5a8800b08194956789886310c2493e9158aaaa3e30f7471651dd90e6218c82a8aa7183a26b48ee92551faa0b3c1948321153647c43df884f10de2344927525590e6183c4318861155648f60e688810cba19a432b8aa0a3e3218c43988611f362aaa8eec87310c64154553886115561f047cdd22511013c4e439861d0c1a13c427a860f10c641545538c1d155a1f3478987c30f921fbc4058fd5022e044c54c8e7b05a247c2789c7cd10e6187430684f109ea218c3cd9055154e307491e87c51f3626b48ee887b11a22a8c7898fd5059e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45430a52ef8f263622976cf0707354bae40788111e0d4ba642a884d06020d12973c93311ed4b9636f81170ed21852971c55d24d54b861e58dc6a5bf13fc28080110081390e13380131042390a96ec1a103e94b6e00a80110026007296cc3cb17bd4b5e05981029ecb2fb41fb865d1ec9464e28b91930a354b561e58e6ea5a72b846798adca5a30f24022812ea59f0f240228280a59b1db41348a60a5971e643b752c988f23782963c5a30a054b1641088231e0d4b0e029862b029d3a6e74d8614a5830de40a481a103ed474636391d0a57f202c95ec34110a145d63fc9174a09f44bc82752bb9b3e22dc4098f0691af1a94339888511ae309a95cc6690c8d4ade423883906113bce2e88ef2a56b195c32981712567155403b4fef8852087c2498b3119320bac878818d1fdd4ac61ea83d3009d387e21d8e1ea55f231460152ad878e0ebc53552ab878e29e2852c71f214a1c527f5c65f1fd53bae3b68eeb0ee14aa620c845517da48ac24984910cda19bc90c8b4721e10b361668012a54f208c45b52a5887a10ec03b52a3878a2a22950c4dd0d5e2b5a646c8a5180a323290cc2f12431471617691c4a53f0eac1a8824122254a76404880b00214a6e3e187c9065a20247e052998ef21e1c5474f118f0e2a52032c0651e21002e032800a888301942204f6d80ca3db279dc0651e753b760328edc9d1701947454e8980ca3a22740c0651d01004e032801280230194008401580ca005274dc0651d3536e60328db88d1b01943464e2180ca3882641c065190532160328c849673019459c4b5980ca2d62027c065009d01460328050971701945c5407780ca01da5aac06516a94a5e2e985d516e94a56032840708120b240b88076a5271de41158b9705e20d9a948c791101e4a3e27b876ea51b019451e8011002a004c020876ea517203448f876b09ee2902944c7210ef21d0269ac3d11a69483e391920ea50f0f4477c40cf8772033a942c8cb18053efe03280151f7d365603286d90db63652941cb5b168e0d2c66e52818f9e36a293fc8b71aae0e7a93ed0c110b60e228b1c06522c549ee0d48448a4f31bcc81090468fcb01943f287c4a4ef183430a861f023120ae032807716b215443294829905220aa7e0c065002a3f026c4c06507361dc46c4876ca4eb16b4939c65b178a194c938c19d182149be23a8407065a22fa711c1d71c4549b669488f6a4d71f243e1832d05a549a60328013002200544c35267889e0ebc651526586560b4a860c2492181498e2d484b10abd49763428656a46f006c2ac82d4a3a301942aa807722fb1a1489ac16b0cad3cde3cb876c975f1e645d74ea7822a0e7a6f0c823117d31c632f85d11bc130460e68f36930b0fac5548a37137e27fc226808f155a21cc2c58c110b5616b42d48c71153e18543068ea7154e156c55085d1114a229c34f86b51546185c30d8a9d14d213142f4866b226a1dd455287210ffa32c490f82ef130944d6076844d047e0e4c54c83b507153a9e4398c110b5616a46388a9f0c2a03b42d683eb1552023c556844d23be2a943ba876b047e0e4c3c98a991d4e0e2a638c873182216a42d6858b07d62aa40478aad089a28dc4df89ff17f22a842ad8aa723be22943fc88a7154a1ae43ba876b164e08fc3bb87931d5233ac540912d21c22d1a608d23710e6023c556844d182244d45508c710b6216bc3e18653154e1a0c8ef8aa3154a309c2808a9e98e33044439808f155a11346388aa523be47445534c7198e22a7c2e79135154221cc0478aad089a203c73e8a9d098a229c2f486991c0931c603291351542304491b887301320fac554808f155a1134369865318e2196c44c8b59080a1f2455391df114a1c8c55287ef1cfa1dac2da8a9d1092487c10c8308a26b3044439808f155a11345fc88a5114e2a7c3f7869f0f862a8c55391df154a3e2e28085c522f93046439808f155a11346088f8b0fde44d455088a70d321a7c2da85c5154544d691b8895011e2ab42268c330ca53e2e0478d591559304691b88950f9a21cc0478aad089a0fac55485af0ca62a845fc8a9f0a0213d45528a9d11171c84658487387d6219c0328c110f9a21cc92e8a9f11162a740478aad089a13147c585e90be2229445385d1019a1fbc34c8aa1226a3f540e981cf231648fc30a865b0af22d6425885611e8a268a89ac873011e2ab41f58aa9089a222c54e8f8b114e1aac45287ef0f0a13142f485f10bca174c2ea8f4f18221f3451b89bf13fe0c2c1958b270f8a2d6c553821d23be2a0463b8aa49f1730443e68873011e2ab42268a37137e27fc32e865f1542462c7ea830b06660cac89a87c51e562a9c45287f7114e1aac5934c1190e60fac554888b153a023c556844d0f0a13146588c950e42197432f88a5114e2a9455087ef0dd6462c8d58a41182121ce1f5886700ca498c4398aa11546222c54e83eb15521a0c8c587851e9632c47ea8a4104321c8c39083330656085c5538aa51f161f143e587750fca12c40b789a2a4c721cc5508aa311162a740478aad089a0fac55487cd246e1a0c8c58fd514820ccc19583250f8a2a9c8ef8aa50eea233c26988530b6e46aa439caa307d6222c54e808f155a11345fc88a7153e1a649318fd503a6072430a84d310ce0fac55484c5235621cc2db88cf0e3546ae3c291aaa4c7023c55683eb1552) (ReplayFast.packedGroup 6 0x397400a8013002239a29cbc7751b19398604c81cf1a96196a446cb4d088e4eb463e80191cc24edc32d939703ae120c1998325111a214a9dbcb4d18fa4eb4223844d096a1ddc9fc93b727f94ef634c844d27794ff65a68c7d088e00649fdce610cb54fe600c8e610cb64e5e0eb88b111661b6497a80149cc306740e7817a969f0b245a74b4d969a398422387c9080a1962722ce4500212d367308b4d088e4e5c9fb93f9197a194a9fcc44714414fde19987c2a7c32dac9f08652a7eb00442d59164a7e700744d28d3113354fc65898abf161a32a454a53ef8c2a18343108ba2a7db2bbc58693eb9a622b827c7cab31f1e2a229f4cacf15520d241fb4001800226da9f3d389158a34745364fed86923fb29f2c14b071e054a9f1c09b08f94f866a584af01293f8e7f18a9aa48b491455253df95564f76577837714f94f6e5788ae321762c3a9ecc6d3002a004473d53d795363f8c9ad53d389f60102382c7030e0a214a9e8c4ad0a05046e064811aa7972c4c9dfc7f116194e46294857d0b9939869c884472796194c9cc88b10d3221949df9397169a211c4678e610936005432c86d3080a10040b8898527a213243cf807704720c229e8c44d096a1ddc268856327a2229c9e953d59a622bb29e9c9eb15e22c3c57193c71b854f4622687770f26229c9e7cb150e464db2730c447099a14ac32c81791cf639829ccd39911394f2e5a693bf2796113425a8777276e4f362238652a797111c9cb84b50eee2cd400a80111cba39a673489a8a77f4e44223939727522d34226809b06660cbc23a846f0cb2194c0bc84010126126c9df8865113a21844c2877527864f2634c93a9096a1ddc46786e5278203b402d86110a5613442b193c79b1a41ec45393c5806a2c5458387450d263e741118cc71e362d0c05985eca7870eec1d18abca783229c6678ac0a77f12d434c93bd8eee4e1a9c8c447272e4e442418447272e2cd4510c659002a004451084cea7770d248ea53b995b22bfc6988ae6a723025c2238b4d0cb24e4432993b908fe4ebc29583250666026c9d693a9096a031c3bb88530f221e7c4678d8d0dca18441c78c1100e2066c11b8379130a0d8c7f18744a773025c45880ad913a21946d9819b015a133a9c8c4472772194a063c0c727214ee61928333275a12d44298777089a22c49dbc699270d4ed65718b0f276734c457853b195c62c6c5878e751b513de65688f7915554ebe26684d1003228829d6c5290afa13429d5c57d10a51126039807508914ea628e84ad09994e9e5568a97161e39d444d53a58c0a140a9d1c5cd10a54e5616582169aa311d423b8012969b4e546a8801b096a111c26686530f22075c00982cb14822d329d0c40111394e662008658969b46245a69398a73f2b3c6978a6ca73b0ccc19587c4a72b006c9ca84cea7374df458c53999b1a1ddc3a2539580e615dc9ca939783ae073c32a5395802e05ec32c539388f611e40095391833205ea9c7cb1b162633f45864c37869230da9c6c14f02a2067c074538b8e521d6a9c4c5cf158935466a88099002e006c267807302f6111c32c5387914e4dea9c2cb151a5a2c6a9c1cd8d26fd4e0626e8cb2a6ff1d146968aa704522a429becb1123be2c2a9bdce7116354de66c687449f733ee4588537791961c526a8c01b1aa24dd63cd84cca6e72c6c9af8b069aa3006c25a8777099e111c26680750afa1e443cf8d50a6db4db45564d51a312026c32986990d861b642d98d50a6e308643a24d519b1a11349b58865130a4db49b788a90fe23544548536f9aa22a3a9b6cd51152d4dae1a2936991a6214a9b3cb0d152a1d8c555536596362bbc3528b04a6c72bfc3528ae8a6c32bc48ec8b06a6bf19cc2f4535d95da1a94581535b8e461d129acc34716c54d5e21e8076a6ab05c40d2840ca6a72dd41c2535180ee1554740534f8f8a1f84710934da2c6497a9a5c32f09094d260e680c902394d1e586866915e94d1611483b70501118e3bc8cd088c311842318b26a687091c3fa875aa5e7004c9795341898a33ac777cb991ea617c477785e8a67f2194556533d9012202c783533b9a3217a42e88ae4a48308c49204c6b8b9631aa99cc35710bd4cde40b88bea66b18343078501021a3c1a770c1591dc14b2e27c92caa6670cbc13553318dbe1b7451e532f8d9635fa753c10707cd390e0e8840f1c460be416a48ad9c861b7475388b1115a3524982c269073e4c143058e82a58b11e493f4ea79c861b7436f880d116e11e452a4e439d4e390c5e64ea7802e4bc4753847908f64b7a753d2f1117e1da47534e439c8622fc962848126121852721c47908f622bc72192df14aa025474d932d87261dd2995c17714c94ca6087861b0c26300c45a847b17154c9e48e815ea64b205445f4b6f902a2dba991c94f0b714c8612e839ea63f11e423d8014a63b09741ce531b8f324a3a98cc6cf22614c5e2398b7ea60f4bc436f9306a62b09649814e9b802a13ec74d528f90424a3a989c261175d4c46305839ea61f11ec986c10b073931564068c54a61715743e1530989fe0102962c11725894c1e97886dd00214c16981839f1d4e4b1497b803ca60711ec90253018852124a97fc5011b7211bc2388a54a5fb07a458352fb9aae1dc297cc775101e204400952f789fe1dd297ac32510a54bce008801513a9236e0f288daa5e3)) (q (ReplayFast.packedGroup 6 0xc44b389e9012a02444fa87210ce64d7c3a285d30baa01bc9bcc5f1031e22128fac4cf0ac602b443284cd088e45941ad84b50eee527432a879f23ea4de43bb84b5015a0d6c223886522ca133c2b1949d0caa13343cf93ad23ea4ddc32a949d22ca1ddc9bd86530d8652e44d48d2d13d152e6009939504c652d42e78d8d296a1d14a318bfd27e2009469687412876413452b8b090fb636fca5bc877169152d65748a8915d6463c55954b388b62af28fac3e90c6a1e948c4929b133600c44af896713d200743908d190b9e1d1433e85ed044e23dc0318cc710be25c48fa89ab1a5119560bb86c70ca94e569ca8012a7372af422d939aa9632aec22d8492a6ef1b149bb54af900e4d42a56cf7315d1398e04d8e62a95709a41cb54a9951e3a9455240ada6ea02b2a53d46515dd5176a2e8b0c9c33232470c54a589a632ca6d3c2491b4d528e442841919322a6aa50c41908522a6aa4fc10b1e0d022e5788f711a321374045549d8d82194aa4dc0f71dd952660de8b26a92f11545615495a7aa2b7aa49c8a329221fc45868ae923b22bfaa48cb1315d64764580542ba8562c4a9f9c01127e55236453948d2859523e51e8f07073952363f89484a917032401e4f4d9e9a2b4aa44cad10ce62b22a43cf7126e5521622a8acaa9030754a405483a6ba2c62a40c1cd0ca9504e6b494131591472e2ad91caa8ff0b3410b51c98ab64722a3ecac90d4a2b12a3dc3bb155951e69348e7725e551de2ad86c30ca551d632b86590db2352aa39cae91a3a29daa38c3fb07ee0c5c15e546f8db622348d84f8f958a2acc2278f8ea8db2ac46508ab8a6bf42849af8e5ca8d7098c1cf546980e205bc04982d2a8cf3b6452754658ce62b9a9cfd39f15354b9e973822ca8c717b40c885e8a8c30d3c55e545f94aa3a0c50e53e7a7ce39dc5788ac121a629fa9f3d3e7155d0316062803ca8bb19cc57f545b8f860cb43e45459845e085aa2bc81f28ab0b0c3e2545382ea0242a17d42f023709741cb839f07a2046aa28c8bf0ca6513e2d68d4aa89b1e7c266544b88b62aba807c2cd0f8902b663e80ac9a730b1c3e440ad815a34e4a11879f00e601d42bb94370cb239cc00b926a9a7302b44468d390f22403c22390009b3340042aa80972892195c0ea86c7019636649b5544982d605d46cc8076a01f403c3f7880b253a20246ab933d1f8229941cf944197ee442a753c39f072e3a9c01e502d8ca6510432c4d39a05a34e43d153cd80223f049348fbf1faa1064797500f888e1f0a6cccf45012133c65778b0d19422b82466c44f157d132e6cc900e815b132c63e93cd088e19640e888cd119e02b2466c4cb099a23343cf84b50eee21941b193d688c3298c4f58a2b15a62c645878a9715820d3c12483b310be1d142e98cf119a20e1410e8b5b0b3a1182a20c1d1018d50e656993db90ca0d8a265c8cd0eee50e42658791096a4dec34c93bfa8824e1a28ecd2d277e228a265c8cd2872147463e888d096a132c039807527b61a643bb937b1cdb4e1c736943ca7b71b043618d4b0d8e1a643bb94490f4619647399435002e0d0412e82d9066a1fbc45193daa89319646089435288f09a41cf451da8722334266852b0a3a14a43cf8c7d099e111c32c807300ea30440e886110dca026c2d9936aa88b34b45755443914e5106451942d0fe234b4586543f875e4f0c54c543d95a2119455f4e6da87611947368acca8772aec7468e66a87331f49e653d7a7ae2b32a1bd02d0996160c329543388aa2b42a16c455159928861148aaa919b22344668c7d23622dbc22386db0db22882466c4cd0a5614a4a1988cd0f3e50b2734c6d90db639a2a1ac01102f550ce36288cb286331f438a542da84e1ddc9db84b528594ede5688b17152a2afc1d9844f276d233644691b10db61b644668b6f285f28f48a2cf07073d233644694270eee13343cf852b0a3a506c6c684b518fa133c22391450ca6196403985630d8a05ec60880b1073e08fca1689e7144e297c5828b0d162e2a5457787451cae3464113821d09c62332a16cd2d1b5a50ae7ff8b00a84f1e44266542184524d6a5a6c885193636b2446c88d169a50662c1879b09a14f9636185b4a77b0cac1928308964311d436c8014911b5064257888d169a4ef45ac8b211cc30b243e44b21a77a22345a68b590d121a0c2c184d10f3e1e44296852b275a506425684af096a398421d94270eee50aca1084850036006423881f710ca03a49f283e7164150ae195832526f20c229decb4d0b0613443c8888d283212bc25693ad096a1ddc9de8e930cb61a140bb8405080201dc5a0942b26f308649bc542ba56e0c2497a8831285316d400a53bd911a506425784ad275a509c25a81d7277a4e7459288090029509e23a8477002a1b64a12c8130b69508e3cf84ca9cc3075c7305421a84212140e981d70c255086238860d0da6507e00993d8a83b1b54a0d8b8b116938de36c881d1c6d506e36a860ca83331f45a65417880a196aa0ac1d31e0d504e6818ac4a823192c45987c2a81f0ecc5b153fb803215749fd540d86c62b4aa05caad193e29faa04c68500ed501e2e78aeea80b1fbc3ba54039a322bbaa00cac501ee29b29ffc36327fb4e242f4488d911a2d349fe864b27ee075c63e801b197a00529fcc1d3039e032c04853b795a22afc5868ff515294bd619992f49cd3) (ReplayFast.packedGroup 6 0x40042948659003239cc03884ad0eee13243c9937b132e234c872809b10224e449bf49978d321b0c00a88111ff639b2264c699096a1ddca21938486eb5234451411b815a12bc1ba9001111a046c36c8b6f0029046e05684c900ea12bc1ba93ad0a524004256801b111a046c3c9899720da20443ba8323111e214a836c88f21c9265e44e882d22d21dd2264c4d10f22046e05684af0cb20dd4432887d0a52400434c849b111a12d43bb90cb0ac613243d1826f269210444cb801502361b949e2869920da4c8494380ed27562ab490e8a7ea0db363434c943f2782298c4f58a2b162a2ab4583874515823e743498223068e23dc8368368a78350fc9af8aa713be2aec22d93c72781046e34c86c1023635349af93b4932f1a642c586d30d86265ca4a8b0a932f265c5718b0f01162c1a9a4c0ad219613242b18075095e14a432c837510ca055480086990036223444e840705aa026c9a493c596224f8458c5349919e1b943d1869926920a4c94380ed27562ab45838e5514fd4eae9d588a3248a1fc457f8e5514ed4eae5538b011caa29e29a4c8cf1b1a1a6424d84b50eee50fc9a4935f14c627ac5158aad160e1d1456093c51f3a1a4c111834711ee331c46e8f1b01854d7e45188a70fe253029a4caa7162a2aec22d93c8a19702b4257837510ca14a434c84b50eee134428ec79f28a10dd605684af0cb205c4294851d0daa1b1480086d9002a1a64256888d102a432c9af87910f26014c3ba832904d24d24315840710ce0dd4208814b29714e3e2148d3aa6bf1a6425a87771b1a1d1410c935f09924fb49c3cd2d1a994d7e03b82c1067e0c248b188668afb0c8c184451d815a12bc29490010cb21a6444684b50eee15f441688470a3a4e1c20188d30d86005419a826926bd4e1e28e8791105a12b400d888d080e134403a82d506521dd228ec847105a05c434c888d096a1ddc28e840310ce458c26488d3299a1b0400a8d4d066a08fc696938e99ff097419a451d911a12d43bb937b080e1a6425a877719fe132446986c10a3a353267fc699096a33fc03b4d4d95ba2c246988aea99ff0b0400a86d30d86524a2bec0ad095e14a432c8171200212b44468d4d0f26219c67f9163086a15f4872881126ff214c1918774a6bf4d7c9bd4b1f875e2c7a9afd38726be472e61f8abea1cb00541a291f499ff101c872832119fd439600d82d5275600526a6c0ad095e1964800852902e222348728d4d099201dc8b1840705820bd48fa80149a9b1a6444684b50eee1e8c9bf8015068233fc2039163270a15f46a650e5815a12bc29484b50eee472c87253aba3ea0bd420350e5a1ca02b425790010a521a6425a87770f464dec9bf801527220d046a6537f896a53329bac2c1080d47d62d285b310a5439605684af200214a434c84b50eee1b0c00a90e523971e7c75750e5815a12bc294865902e2223425a87770f460d0467f938521ca0d0412e937ea1cb4e149c388a329823a163f88d99987e2aea67fc2c1065a4eac03b4529a002472ca2d8014899b231c6cf40ada6ea02b42668cff0a52508c2bb94748a5333fc44680ad099a3a14872942723ea1e8c2948d98a1cb462432893809b3312d4a3a8577254a3664a2690e49b3351d4328840f05920b3c3e08077034a43946cc93f499ff1334056888d1bba3a1426680ad111a53244038cff0f85532634c94c90aee4a52a64d1650f86329c4ea54758cb2100c3e4544d8db605e45ab93f49d0b194c2bb942323ea133405692b50592195c0bb86530ab6509c44684b5080e2dac18190e51d123a1400950e5a1ca268a4d0c807117d1336a2684cc932f3634453907b0e8a1d0417788a3248a0c7c4d087f1143e1f7422f89969343286c57f83bb08be23fc682894703ce16e2266c4cd0d32509c4d091f5096a1ddca28d36f279d50de58893e19bc62c2a9b7cd8d114649143a2936f04521fc4548537f994e0cd2266d427015a13348fa888d096a1ddca1b94c90f3e0b14203843b1d5f36349bf8a210e8939a62e78bac853709641cb829b042d2686056947502ee13348fa888d0eee268436c8e6916de004a734d47502e212d473482cb080e112c03a84ce93432234a2844cda84e02b49f086991d5e45944cd89a9099a378c4ea44cd815a22349f08eaf22ca47d432c8171012a024c01d803d20021a6425a87770daa1b1400e8e69118649fc26680e913f2434c0fb852b1341533e90e8a78a99b1a6436986c32926521aa65cca110b21d72a64c6530cae15dc0b88076a98f116c55d507f964e176c83f54c5a6b6399c3e78a20a72b16bc2d9877484cb4e541328012a987268c4c79421135128865108a94a983116c55c54bf95b6332c55849a182962682a1dc1e914ed4e06168840ea6bf116ca1d51f598fa47d429584cca5832c6c5868aef16264e0457051f5899a1e442678563015a2194266888d088e459425a877723ea1e7c9af9189258252fc32990010d321b4c00982cb080e10449bd851d285552fe43284b522ca133c2b1935f23124dec3298699292552f63f88d02a977004c9ca8e850646214aa37c01304c64e52960c88d015a111c3bb84b510ca4594267856323ea13343cf935f2312363429693a9166a51bca0d80130596101c329874504321a642088013272a098c08e837506e24b04a5cd42b19e62afc57790d314f94d7e4c7899b0126))) (q (q (ReplayFast.packedGroup 6 0x1174a8693630d06233c2e587150e36510ca88c6252a1f07140cb81f4aa1b1a6431a85f329fe1aa457f8683119e542e2e586170e2953fe4ed8a1b14a624246828f6706963cf2654c77719fa477c18d87f1114632cc2cd80371d52363431a8bc729fe28dc5408c69195240bc22a8ceb1282254c7c1885f2a13254400285470f6a1eec3e990aea9ff0c6c0e0859b006e1a4ca7f8a3311fe022422d8ceb198e24f406e802904a153fe349831b0b36414c22a90fd045253faa83d3e70e2954164518759205e22942cd81c12a073d9c4844f0f8ff63c3aa80c229241d53fe63487450fa225044a9849d215e151c5c252279936489c5c654fd8bce0dbaa7dc42919e553e60768130a9ef04542788040a9eb0f141e38a66a9e72b2c3f88acca9df462c5204e8f874253bc74754f18d8e195a083c107007953be0738378a9db1cac3ac45258c2a149430754eb833a196a6e5c41f223e1f346c14d0f89ba343c6e554e982de195a2dfc8e712ee16faa73c4551b070fd445282af1b0553860df94e0a9cb107c1a483f4a9c72a746988a9ea18b1cb4862501d848e4072a70c1b5026116fe28b85190ad216faa6fc23f072d53763f88d68a9b719643df840ca96752cc58c54d98ce62c1aa6bd4d115c1532623b847308ea0044a6454d58ac245929a4d34915dd534e2598092a9a319cc56c54cda7ea2daaa64c44d08ea11dc6ba536fa6de2cd26bad10b14ca3efc7e08d751fa952e636c8b7aa92b2b8426e8aeea92711c42378012a91b4e740eb9422a2d305e48b48b6aa90f13c425954758cae194c0b8855100ed489e32e9226a8b705e45b590b10812196c9f381a928a315e434b5443a16250ae0058408a8531c6c2978718a84f06a4206542380223efaa0cc7ef1e8950269f392b4a7ff0e7c4fc53fda73a37f29f3c68128114f968eb93e1118205dc32d8c190c1a18540868632a7c34e749d653c5a3ae4f14226939d114a23043f781d30f864f2660c8614a78b4eb44608177228649748589350a75b202c6e448c1802a3c1c46053918fae2cf29bec7fd11fd4dbe2ab8094a6b3155c00a4f5b80ea3d6a9a4d4a7272147264da8aaca2d3196c2bc916321cb1024206832b05a9418e21592191105403652b8a1f13be3fbc5894d858606112a6bac3b326b122f607691ce911b196c0bc82c50582010427d8849802a05dc32d40ad815a160c230879109a114ae306861b1b0911868728461111a46c4295452d9a322ba2295c0ad0b06118429688490d06418c268852b0c1a1974268879f096a4722424c447015a160c26784610a5a196c0bb8b591cc210ec341849b09a214ac28693ad20c6197444684b50eee1e7c42488650c1a101c17a82c110a600543f7858b279e22f45859169152522f66c6936f26c61d1423189fd0eb200dc0ff8d19201a17a2424c82d2692101a296c0ad0b06133c00c84d10a564eb422384611d26196c342852d109205ec0e28d74909322340568583099e118474990630a5a111c32d817726fa232c45e80148a5b02b42c1846109a214ac831865d096a14b430693ae8a5b02b42c184d10f3e4f1422384cf08c23a4c34280771cc2196c0bb801b0a564eb4831865d111a12d43bb937b2792458c20382f70a5a2124416871d03ea4f841e68396a7c33464a5a53c9a706500a9e3c42915514f16056858308c2134429590630c1914b6296826ca78311547a653bf95122ba45758ab304924e2a9d7d40317da4ff29d5cd1915d54dfe68c92da9c4b326455348498cb605dc424937f1c4a00529c8cc99153d4e169c5875f09ba2b729bfc5c527c92126424833f285123364668ad0964b201c592537d902622ec42285b4a6bf4d7c6cc5349858250a2935c041007a184a230c46121cb5064056505595862a1c56d8da71561265e582857d97da2b22296c3290af911862969055111a02b4326899716b2439493590cb17021a0c25685830cba1ddc268852b0f221e7c6c68699096a1184432936e88c31a6458385e91a4a175453f8b2308c12e0621d8b80a4d7415405689970d062d6432685830cba22349355055815a265c3418b5921ca1b6436d88c32722005440a9054a4d712d4268879f2162472643293fea2d31d8c5544997815a160c8b48697035214b43268699111a12d43bb89970daa13449bd879108124efa4cbc0ad0b0645a434b81a90a5a193432e888d096a1ddc2688791280610244cb5169815a160c34280770dfe1c04872906d0a5a12d43bb833f10a61fbc362869911464dea296d0e500360064056864b0d32160c44684b5164a2d048e4945b0fde41b486580150db607540e5916924d601c434b926b00e2201443284d101d214ac296879f029609b41cf93e6a2d31b6c34c82c916b2228ca4350e598fa02b2865c6d30dae0052836c6c30d8e0052757ca951a8629f2742c673156d39ce3398b008a3b2b745488aa7003e29e208dc36315a102b608d886102361e3c05684af0a521e7425a877710c63aba264ce851145046e05684af0ca602b42578019096a046c2648659200214a44f0889d10ca4ebc34c877711861e4428e4e6d959e11549be44c989921b1405684af0daa14a408d80190cb239cc0bf8073093612d43bb84d10f221e7c6c68745004a265c5688a2714be2a545828aef2806089c10e8671198e2d0c1ab91d4932f34b46d6942a899312d4056811b095e) (ReplayFast.packedGroup 6 0xf1429649818fc202b4a9b452d8dd2276c50d8a530d321e9428687770c6a32dc75d852d0be617d455c94c1114a3014a8c80851c261aec42d95031301546648487ff08da266442d9503aa362d1a296cebb196e276c50d8a5315d21adc35c85cf0a5a2d1ca8f892712c60ce422e8497114a07ac18e82831d9304a409385ed1d92473a296c4c70cf614b2290c3590f461ddc29089bb13f628cc54a9503151a541e8b78ca510ee1f6caa25503aa061ddc43b916f0dd228cc4fd89bb0d3218d41d78ebb150654c42fa8c052a3e2a22a81c6e9146627ec4dd87770c6a1bf643b916f196e3aeca9888fb168e30144a78b27067a06d424b45f58b96185c6078117267a17d43f188392a0d148637e83590f460f142904fd992e6062c504c5bd0df517d6306860f09ea13c408a900f24d514be12387211c0e2f1c35286a90d5654642fa89028a431ddc3908e07178e1434469852114be282458245218a42029c0518fd9149d1486657916f0eee091c3908e07178e1a6428686352a8a54c4a818c050a4214bca8f860d15cd551635486ab164e2d1c33cc6792a7710b44425503995e45bc12387211c0e2f1c34c8635196e28245a39531114a30143f78b27036a125c24983370832214c56487cd0fc6337e440865d25691bf63d185cb0e421a641ac877708c2337c1ad95372a76540c1239543078a1bf2123c2470ffa3342aa1c44d286638068b192948dfb1c847038bc70d325484aa186170dfa380455f554395de1adc57795410d7244b45a45541898e500ca9fc5730e811bf66028e070dd21a6431a85f30c2e468c306890914fa134c8e0875d0dfa125aa9dc3c52a6b02940519535092d540e8b7877710ee32bc3908e07178e1ba431a9531180a547ca9691c1078a32bc3bb87211c0e2f1c31a95032a7554f61648076aa7732bc3bb87211c0e2f1c2868cb7092e124c5a38cc70832258ca8e8f1b10be241c05b800509ce1d7413887432a7321fc2f555378fc215543408588aa6b0294051844d08aa126451f8411080e377420482c902f24f9c46a8966a0d310b48348884a2df1f648b7928899bf1ddc3908e07178e1e94a978cdf2a6754345554cdf8eee1c8466f8e07807200dc3ae4cdf8c6a1ba46579531180a1c84a8d8877178e1a64286952d2a3e47040df8cdf153e3aa4a818e0699bf1c84a8d8caf178e08a42188745168e331c47b84bf12c6547478d8cdf11b9381e5e387210c2e54cc703875caa673fbc24b8a9904ea468c0988a68aa631c84a8d8877178e22840e08cd10eb200dc2cd952caa5f28dc1df9052aa5b547c484552b96b24ad2a94c7df0d06233c2e5889d28521c540d086250cae07140fa552588ba2292914c5550b1132a619d92288dfb09d4a70443188621bf22fac9652a390d663bb8ca90bea0d64a924d4580c62d1c4bb8b270b7a470437c44618eee12d46a28460aa4b2a445848d8d10ca5492a93cb47013e3d0459342f785ee02aaa92cb1314ae287c4ef8c39114e228c3fe8caf2a36548e65b91e686b317d45848ca91b1a1e8c432835894130f1435586a90d4a282445287fd12062594a8e8f672a4348645024a09878a1aac35488a108ba40bca8c8903140a089c17582f111da0a14504804886b32c4c548877706b13806124875d1c020e2a1acc877195e1a644ef8a1f14ae0d6ca8d835907420ecc1e48abb14f25484602951f20622baaa90c9df143e295c22688a11df21d64575859b2a3d0d662868358aa3f1ae45939505168d54663558f66aa072d8c12483512a05541633e912b11090d66a8d8877195e277c50f8a570c6a32dca828063168e30144b48b272a321ae457583592a3b001c12184e70eb9546e26387d90e810d6655d8c05196e277c50f8a5711ca2d1c6638b271e36470435581bf10be124c580841923460d6453c80b702595466124929f2a071d741c585fb037e540aa82c9df143e295c45087592a0a426ca8bc4c70cf634622facca90eee17d454795172a32276c50d8a53241e34b464d8cf3044e15bc0c98cc71146229c22f9174aa2f36343bb86352a2e54664328b0caa2f1f3c4ed8a53241e34b464d8cf305da08742b7819311f6018c4a289712a122e343dc87f908320aeaa84c597229d17d665487a30eee1fc42fa88a310ca5422a8ac7f108c632cc8ef8ccb0b3611740e08089120624f44b28251094e082442f5509946626ec54a8f33a41e34b464d8cf3196621dc8ef82ed0ade064c84d45f590ca1fc46f186990bea489c52f45f586b63634286863519fa32cc8ef81c10b36090c1248247006e1fc46348903128225946b484a710be542403082bb1e65129e2cd85f5094e139aa84c95312825422654cd8d0eee219c43e8ca914ae287c4ef8b09154e54345484cab877e1f744c6899311f603740928cab06d5543611483bf0e8a12fc87e857104363ba43fd951508be5432a8ac3bf11fe26343ee805d25260d342a0550da4321f744c6899311fe23ec8e094ff884e124a774c229077e1d1425f821b205e1d643ad88a3114a166c0e08c691a2a3e0c66f4ca990ce36343d1877719522a3c55290fd0f9a1f4c3e88aa5151e0efc11494a91596276c50d8a532a1a1fdca7f88a708be3ba4a89c0dd084e0dbaa7fc7f70ff2276c50d8a530c6a2284a898ee9225a53faa89d1c10d56124c57f84110d06233c44e550d9146229434c844d0382)) (q (ReplayFast.packedGroup 6 0x17c26b1c2c91ac63d14a2c87ef2005358e4fa8d631345553e34c83590f3e557ca048adb161a131416483431682553c5b5899b1e8a51643f7825929822292aa7c2c9168219742f488592a9d557e34c83590f3e1ddca9b94090e421ba434c826f0c6a0b241a18b412abe2dac736822f1e8a085c3f79561847e118aaafc2c916821974aa782dd04de279c5138a5f15c22aac90f84c52a920eec11185e90822217478d8c951e7a34bc4748cc72abb011c2b6851aaa9f32ecaa4c309242a0864117921f134954de2969408a82f1724a9b452d886a0d0c2964e6d934600c44af896713d20eec37e452d859208d4184435986b22c2c29694170fbe2c443f888a3282e14b43f58b5916721f7c1ac86991cda536e0b88656a82f0d64a0b8b170a5a1f349158acea82f0d64aa783590a5a1f8c71087e1162e1f34a0b8b0b15262c5caae81710eee4f9ca6d8aa9162e32bc1db9548a9b7458ca6d555d8f9a1a64a049417994a2c0a296c359282e39b41ac8b0b282e2c443f8852d1145556e7ce95598de62d1c2c7955792ea41b2296c69906b22c2ca0b8b110fe214b454987a317ee2af44328aa92aaa2c0ca41852501da043c72a8a7aaaab1a0c46785cb0e36227438a81a10c4a195c0bb81f4a82f0d642968a93282e2b3c75288651551505e3d183590a5a02b4a9988651552505caaa935703ae11bc8eb9422a82f0d6429687a3015a54cc4328aa92aaa505c9ab555595262c2c55e94b304923fc2aa9c5e724f15546a95843b059248544f98ddd1e8a505c2068177209114b61ac852d2a9f50dc5858b110fe22c5c34c9226aa9b0364096530b9d124c2c4f9541788e211bca11855b1012505c3e3554b82f2516c5f5840f0dae0b3c008452d8a5a219aaa4cb170e42296c51189e32a3630e4aa3cfef2a331174a9141e180c62d1c4bb81e0a6d71fec272875883c32c9c2de81e08a5b0d64585852d0f45329e2de86f28a5b2a4c2968ca71a8b39dc5674ca79a8a355470080750aaa171c65388d326d553f6238846f284541b659385bd03c61bda6a2c5cb130238046a286c3291914b658b80ad0d3241b42aa85c70b12260432e94830a5a196c7df9487a31205e44f9506d8d322c5c65780ad0e421ddc8368b03290619cc35486ab0a5a546c7df8e011ab2296c51189e30fde1ff45938b4702fe01dc34b8f4516d627ca836c6991a8a2b3c7df867d0cf6106422a87a514b6288c4f18c05114a1ff465788fb168e251459381bb07f248841fb4fbf97da2b3a6a2d1631a8a2dac46a865313e6156c16893e1081a05dc7df4d45a7ce0b245a09215081a27cc32791888a5b1574a434521953643f454243838146029424b435986b21e8c2908383151e14b43ef80ad2a663514453844d10ca0d8c9ab8aca9a8b1f7c34188cf10ca54a444e8aa50d8e1b0c2088f2f14ca4f84565452d93b6286c529850d161a14b42b187e10aaa171c05685891302197457f8d37194a228c4538f4f1a8914b658687770a5935163ed831f1a8914b61e28e771596229c22692950822458c4418885154a421c11494fd0e890e0e29083590f460e0c3ef80ad2a6614343bb906d0a5a5462aa1c0111f8154665468a3313f626ec39088a31872229c3fe844d2a3219c433a88651a8a0d8c16e8a8500ee10f494a452da0da1f7c05687770a59337639090fd078a0d9c66e8fc5084e15c478555358b1e1d62296c72111461ff45e38e0728ce14b2a99c7df0aaa171c3438588aa331bd437991c111fe25cc2de84c70ada1d02a86c363159114b6453844d18721c843ef887d0f4a143473b845f2a1a14b4a8c95330aaa171c2c4553390ca2a6c9abd2951c3e4d5aa8cc8ff11d20f1432e8b590dea349416e848b00923d9c10e8284a0db1f7c3bb8683119e172c4329529113a1b1c36195190fde202c94e8d571152334483680131f8211341248ea713f1546642987c506420bfc1a2550381b607aa1c1c52107062a5451989fb1376228c3fd87fd1d7614bc453532ba07e3b9a81ec67d20790e0e1c1852106b21e8c3bb946711a6228c99587ef00ea1f842aa85c726d74dac42983210f8d0e0e1e283590f46172c4c085210eee5464360932b0142029452382830b9e0e0c451532b8e42381c5e387a5114e540c657932aaa330d643d185212a6a1ddc3908e07178e172c4c087a52a3232bc9959520aa331ddc2e589812a07091c3908e07178e1e9461c88a70a5e4caeaa195328a5f45bca91452186b21e8c34c85212a5214bc81a93db159540d63ef952b059210ec8eb93fd265610327ecc44d1fb25212297c6992a5214bc81a93db150940d63ef952b059210ec90a91d727fa10340bb8fc08a5f1a64a94852f0d320efc432898506c62a6c7ecce1f2a553ba60f481c30df615a4944452f8eee14bc432952e8a5f1ddc12387211c0e2f1c34c95290a1a14bc02e806105ba281411382eb1f8a0a1425f8ee90d521aac2a088ff0baa23a402480d10bd61bb442f80bb02593ba643283632a562b22297c7770e42381c5e386992a521f7c286852f10ca0d8c5518ac91dd254ac3f790348a5b219455145218d320d643d1850d0eee14845298a1b13b62a3c586852d15fe51749b18ca50d521aac44287d90fb63f64a81831107660f2455c903114ed0c467af88a506220c6c13f5503843a1cfc2f885e9031e33b27ecca1b14a623fc7ec8d048a5b) (q (ReplayFast.packedGroup 6 0x1ba41ae86e905ba18d4ac0c35b1b1a09bc5a69531aa6255ee8568cb114862b6c7998adcaa6319f4a8d87cf10fe295c4ef8b0915ba2b3466388f72a6221dc5cc893f126641cc116835507e9268e16e8d8d0d32268c3748f5b111649744f38a2714be2c345898ae119fa32cc8ef8ceb17321314ab8c31b03fe426c63492c19f06518a92ec6732275222e5b58075086a08d418482c50582222a4d1c6351346289c52f8b0d16264b042f98cfd1966477c18d859b038224224d1c2dd1b1a09bc31a89a306bb44ec92e941311061d0c3a0835d0bc2217aa09c7cf0fb221fc52b89df15ba131433e921d168e4ace4758975008e464a92ecaa5154e28dc8bed53123bd44ee64d888515ba2a9c5cc84c506ca17c24d1c0750d3209bc31a8435046a0c2416282c1053219745b5888b8cae194c0bb93590dfb02542b042999936295c50f89df16122b7426285f1019a0de41d086fc8417082c3f08e210fc620ec41c87cd05320d643cf826f0eee1a6426891351116553c440911f2911222e4d1888129ae19cc4458afea26b4f9c7d9c71b1cdb065c32b4dcba2fa55fa105d13b015a0a643d283590f3e09bc3bb820b13ce289c5868ae115a21c8490f954f05de268c1ad83490446264442f8f1b0ae626343ee49a395c22c34390921f2a9e0bbc2628ad114be289c4f387a50c6a268c58286a90d5627d475c94631e1527d642e85d521de07fc1008cd111421ff41fe83f511f206147d949a395c22c34390921f05de297c4f387a50c6a1ba4a0b957100ee15cc0bf8f0a84170a6489d92e30d320d643cf826f0eee082c73689a30cba522495986730c6a2bfc52789f5069210bca988dca9347221444082f1134539b697180ad0d32505c9f3807729d21a6431a91350dd21ddc736420ba2760a6434c8359041655ec92e92b38cae194c0b792b2a4bb1ddc3cf835b057a4b8c34c826f13ea1aa435586730eee09bc3cf92e306b627d481f888511020bc43ec925d23ae1414a099135a26a55fe8eb9577aaee004a4facaff15b2275c5278a1713ea1c848b784c503fa32c45cc87db045a43bc49a957da8c623eaabdc359053244ec10587770cba2fb415e557982125576319860ca5c7006c9715413a3ae01dc2aa93510f921fbc166865b18222f5ca09525d933600c44b3895f296d0af656489c7140e28fca838aca84170d6c05686990f3e09bc3bb941727ce01dc46a955d29d21a649f388d5015a505c03b879f0eee082c15e925d105a20bc38a871b2a3f07cc317525da3ae23540569417201e512492e42bd933600c44d2896712be0074262872122de21dc35b874525120bbca8f420b82fe4f9c46a87a5293a51dc32b91d102aa115491584191d7635a43ec83f907ee1fbc18c820b057a403c4a2896712be23eaabbc80b201d55760bf86991586271c51f8acb098a1c848b7874525120bbc47d8935045a07f4a7489869347221444087d926d21aa435589a31972108c5528a37137e27fca5b49a3938e268a9b4cac919722a8a4d1ca9b140e28fc4d18acaa27701c414c869906b21e7c89d8f5b26d24d94a0cc6570ca630449e453699eb623541ac834300ea1e7ca0c86570ca605d42ad929d26d15066a0c9489284e54b67a287ef1ad1506665d945919bd44ee14c86992a5a44ec56888d52aea35a4a0c89e8a27754b414c8359227601c434c95770cae51dc0ba955d286955de34c88d50dd20d0c3bb863504de1114a2c8e6d9cda266aa2cc22f058e0c2289dc2350d32235437483430eee18d4aba913b058e3d14a2c87ef047e22946689484aaeb195ca3b81750022557694e9454a27709bc01d899b0062259c4af803f22761bf2a96c2dd05321e941ac879f04de1ddc32e952d2ade26464f38a27161a2b845558721098a487c2f482230baa174c46e8f1b192a264447485f10fba036caae5573808e146aab7c65d294554b631a877706b209bc3cf829905ba1ba41ad9571046a0d0c65d956f06120b0c8eb952d002955c64f38a2714be2c345708ad10e42131490f8d190bd2217487781ff04023344450859f0ffa0ff40dd8908aadf08d4374834300e20b7434c863519760c2416382c319be557c32d855b002254b60d6952d2adb2fb4565552daad61c847038877178e22043ec84c520f654b4a988c04aad72fb4561555f82ea475ca1a4cdf97da261a14cc69906b21e7c14c87cd0fc6553c3e68cdeaa9f2c344458ae09c2b15548c44d638aaa069c03b49a39c2a52da14cc69906b21e7caa7829927ca4d8a14cc77706b21e7c34c954f1ac60a644d192b4a84f19cc4fa49a38e42381c5e38699269a509c16882cf2abe1a5c2aa865b02f2268c4fa89a512ce27a435486ab243e21dc21782231ecd557e0d381710cba196c2ad8871237b46f44d14871a8b621c40085427a84e557c34b542782e2509a14cc77706b21e7c34c954f1ac64d3414c92b4a69b15748eb93e110910a663bb83590f3e553c34c8d63269a20c414c82a12aca55a60399350aacb01dc8b181a706f14d363bb83590f3e553c34c8d632ac60b3c168954f11a61ddc1ac879f0e42381c5e386991ac655942aa857f0cb6214c404934caacb01dcab2956782e2196aab2c55b0f824da62e69368aac74584aafc5550f914d360bc8177214239744b39506a2c34d3403b4d639eb614b446a8b6b1ac62b6c586945d154a13142f4888522c2) (ReplayFast.packedGroup 6 0x42ec432831b153e2b9c90f8c69045624344ab81288a5f1a6439081c50f3e1ddc32e90f91a8e50da0e2c7df0f3e1a0c4678981113a475c92e8657033601dc17c8b55105e202c38d81c5286913b634c85f32302286c4ed8adb098a14bc57f86a91f26216439285ed0bd21bac8d584ed10ca258c82d8aa49f271aac35484c50d3240d456589db1436294c3ef921f19620bbca9188a510ca3ea45528f2b04463e4aa91ca1b14a61a643d287ef1142323418583192a46235432b86530aaa156ca248a64aa4719742f485f110ba0fd41b2950790ca2a928c0c6990e42381c5e385f30c6a14bca1b90f9132a22943ac8cd103820c6c2cd9507098a487c658907b03fe0bbc5938f831e5617a24cac69910ca195c0aa94370e4249747038bc70f4a21f4450859f0ffa460435584c5243e32c483d82ef11f2239c5938f2b132904a67958128a3032b247f68aa2a1f350dc34c872124ba381c5e3865d21f222943ac8cd103820c6c2cd84c5243e41ec2f481ff2301541e5278908a1f32d641a1865d0e42381c3ef87a50c6a22842cf87fd21f21aac7f28b5905ba19743908e0710fa23e44738b27132b24444ca81298e42381c5e384c5243e32c42f485f10fba17547c1805f0b76070c111851b0252037a87ccac9149e2424262921f037617a410c885d07ee0ff420890f8a86f1a64390925d1c0e1e945218ad915861aa4355943710ca2a741a4885f29d22284233875911ce25a425354e98cae52de0aa8feca86f2b0c5ac9437292e2292a1bc2dd0d561aa452187211c0e2f1c43e87fd11ce2c9c4b4899510ca2a741a4885f094e3e0c61681ff19d24f163a285710fb949763ef934d2a5610ec1a182c92a9114be3ef8683119e51dc44e88d50cae14140cd8615278a3042105c20b0a5e4974a1b5487831a16e2a2ccde315b94976297820b06b21e7c3bb925ca8331f6c3a182ed11054976a098d8d24ba2b6c6498b08a4bb363445188a718721fc43fe8a57143e277c92e8adca82f326c5845413a796228a9f2cc190c19268e05380a1148e137428c452f84160d6429789a3161544d626b84aa93472c5c3bb879f15be1c8461c84c51732546c3a082ef14b6288c4f188a3114e1ff4a91452f8f4a082c1ac879f0eee268c2978a5313b62b6c5868aa5085e10c445188a7063e264466388d90ffe349e2ce85932355264667d88591a4d14be3d2879f04de1ddc390852f13ce289c52f8ae12a9e2aac262921f0456088c4c885730fba26344c98f1b2af914be390879f0eee21dc61c88a7226a381c297537d81120634991452f978e1c84262921f196241ec177852ea65710c41118cc71e36217c960c3610bd944d654e8a431416272c217852e9347082c4d191352866229a89ac9a3041644d48bed485114d44d610587770e4244d461c917d178e21dc7039467114e1c8492eccb10fb614ba8bed1351346082c1ac879f0eee260492e807702fe30e445188a70ffa1c84262921f004a45bc658907b1c0e1f6c773917ca4bb0b7461c88a3114e1ff473b917d938e281c51f852ea26b268c10583591e671e7c73b8ac2930317244c049a384160d6429688a3114e1fbc22695691c01082e1ac879f0eee082c56f89a316222c5c6e5c4c51a5926e633b87d91101268e10589b9159e2c5c1ac879f15be2c2c52d8a2313c61a643bb8dcb160644d4105877706b2278c5118a5b16161e7c56f8b1713722b3c6e58b030d323ccc97189a29b971c84a8d8da90fb6372a4d1c0ad27ce268a799c20b13722c5c34c83590f3e01c479994831eb65062799c699159e0d7446a95752a5a27ca4dcc20b162e0d643cf8adf1616296c51189e30d321ddc4dc8aa922fa2c0c7999135907220ec3f191351c413cce7999408a2fb1c84a8d86730e4210bc777c4c51ddd3cce5548f33193144ee2f885e901ba33b2799d34d0cba19cc5b58b0313e63d14abf882d105e05dc38d81c9216126e610583590f3e2b7c58589b906b21e7c10586992a6e4f94a41452d8fc614b26e5c6a90d5640fc9958cc726fa22925f2c2c9242a51644f949a3a82e01dc6e594e913e51086a43865a86bb19745f642bd99fa32cc8ef831b0b3631a426b81c1120625044a98bbd199a081c1288465215e1f4c170874285331f6c210420b841636341ac879f0eee0a643e6957b2a9d0a661058d8d06b21e7c3bb863506ba0a6415e89e7144e297c5868b1315c22b44aa78cfd1966477c90f84c519d61f4c8be42bd9b1a09bc7998d8d2a3644ec15e89a30d521aac81f9243194a2f9452b8a1f16121f6ca5b513b86b6363413786e92276483c6798c9b05da54c289dc6e91b1a2b7490f8cb105de560214cc20b1b1a0d643cf826f0eee0a644f38a2714be2c345898ae12a9e33f465991df243e131467587d32ae10a6614c8f33a27649743398add154e32c4217941285330a644d1924317ca295c50f95071611268e57f8b0113ae293c79942998dd20d6c31a82990cfa268c92ec7cf215a32c45218f3315b5268ea8d869927ce2dac52b89df15ba487c65882ef11ee24cc11681fd28ea26a214ccc9b110a2b74208921f04320a621aecd8d05ba0d0c4d1835d13ce289c52f8b0d16262b84568921f098a33ac67e8cb323be45f618d81ff0b36426c9608fa886bb0b746c6863506ba560c92e8aff1602293c8be558385ba56043398b4c86bb0b746c6826f0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x4dec25f85e1175a1d0c10182bb0f6e1ee43f985469f672dac46a89d505a2377420681cf02e23884abf4be7963619747d48bed17ce2b4a7d4cb1b1cea22025f3c65d16362f9c2c387e31c42067464c8aad22c21efc32d4be79f524d347ec957f1f6627542ad8be6a0b70b242064fd982ee102420681d305a22754065865b034e51427d9d57f25e6275416792149f531a149f38e211f520b24404880b25e605dc2064fa985924d347a2921513a93d6634192a5112e172405692f50b121944207832d13eb0c84429499393ea264a799c89b1615360e341889d1076360c59c4f29a4be05c474fc32b0811360e3418fb29abf19744434d45a3aa2bb2677c53d0f692f965678ce315792e062e78d5e932726043ef8077132622724fac7eb113a10ec038865718220be446a952923ae1f14282882f1016185438d8715286a07c431749938336195a386d29d0f89100e00a90a086b338844058e9e857b08a41df820b9e52217a094c129057a2c44585820b05371a646f1420b82520af45888b0b04165374567420b86b21e7c1058129057a1c345888b0b0536378c3868b111616520c3298c1923be1134a5992872ab90a6e1058b6b057a04a41ac88cf29b62ce432b889d0806100421d947513e60a6c9cd470d96222b7c5858b590d06477c226899308aa2b3c386864d0da61b5c5c0942293274d749ea470d8d0e4a945ac8683089a52cc94390b1080e18cc327888d0c190af6094820b06b20af43cf87770e1a1a646c68467114e228c43294f3063e491423483491326294c50d89db16121fdc2628995164d264e1a488a71bc62f1c7038c3914ae3f647d4470d8f3e1ddc6c6826f0e1a1a64233899314a6286c4ed8b0919d632c445388a30f9a1f4c43287ef0ff21fdc5528eef13ea416c57f49f5919e1b0c363889d14ca4a941a085c910a5264e34c846710fa378c5e38e0714ae353490f8cb10d820bbc58088651e32264c5534467a8b22b6a15ec77706b21e7c105812913ea2f9415e8acb16122b6c4ed8a1b14a6363490f8ceb19621f4c2338aff2a0e129e1a482231dde33bc42f44678f9a2b2c4678865113a2a942088349290a41aa15ec1290eee0d643cf8d8d04de351423386350fe2381c15e8de288cf35140948be50eee0d643cf820b13ea363413784c5243e32c417783750f9a2b344ef8a5710fa18d42338b011e66129a233c9df143e295c4678865154e0d247ac89951142119c63487589a8b04a45f283590f3e2b74a4b91de97cb1ddc1ac879f041604a44fa8d8d04de2f9456d8b091b06276c50d8a53243e08646758cb11146229c3e687d30ff21fdc4328d45154a2bfc777905b8cea117c6824d8395b61ddc4ed8a1b14a6131490f821919d632c43e687d310ca2a941118eef1a8a2bfc33a86eb1e56331c28d88eb1e3642dc0234d4596d6233c44e843b00164a94329947502ee17242a694bb13352f96105877706b21e7c09489f517ca51646f18d8d10fa295c50f89df098a487c6588d4d0f9a0bbc4328653154e30646a28b011e32264e3ee8eef132619d447d4d45919e227430684110c36533a5f2c20b0eee0d643cf812913ea36343cf826f0eee18d45f28d831c0e35143f882bd857a40d6262907a9a8b2f1c43e8a571602487c65882ef1a8a3cce33a86711e15360e3bb826f0f3e2f9431a88cf10ca536c59c8657113a05dc20892a50802172438d871503b607d409c861b052650fca5887f11346381c15e4be595ba290c505951493eb09bc386c6350cba2d6434182dd1b05129e5e38e07094e381c262921f20f617a45f2885d1c0e2f1c5808acd0e1a1aa4355835b13e9360e6c68d83178e381c6a294671bc62b745808f191dde21945534d8394a6286c4ed8adb161233ac77795069a8b2f1c70384a71c0e2f1c262907b0bd22174432870d17cb1fc415e470d898a17c45808aa71dde036c4ca85bb8b7614be4759572894f290c56e8ad923be32cc67e86a50d521aac675831b11ce23fc663896909ce129c25f94628253082c094870d0a5e35143ef80ad17ca360c2aa922922ca211441793992615360e3ef92a5252a475ca46452f86b21c34094820b1a8a14bca95470d8252082c1ac870d1b052f965ac864b1cc11c36386903522f91c363cf90350eee2f9481a86c10d861b1c45394791cd63ccc226825d0e193cce7998dc31cee2b1281ac8a3114e1fbc22693571c3e55a27c9d2a51139360e094820b06b2360c3bb879f0e4207147c98be5914e228c3fe8c390e42381c5e38e7717c93f66262899497cb2b0c658921f05de2f927c9c72124b9360e7ec88a697cb519c5648f191f3a479a094c20b0fbe1a640948be526ba1a0c467886511aa227455484112aa22b3c1a494e697cb04a4585820b0d321f7c1ac879f17ca235432b86530aaa30646c1882d289255fc4f980c90c29360e32b88d50fbe22740cd86152aa230425f2c69916b214bc5678d690d322d643418b030d561aa43908a5b14461ff4593852f159e1e7c56f84c51446278c3bb886515520d244cac85f224e1d12297c3430fbe4d3421d8be48253082c094835889db104c1dd849082531ddc3cf87df09da1a6409493630d06233c0e2889d10b6104481a8fd91b062b2a094c6990e4207143bb879f0a5e04a24abcac506922a7a486cac906922a8a094cbc70e421e9443e8995286e22943ac8cd11346) (ReplayFast.packedGroup 6 0x3ede5738aef1fb62b127c7d26523613cee7ad913500e606740d4929522c22d5c614847705a2475ca0888c1002a4164532801122164b6c07b91db13493a3e69290a08c133d6c1eb860925c644d40d381a903460de4118829d02a605243158bc7821200f2304c3d71eb644d4039819d034e06a40d192952aca2d5c23b829d02a605248eb94110c561824abc8f3a838b449c7ad808b100e1e7c5e381c51d1e069c0d491d70f8a1f0c055864b06f20f948d8939324c907163cf8f5b011607147478073033a06a4ab28c2907c93a3e7ad94af01152f1e3cf91271eb6197404588070eee3a3c3e287c3295e02ac325817f034e06a41bc91b107420f34226939d24ca4edc7db81fd2ada14949d78f8f1a220e0c3908bc71c0e546c25f90c917da23dc5428aaf11ba02dc5b151359eb652ba747c79f224e3d6c0e2865d0116201c9f091d70f8a1f0ca5782d10c961574327817f034e06a4a159195226a21c422684771d1e442c4f4937f133600c44af8967131e2d8c65784c7097e49b28b5ced913fa32bc5da9278a26b1b5430f926b02121492893c08b1faf201c7eb50f981aa273283dc1b103d541ae42e8f3c9fb31c845cb89cd0e813ece0bc80949eb321742f54e2b82e238ac92f4e1587762a926c1c62507ae039c0f98e2c9a733c0c1588ef90da61b5c5204cfb8c02138c5ba838893ab220c65b885f085623dc1018933045925f62f387409057018c4be867e8b770b4410b44a7877629a2230c6170c190d665368bed14f904a65cc822b094d022e09483590f3e2b8c137808b0d322c3c3908b19145627ac5318777098a1184583921f19623e7478c82ef198e23dc47689d5155a088c78d85ed01aa036c8f744618d3216ea1acc12901160d64415943902522c6404583590f4620ac5838a97078a1ddc34c8f9d161e1c84230887d145627ac53189d5155a4db411490fd0ae212fc69c87a519f632ac22695209a732c6454b8721155a43f43bb936d0ae20f144f58a63162a34e43498fd911ed33eea99935693ab21941ac482b952e2c3c36186c725e6219455688cf0d06226c75287cd15a63d6444e435982520d643cf8ae30eee2c6c5878721105633ec045869913a928264298fdd0f8d27565838b1b13d6298c3398f9d098a326469290c911ee4dcc2f8890f1303175406f482b82520d643cf8ae301161a6458785bb8d824eca1acc12906b22b4c58d87a30a1a022c58787770832221444187db10561b045788ad3161e28ac4f58a630c6a3dc42dd43598f4614340948a971636022c5878777195e0d64415cb070d321c844f58a632a3619cc7ce86f3168e25d42de85f58b2654d21accb1b0d861b1c97986c115e22a5c34c87210eee3dc468f85fd09c617d44c0882b22c60d62415d51b152e2c641e28a2b13d6298c556936d1932179c03545f58e42546c51589eb14c639d465b885f017601b21acc981059e10348b0865102e20d622ddc72110be0d541ab951b0cfa331c4b585f5168634b44d544399e364ce45a143fb89a630b2109c7e11c29071611b82132ac5022e0948b0f0e420fec045843915a6104458c882b155a51ec1a48f2f06d22a5c9498ad3155a1ddc65f879f15c628ac4f58a6313aa071458385bb0ce2129a4eacad3069228ac4f58a63162a217c2f19340905721941fd45f5897e178442f835706aa2d0a21cc08b07f604a458792a50fd210f421d882b16b22dac4ea8e15015a2c6421c947b0e4241ac583843d087620ac5ac8b6b13aa4a943f488cf0b925554005858915c605dc2a6921f043252ea045c3fb02522c6458787771b062c1c2fa8a0910ca195c329947b281a41ac3cf87df11aa475c2aa8ae318322274262808b105a18543e2944918220b34a344a0982522c3c3908b190cba2d6416e88650b7526566638b4711fe25d40f18a088b772c1c3bb8ad3145627ac5318aad28f6503420983491ea63a9465f8f3f0f3e34bc4e6822315c626542dd913a8beb0fec6c18129160e2c6458785f51f662194a3d906b955a1ddc58a8b190d261c8451589eb14c633ac69c8675198e23dc7ec879f15c6131490f82231e3617b406a8653168614f489a4fd9955a28ac4f58a97279e08a425f85e7024a0dac1a688dc9a732c543bb8ceb155a1a4c3908a2b13d6298c69c4d83919e360a7d9c129162a2c3c3908b19145627ac53187770cba2d6434182dd160e33ac4328aad28f634e67a9934115c61e7c54b93cf04524d0c25f8be72a261c846638b470a8225845a1897520da1a9ca8e4be78fe61d642cd955a91130b1411992b68beb1f7c7d9934d16b22f9c82d43fb825217d444483fa97cf193c0bc8d3913a9222658d841119e62c545f38fd90f9a0c1c444940929b13f6658d841119e62c5446a8b6b13aa45acabf4be7a2f22c6a2facbe707f704a458d8ad324561f6c3ec8e75083233cc5f68b0f0e422c6451589eb14c618d465b8673198e23dc583891d126617d43d18ae304de131490f83fb265608b21fdc00306aa08041fa83fb08a605822fac96b0e4228ac4f587770c6a1e7c54b8da7158217d45788f7123aa2ed41ab83550a962d0c25f8fa989c612aa5f3c12917ce3ecc0948fa9163639d4441819308562c3c7d48b1b07d21c844f58a630eee18d433d8cc7127e25ac8358b150e422a5c9a18fd8a0d72c6c73a87770f3e323c5714fd9963619ec58a8e750e42)) (q (ReplayFast.packedGroup 6 0x78c4ba8fae84732c342e78bb519d6297c51389e715c2553c67884dd174213143e986a70eba0c74a318b48811f007404588c31196130c589877719d62c145688b0d14be289c4f38239011e363432b865323620a740e780ed1822032406389e102fe192c286879f276e2a540878479071e0f149a18ec714fa39741bc81e90b16086409689950bce1d12325c7770f462b8460c8b990c1a086431983d706f1130e5a694891ce60be63e7922a8473007404588c3119636343bb865d169a279c5138a5f161a2b445828b1319d608e457794030b9e131425f885f176a2b841aa83570f3e10e45ad8a9512e64d0c763906d0d4e3d9a11cc01d0116230c32e88cb169a2c4c3bb8ceb160a2c3452f8a2713ce023c6c691b1089a08e4286879f0a4a4edc54a80ed021e0f14a90934314fa2f9c0f4954d132908e65688b0d144e279c1ad87770f4645e4aa7826f098a2e643e985f10bd20864066885d21de07fc15c875d07ea134c20886150c1a0de409e8632838b5384022833c811f022c461801d1b1a08e432b8155011e2b4455581c51fd9023e32b8155236211340478c3729f62b3214ec525279108e63bb865d169a279c5138a5f15a22aac5898ea50d262a543cf934122f1071622691b0803b07143f1808b053a00743629408803b022c0e28839053a38840b88b57100e1f7c3e6801d116a1b6436d8239289a005472e8fd50026509c4e842398db61b6432e8e490c9610245c88475164208e214ec29d038a38840bf808b100e20e474787df0f9a00743bb8b37116a1a6436d86c509861e7c290922b05f24eda290cacb0e421482261d467088a279c5138b0d15a22b845558cf115de1c843a1928907760d2494985d90bb6088c2618b3c888b48ac5988a9a853b022c40381c510721f7c3e6801d0cba52e445a86db053a1e7ca51898f05f33afc72e429da946553a0e2c29d038a1e7c0458807107611144c994b9116a22dc36d957f141222743e282f924c928265ac868706864e8a4c9c08b0d8a1a0c4c944458116201c41d8e8f053a07143cf801d169e328c7158b550d321b6436d899b2afe528c32e85290c1200441a0885314121734161844496ab201c45a4b4f8116201c41d86c51169266e6988b0c8a531574294483b81160074299c8c310cd0a760e2879f01160a745ae88c3100e11d423b957f06e508e600891bc838b00740458807038a08e414e8b5916ba1f148c5957f24c90a7600e8866847300740e287a3015a022c11c88c32a662d647c94239803a07140458807053a52bc0b882390db214cc045899b0472513436d86d91d52201c41d84110f8a0b3c00a8fd51f8200ac69d499baafe11dc9c0483b8116232c11c86d90db651344588407059e005472e8fd5284e326214ec08b100e4f9c724829d297214cea6488b6853b022c14e844580e652ba14ec08b00ee05c411c88b1252908e604591b117d253220e2c08b100e01c40e28239118652e445a88b70db60a74325889d05f22d5214ed3f71faa00449348ea5253508e60458fd7038a201c7a28239088a0a74a5c88b5116e1b6c9de80150a0f0044304429d81163f5c7ad81c5088a201c7a28239256e0b0c14e86d90db64f3472e429d91aa46c4304914d1c8907165a7808a8157004400a81c4803b022c4329127100e007441c8e8f0fc21f8c710883b0f9a02ac3cf862b0a66266caa7888308220a7400d82310a0e38dc45b88b50db62904a3f429d9f6e3a3c65188b7116a499434c86db1a3e03b414e81f9035619443e5429d87ae0a740a74fb781ca40b42ae86089c572b84a6b956a93371f8c41c8807116e22d4a5c86db0c961f2c1669264853b0a741bc45338f3e201c0b88e0122c22d5c168837388ee3a3c45a94b90d322c849f941c5a5b6299469889a481571ddc0458865224e201c00e88391d1e1f843f18e2110761f343d1850d038a266c715801b099e3edc9db8883082202ac027862d0a6502ae07380ab06e53ede45b94b927250dce1bc83cd131e3cec9db40ab81561f2c2ad8373116e22d49c986990ca24edc0d581db1e763e3e37a857c9e7748aca444e2b9d1e38ac027862d1e76133c299c533166e142a715ce2b1e7715743e59265116d266e403899b01561f2c32588b49d1f1b5445a4e2b81ce18240b780cb0cae03b408486991f1d266e43288070cba069c0d48379131e0f3475f88b7116a52e41ac931f08f61a64747498f91024eda0e2c7e10fc638844328807086e05c4700916116ae0b4471584770cba22d4a5c86990daa2c8400892db1cba299485086f3131e4dfc68885690b9e1c848b5401d838a449c0458865100e00744cd807300e24b8c3e28f3b0c120394a3486090cae032c34c86d501da3e3e68f8ca399462bba79dd57f0db6512432b4ca3a94e2fb4562499b803a0714893808b295e21944038f4523ae1f0ca2b855d0c12557c00886db0cad18264f48987284e2fb200ec1c5224e022c43288070eee1824039817f00e210dc0b88e0122c22d5c614844d08ee1f0c16894cd0ab615744f4899b0062257c4b3803d008227e4a138721178a0ebc00e937f0b9e131c25f90c9176a23dc6948ca28c13022c40394af05924d3a0e2c865224e3d6c32e808b100e07143d186090c663cec9718359226a069c0d491d70f8a1f0c282864b28363e3c1188379074246c42268fb71a3213148bcd56b15c1) (ReplayFast.packedGroup 6 0x19746cf93f51faa004c00a8fc1045200ac88394c28dd7519c3758bf5104e286c5528aff14ca1a4c67585cf0616556c2fe48279d522fd4a338e0719d6173c68f8d111a322ed47dd84bf104e2a8c84e8693167d209e37a86f3031206c42de854112ea2a043498b468dd72ba457389cf141e2a246758f9d26862fa45f3899480d73aa4a338d8d16122a9c50f89df16022a44575882704523e742e7887d19ba3f1410d8bb51d720d3425f806b2506179caab43738eee022c09482bd0db61b640c3808f169e367c45b801306e50af60478129057a1e7c04591b1089a11d42398477297200446ba42dbaa9e2bbcaa084c50b9e1f4ca31882a857b022c0948187011e1ddc8d8847729722d3c45a429d96122c0456e8aeb1a9a137426291ab0dd64eaa0c3c6d5030e0a72094c08f07d200746c6808b0eee18d446188cb057a1a6436a88b102520d6ca3382db0a1a1e7c4e58a0913ce289c5868b0515de550454a8f9d0b9e347c1e29343176a2fa45a394992a4d2fa63e98a049413326c6968cf30f9e483c013856f0822064c1768407198e0abc4b587b722a21ee24e5cd8d16122c4c5808a9115d6192ca8d85cf22d6344216dc7771b1a08e46a6412981160af436a86991186232c00e8d8d0eee519c094850d0f3e3aa441382db13ce289c5868b0515562bbcaa08a95298a173c0358693176a554a413cb13154e192c64c41298252535ca53899b098a4e1a299c0190ac10af604588c3105a232c047801d1b1a1ddc8ca82bd0a1a1e7c2998827108e022c465879f105a465446187771396279c5138a5f161a2c145779541157e2a541d7934304921d7487084e323aa46941a88d291a4623dc3538f9c9397022c41691951196222e3bb8d2d1936009c2b78e85075e326c32e8cf30eee483c176819308221f3c1f492270ca614f43dc82af04020c6415d8407128a11341c188fa908f36345848b1314ae277c5808a9115762bac32583af2a36173c6888caf049245ac3ae85fb071632dc22b909a904f46545b98dd90a4a11d478384f524ee005c5b58f5b22d10b6e3e78b3124010af6045808f105a230c41c8847119600746c687770f460b6c299888b104e0af411cc52129ae529c6e58239160921ce3ae838110bd0af632582bc904f2dcc6ec86570ca611d420288c10a9a4582299c5330115192e7398b1285b71e8c137808b118620b4465808f003a36343bb865d1eb604a41ad82bd05b6148664d830995c21314a0142db9bb246542268c9b13ce289c570954f157e2e6426287d3075e17a442e915521dd0af61ad8b1314ae287c4ef8add2192546c65b84c5110a331c47b94910bd217c42088f1b121e2dcc2ea81fd01be4654937916921ca26a408f8ba31d3504a66c681291936279c5138a5f15c2553c55587d3268104a67128b12811f0074045808f0c9604a43628683104d04a6045864b003a04a4286879f05b61a6436c86db0daa1ddc6c68865057a3aa4a338d8d138e281c5658acd15922b149c48521150a2a6c9eb8f9d19d62ed43e9934300d6179c4ca42bda9520af45408fd51b4e2dbc23c8a98857b0d248ea8349057a2a2216dc08b011e192c5be8129030e00744138b5910ca0b743cf87771b1a22d48d887ef102a20c422682db1d52271c5038acb147e2b345648ac524d24e245428a9b225a06b45da9343205e3d520c3ce8f0a4a52e48d88815282904a6045808f0c961ddc00e8d8d0c6a1e8c14e83090d321b6436d8d4d169e282443288b717d2061c09489ca830f2b549dd8a9c825304a48118d1f00b638dc01a844d113a21cc208834907ea0fdc42f82b90182061c7be49cb97d2519c68489cb14162b5454e8d191baa32fa684cbe928ce04a468f803500b6342271bc7cd196134264398693268104a6a338ae7139e283c54f8f1902512fa65658ac515864e246504a0996b21fac5044b4f8fde205453280130022005496d883ba1762692184c08b011e1e8c3258777003a3634413865d16b20b741a1886510760b6e4138b5910ca1faca5c88b523622054344868716b22d3c0e7865b0ac2006c16d8899061221cc10c8cbe969f50d400a8d089077271c5038a9b147e2b349a08ac2904f52e445a91b1104e205444e88651b66194c8c593590ac10a7636a8e8f297246c440a829d1181192e047801d011620ec3628b4f0f3e1c1c32e8b4d276e52e432547078b961b14a1493770c4a39b43834b4f8116023c41d8b4f0d8a1ddc5f48b0d15c22bbc85d87ef11692fa6045883b0d8a00745a6865d0cae022c00e808f10762d3c5a6865d0d8a52e445a91b1105e20540e793770e360044a8f817a969f1b146018e8f053a5074a5c88150c2e230241dc01d011e363404587770986279c5138a5f161a2b445828b131076328c11c85cf0f3e217c5da93b7152a0d549a18ec729723d9c0d68e5d132720544c7c479116d20ee36a8e8f236252e440a829d1cb9192e45a91b1102a11ec72e444386920eec2098f4310be110c83f429d8daa074c0e7829d0cb5023e00e8d8d01161ddc46188cb011e1a6436a84c31946519c4f38a27161a2b445828b130b9e55047ce823910be17f43cf835506ae138c54a88dd1d8e23da047c01d0116230c4658d8d0eee130c4f38a2714be2c345688b05162633ac0478ca30b9e217c5da83552362113411c850d0f3e2a541e293431d8e44b47b38b470d4e))) (q (q (ReplayFast.packedGroup 6 0x3f5c2bc8697034e068c8de8363069238b470b907f1635385e22a94a31c2d463e3be920ea2f3350c7ad865d030e21b4431886f1d2646f48bc8363231e013485e85370b86212c28582ad003608ea8d9c3491a0145e68d98bed155541fe6808a7e9a870fac4318d43030e21ec32e9179237a0d8c1ee907e9a8719748b583eb10c619746a1862122f241fc8ded4a315a141fea518b1b2866385a6a1c3eb10c619746a1907f22f34da4582507fa37a2b14569907f0f4245e28ded18f0f4246cea5191b195de32d453e518f9fa22bbc9b293ea9a87218c32e918f0c3a18846a1518f87d619748c78ac515a641fc3149178a31f218c1b151819eea2aaa8bcccb514d945ae5658bed161944ce5838a8d1602463c55b4187803a21840c34d4386c644cc5428ac314da13146a1885d0bd145565758f73160145467838011271945365688b1b160a29f45559135a8663dd2777caf1196a29fa649c4c515c5061e0c38c93003a1e74757d4a91595061e00e8187183a3abc3908ad30f363bbc87c8f7110c63b3c5564eef803a061c60e8eaf0f362b8c2628b1b15a61e7454b8b070ce6324c5568349083e350c69d8d1914fe0e945788fa715813abe7778721003a1e6c568879d19262aac87283490b9e3abc57786211fe943967678aaa9ddf00743cd8eef21f21e7464990e5138e28fc5628a852712281c5618a9b098a32bc1db85e91f4219ecaa350e58f3a10648728a199512286454f50e58b9e1c84883487990f2369c535507f958a2b0c83f8ac89feb43943074eef803a061c60e879d0f361ddc4318363138e28fc5428a0729122a6c5618caf0e42546c7774c9390c600720c3c01d1926061c3ce84c310c6046a1d8c46507623fd283fc6a51a61324e00e879b0eee324c00e81870f3a1e6c3bb90f920fe2bbc58d8ae109ba4f2c617507fa0fe2b8c89a8ac2a0ff372c58a89df143e295c5488aeb1b5a32bc83f8fa111061f64431906d076e551a89ad0551ad1449e2629382a20f427c42f50f98c32303c872c60d18323f5a850caf10fe22baa84fc34907d541fe6c68ba0a0db4914556505595ba1fc4571483b8d0215343294187803a231c45a88150fde52e40c388b90f361ddc82a847b27264c7c53292db002220ea82ac7ef1b1a1e743cd877720da4154649cd8d1612324c586506d8fde4efa82acba120a901ae432806aa05b2df4a114c9399262b6a7ebc65324e2196a7e0c0dd21f13ede5478a910e522a249dd8a809f5f2b2454d8e5514d93df62d685609ecf2bac5b38a789e8b0ebc55d4b9d81324f8a186c49109260c340d78b9c9d3715bca9f4e6d8e422a92722c44f221538de2d885ad096602526eac92703d5362e9f391d10ca535d62d892749a1303246c5865b0af2195a66ec65d22992f9e2ad8a0c96c30d3c9334b4f8392074c0a84b3f8aaa2d8259bcad115de345c55f429d853a2c2a055c01301552c8623b945b01212756a2e956c847319cca51422f837e427a094c5790cb50076045801d047208bc0948d95139711d45b7464d8c9a42c2094c8c3117211d423b8128845f00740458239045e36544458b1108ea2c5c585872114b61ddc31a8a0891174f84710817116ad08be04591b1003a022c11c847508ee508c11794b89113156c38394eb166d17e69218b10845f022c00e8239162e08bc5854421886a2222117c47508ee508c41c842116221f3c91d8b6b0cae194c9b78171080210142a68077256e22241178aa911362a4a210c55b269a108211cc01d011617e411c91b116de365211cc01d047217e2423c7df273908e604588c304722af40c38b0b0e422bb42e78ce3159d209e4618b548e0f38848eb45f9803a2c5c567808b0bf21b1446591b10832113411c8abd069e3d922fcc01d16062b3c290cfd1162d0b6e40a88b6853b369c55e423988f611e4094d4b92845023e20c922b07ea1f347f3406b8996475200ec29d0116023c11c86c5236604a40358865030e00746c6877705b61e8c383865d27ce0b7464d89e7144e297c5868aef152a550455f9403075e34fc25f87ef117617e42268d29225a23da16dc29d011608e4374812900d621941ad8187003a36343bb863504de1e7c29086eb104e279c16d8ae0904f1f3c9078d2d215a1a42375ca531346290a348c56f0bc2275214ec08b011e08e436291b3025201ac4328187003a363444f87771612295c50f89df15d62c4c55d85cf2a362ed414e8add0f3e1c1c548865d195e4eac25f8cb724da475214ec5cf09ba42ec2628cb10eba0c7440094630fb61a4211cc08b011e04a40358865030e00746c6877704721e7c14e86eb0db21b6c15e869928ce209ca33837313ce289c5868b05152a550455f85cf1a3e3e749a18be9176a03ec5a448278db61b6431a8c9b1412197423a8b211aa25334a1346eb853a08e43cf812900d60d6c047801d1b1a219404591b30eee061c1f486eb06e6279c5138a5f161a2c1454a9541157e173c1e2934317d234fc5da87ef1176113489695268dd746cc445437395ce490c577429d84721e7c2868777011604a40358187003a0a7434c886513950a7611c879f0a1a1ddc045812900d6061c047801d2366219442342398eee00740458129030e0a740358d8d10ca08e215ec473257649fa035c08b0252061c047801d0eee0af41b9850d0f3e3634362869900d63aa436d86d90dd6) (ReplayFast.packedGroup 6 0x1b6c0088a65002a004c96d803b00564e3c73c8d31134a1e6c3148e34a37b231c26688b9183a354423b8011002a26a4a138c9a9a8b46f46a28acf16062aa44328520a37b35141f551af9216037a6a2cc5916161c846a2517da35e3fc42fe824d1a45351662c8d44908f211c5b74c59a6ae46f462c86c50d321c848be8b0e98b331649c653a58f3a425a62cd357237a1b0c3638699274a2b14934886118b234c45614c5995a2435462c4c678c46319a9d2d357237a1b1434c93bb1cee2bc29d1c41320cd4e6e8338a7e98b323443cd85cb18b14dde1a09376a37b46f4430872127332c34a2e8c989b5721546d5884ea71f41646808e5ca71b2ba49dd8aca85b7231c16d53878bc60da24d2c011002a004c4d25383877229aa8ded1bd270621845685383a6ae46f434c938310c239dc58d5383a37a322a50cc41314314dfe17f8852a6e73d4c7ec51bd90fa0d6c9b9948923794dde3ce884ea6e721f41ad8ecf0b9e529ca51536d90fa130a3aacc630eaa18029b4c62503e21c629abc3b116161c849ab4e398c4a172c71c535d8b9618949bb5357876235166a28acea6a7037433a85eaa69b03742f55279804649e2787c77d1e1d01b63be806c9a1f1dfc68753438dae4f62982c47926094b3e3c592ce9c87075c72152b98ba24ae2061c34d01853a3e40b8e8f005a309445a86df14821dd452a832b0f964e742bd9262a6830e1c07d80f926a515063be8540888700dc2214e29877238a299cc3832a4d30062cf8c0083c33b640f052799db249e2886ced9221901b6856806c90e305e443850f1814a43c2500d0ad140143be01290ee8a5713fc295530590464c12721c0971c85352636e8d48a4fb092493e51ed8ef221da3c1c78323d9222636c8888848f1df4123532b8d12536a994c729268549ce36a9272a5171e44945530b87763e52061c5d501853a2e1348e8a9a730f3469c52e3a7f6235295dc6cb2651423e2e5908e824b0efc0924edd84d23b7295bc3e927812ee63608bb8a2631b14898529d8aca542291bc5af2749453e04d9236967715948a744af895e2cea032c30700c93d062298f40a537037433a8d10a4ff028c0528498a4eb1a9c938c1e30de949b625585fd0d46152a933c45d0ffa22a2932c7290ef23ae49498bb5198e23fc92ec7f5049e4e2a91ecb7d247a2dfa6a2c3491a8949169498f0b1fb148ee1a48d01082634bc58b52299b1a217a904c60f2412185224ac4d30929480607b8f72a3ff51cc55c51f18c3a183ca7b860ca26744cc57f43b190c20ec28f7c91d02c145e645a88b9297220548bc51b3955a2c6c56991b314fd33de2ed8cf6a3cf18a48f850f98c4e425a1edc62707b621ea85fca6b136e27dc51790baa12f0f7443d4eaf87460eb45344d4384320de264bcb9d117d31fe0d181d88763350c1d886190c1e061c87c83cf91a2172c1e7887a87630ec46a1818718fe2bbc58688d10246385c5704c6b90c62aaa091c8d10c4621ec635812298ff0ec46454bb98c32183c72988c91e4521e626985b70a610ec664b8d4311a2061c1d886190c1e43e42e583cf98d61c7438a81a3038e07d21d8cd43192e061c1d883cf07a60f5443c8a9b150a29b400f8ac30c46479c0914879992e0ec41ea8d4307420fac8f38bb88763350c64b83a107624e24557887907b60f7454d84cb271e2a1243ccac5159623440c38a6d217e2b0c31185cb02461c7470c8b892972072440a92688763325c1d083b115722ba4227834f16ce29dc1ed83dd1d5d0ec66a18c9718fe21e420c83b107b60f7450c43b19566113c5078a47139e061c538909715aa48a4578907f07622a7c1ec8a88a12f23442e581230e3a38645c494b90392205496d48798e42173c43c83db1dff132c42f4c6b91a2172c6358715028a425a43cc1871dfe21e4091c8d10b961c7438a81a327ce07d404c80970246215c42a87e310493bfe4688e19171220541f5847d03921c6438e865d0b9632d48f74c7f9a86325c46886e9030e188c31391ef1dfe273c5238a0f18fe2acc2279229240247fc83f83d9153d48a63bd84c5183a511277fc6230c4e21e677f84cb069e0f6455888791505325e6a18187192e234443d86231586131430c8ac50c4e48a4536401f877a007a8ffcab307622a2264bcd4323fe325a914cbef07d548067b88ae315e229fc85f8ac0a3ff061c468887b0c4e186431183eb23ce47fc4ed8a1b14a629dc587948520fd47fe5dc83b923df29bc70b8a7097730d245dc51e791a2386460e8b89297211e423d902a992f350c0c388d110f618643138c9714ee2ae45748cdd889e479a64bc8630e42234443d86270c32132c66e8fdf17720e8c5608a6b138628ec501845520fd2ee620c8bb9192e29fc4fb8a2f08aa3fba66ece19171220541f5847d19ba32e28f3c34f075a2d9a8bcc61d1182073c0e993c90cb545ae23d92da9a87350c60e84c3191540ae00880151efe3df4039857923fd350e6a18b0513ae285c5278ac9160e11548158863154641fc53a8fa7156e42ee1d18feea0ff0ee47f7502b9a862bfc3908ac915ce173c4318ecf154527564ea8b0c9e2741fc5564d4390c6350c7898ad1163650cca748aaa9e27218c11c4e2d8d4a39da70bc721098a1dec85d902b0e821fbc7894d438cba385c6a189969c2f19748b54d439a8619748bc886310da21bc1f58ff50c1e)) (q (ReplayFast.packedGroup 6 0x453486a939ca197120ca474f8f868209741554f13821e38969fa8ef89bdb19cc1ac81e91f1d3246586872128b103a638380e910c20fac4318c911bda1b4c36b8e7b0d32389273dd209163538968658fcf22a137b6648886110c61c1c6f6861d01d24e349a78e2522653246430886307d637b43cd87070c3a03a48cc804f24be47c434c941f08de506c73d84f10a7216dc7898b05192229f273dce351cf6182ca3551f190c6218430e91f11cfe21c4a49946f135a488c11e525f9ab6507c9c64e9f9d3e10328a8cb0d15562a5455f83470492444a6f6c0e90e0e21841f588631bda4544a2b93b0a2a3054c9e986990da61b5c8a89209a71e4bca8a8c153219726d412b4ded81d21c1c8cc8ded10c6218426483eb1e2710a4a464ded90c6218438393d30da61b5c6ad941f2196004c00888752781356e23793ac97ef215c4268327068922a656d9055150e2fdc55844c994fa2aac54a801f15c1095e61f8ab682a72b84262936681d31c1c940886302a61324430920916362b0412b8f130da61b5c07444c982a61c1c940886310c248249fd94991635054e383928110c622a4430920904ae1a6436986d701d2511492f84c9161903a630e886307ba01348a88341275e356c6f68153065204249aa80e884af218430e8863280639fc306860f07ba21c427881091e0e39ec1a082571ab5497e6c6867324d651e44408e4b8f9e2a9a454c70725021874431850d10c20fac90493fb288a4e3434c86d7279a29f455f88a908b60b44abf8e4b1c42104492f538da71a39fc30788711e0d4fee430861d10c60f7402693fb271a39fc4389150a7f7013436986d722a24eb41a08a411ab5482630e83d3285648247378e7f022e3c1a9e6cc3f24d719cca1f48a9961a279c53e8aab157e289c22d8e4b08221094213926b0d32499c45487fb279949ae307941324d6044caa593fb06564852940c86310c24a045878ae31b521f349d8870727a64f848eb86d725e552667898ac0a503218c940548d910a220c9f7c7cf0c954dc69f7865aa5034a04430937107d6515e6c69457157251e458654579b1a4e64a2b9479868e10a41d1885f270e2212a2bcab11d1a36a29cccabf279631229b8c79d10c21c1c1f593d30d321b4c36b939926e20f74a2289b523954dc69b889b5080643549f0537195c23974390877b098a4eb41a08a4126e20a929e9d38d28f14a0638383d31cde2184431942b28f24a049a1caff161a490c58452818e0e482407683d31cde2184431942b28f24d0ca2b9280a41350ac1e98bd10c2a48241cc82590cb611c4520817927a550ae1e98e6f2856507aa3cd25510e22302a39c9770b7951a657094598ef62e62940cb0515b24a04580542b87a639bca155457a8ae389633988810f9e3892a2bca7d1caa2aaa9a1c3d318b64d0a789cf131559514611f8219054d5136306860f18325042a22c9d7142e293c5828ab714ea2a8c22d907ea87f326454c543988b60e1aa1bcac914ea4e8c5514ff78cb63fdc32b4f13868e3c4aa01c60f1cfe3424a01543587a63792a15c6d30dae181c51e8bd0a83f1b4c36b941e9cdf11bc737542987460eac5404ccf8746333aa0dc1792332045423780cb08120694075541795322adc72a8a6aa827183430784b128232e8c32d4303860608f2a05c60d1832194aa01c60f1cfe21c408c4307860e112a62dc10f18b54d0e3108fa71df211bc9a151999f4e043c1ea8ef90da6524c8cc489391264a942aa9164a7eb29041cd53c1807a00fc1cd4e4f9c9e0bda590d3c116424b6a383c8630e0d4d3e58d93cb2805084e16893f5269e20240098177081a084c8b15403961a2a545fb8abea7f705e42428011299a102403291d6a7eb202c167934ea783222c0098d5127814fce59f8076a7d752e472e4d65947a3c1c6b2910aa1bb437440053e3a1620b529ecc4e329d908964748cc70092089414253d78db64f5623b88b8a79f078c37c53cd83d23ff40f053c988ee4f060bb93811643025c36d8b21277f157442453578e6613a28dece23216235ec06551b188b642ea731cfc106cd1c1e43083eb277e21841f591bd26ae398c2d285af279216ac34c88691a8a4f3438391d702e21f3432c865d16622c348d88da927822b829e6d413276626d46f18b00a7931a645878af1160e3dc458d86731a62502c57193c18c521e6c29884b51a314efea538c9915dd4d5e43083eb237a398c4348d4524aa479c9ab93bea7675174a0b5357a7660faa92ac55b2ace1c1a777cb07163639d46524e63a37a21844348d451dde1b947318e2303a207540eb8e49081e42c432c844b00e6069406593569ddf21848de83eb10d235144388eef23ce49549c693b3277f4f2c9b288a2a76726d4a7d8b00a4ab28f4783840325b649541cf51e7960e26d458d4eef90d23514430887107d63bbc8f3938d1b1a4ecc5778abf277b0d1c8ea53b3a766529c64c53b38b9e48a41a38ab9156e52f455d538da7c21f8c71092b51c923ca28f3c40325b6310c8854eef90c246f41f588691a8a2c3c5788b0725e62c6c3398d111dde03349c793af23ce2b8c9d8938d1b514ebe0fb81a11e514e3e5878a97274e226c9c6c7cd27c121c604b81770cae196c2bc8e491eb61a5c20681a710e24d5e9ab856100360b529abc55d05a202428dec3eb10c221a46a284cd118e322ca5c91bd0d32) (q (ReplayFast.packedGroup 6 0x4e6228ec0ab0f1e0c1c5dc81290a3a1974326926b0d7a218443188d108220bfc032884f1022005442481770962510c3b8847104d64f7c442938e97732014a04888d85921f8c3e243dfa41e0f7a35ed3091ca504a60bc812916d50c1e055878f060e223464386bd013244041338484943b1da442848c180e6391a454cab71fe22a8a446c0ab0f1e1af440781230ed6196c27e8fb28d7b218418380ab0f1e1af41e748718b5a16a4686486b858a1032094c1291acd1af64318870879f0c245208b8b0ed90c1e055878f060e315c1e7430790c2516c055878f079e026404d880f220229843b584fd012a096c10a8df3081e05c43c790d31b76218c183464fa6ca17f457743cf81561e3c1e78c870026142e0bb9442879f2184a2d80ab0f1e0f3c326851d0a1612c4424865b102205c43b686970646161c2bf88508c9b00fc02087708a3b194c32b8177061212c402043cfa8b60f3c4028e21143a05c45e7450b90c23d6c055878f0ee21dac4088d5705aa05dc4318e490815134627e8b2a88cf0054009811a87bf3d2c56e429f95c60a7c55643cfa8b645340178015002601041d8d2fb28bd0dde726851c86131dc46ab876a824716b42d4876a815703a40558bb911921b1470c83b108ea11dc1f58863191652e460e8d51002a0044532812313524f7c3e7889b2a85054e7579382824711dc23a844d1faa359496d837720b102ae074886907d602ac62c86c1076102ae07480ab0d82186430781230f360f3a091c0ab01d21b0430c886307d62184a05865d024651349ef8c9902a5048e07480ab0d82394c60c865b02ee1864a0593e7111a1a1432e84d30c1e21847d381f511a24cf438e8d8d0b8a2304184846f18e6101c208888502450a7e54b801f14fd048e5868b1b27961d62055c86310c203a446881230d861b1c23380ab0c461e6c2e5887b239a482414f83df028a319c32693e6853f1e6c90493b1053d02ae23380e902461b1c361869910c60fac43084d1015639ec9af8d552759134623380e902461b1c361869911a2218c430879d27be014435e83410a161344904934b209217241539377060a1fb2268c3410f3a218c4308d8509a2430c9bb450b868201449d6844d26964e6415583a120fd119e07481230d86234423386230f36172c43d92b12399119e07481230d861b1c18486990156356c9da886127da218c85f846686134f4c6c5412390c60fac43080e90a16048c184864f18e6054c9d388a9098a4e147e78dcb1a5a2284806464f861203a409188610a162344431879d27be0144327844d273221ac34293e7068622943f7884f060a0c1c17d82a7081a05dc9a5486ba7be1e74468865702ee543c242934b0e320d0490d464fa7be1e74468886310c2510c0bb81712a1e134435e85c523e21c749f3887506860ab41828e3c89a30d046c2884f0b02497c3f6430981d2048c46883eb17a213442e283090c9e1c1e32e8c988c9f171404d88d10ca621ac2d692e88993415456d430990c6218426483090c4e36d2091c79b0245134643083eb01d21c1c5e88c6d08de516ca2188d10a1238dc730950f14b221d438e8719073e1724327826309a212cc01f4e3797a221841f5850b01d21c1c636846f07aa0e5c11f8c7310c2218c71b9355217f31cc8934e379b1a2c34510946898db005472e8f0700264bcc51e80112a86257c0188967073e0edc2268fee97a303a438388d10f3a4f4c9ef81231b16171463681792a1e296438d8bd10d024f9c12c84d1068638dc42a4c6d8cae196c9f3834318d93986a218a590731362e78391988a17218c43080e924aa4ad4911940905921f8c7308b4127c21f14223850b0fde423c6c593df02a64bb485f8d5922994f7e468879d21f1362e92a86bd229a362c22682c90fc61f146bb9398a447218c0748d5b0e0e00547838a3d0a16133c8cc839b211e0f5491153d387a639ba95ac0750d024ad299ed33d1c421f1a14fc79b0f420a7c35e885510ae0cb49e6d0c3277f0c1c2035209a092482424253b18f361e8414f86bd101621529d7c7290f6d4e665788ac1155a0ddc53f538f96362afc22d93dea71b0abc19a4dcba6be2b8c6e58b14a70b2294a5a909329814d5656d8ad520aa4e129a7c45b1d194bb65608aad152e10a4a1483471a7547c68f886270e2902ae34c86c30d8e02aa911d0592a86269400f8fd4a1a70d1417a82ff080d42feaa1944114c941fe91193df20fe434c85f8a68a5034dd403b526ba7ce51d292fc30726e9361604b809b065a355c2078407054e05c46c25223957e28ec50189c31fde2a6283fc9cf148e283c54f907f14e148261928854a3e31c6ca8786568d7b4b6c979910b20b21af47ea519987a62f445208398a2f3173c5595151a382124a8a6d0cb02ee516c9c08090a197025c04c93be8e0f05dc23890b127ce53c2074c70701d21b541d8886110c6432c4639179283a22e2865c09910e13c4e51e92ec8e1b08a4105460986621f2a294c9df143e295c5a4411b808200f430a40e98e0e03a41d8869910c6218408d83eb0dae14a42619399163514a67898b3129461f3432e94892afe14a495b94e50c120abc3864f139cd62c6a08dc86110c60fac0748f13023626d4a864e25821e0f547124f1390c2218c1f5870701d20ec436b86d307a6432c12e83971e260e6c087913389864532789d0cb1e26) (ReplayFast.packedGroup 6 0x88455f937707320e7c54a83a1079a08fc87081e114f908863bc84e501f203ec5938d23168e1f4c11043778ef228220cbc69900ca272c2e780ad0a1a0c2c5fa90111a3e4134a33819706ee19cc8ec86f30dea4d2c2c785bd03621f9a1bbc06513961a645fa90110b9e4134a338197015a14341858b1315562c347ce84e506e71de4675869300c62d1c4bb8b270b7a4f3a0cbc5cf15fe2c045518b0509c62cc45d684310fae1f541a6834b167902b605688650daa0c2c34c8197139e283c5738ad5294e2bbc44286f50856078c8864197815a219436a80650d32173c0cb42f98ef21e1456d41979a9a4ee49218cf0815b1b54032830b0d3202b46a281972302110c9a4864b28ba19cc2e787290597243442f419780ca007440a86d9118636ac1928b6e815b272c36a934913961a6436a8065277211d436a86d90a121a642e78cf10ce6476444284b50596104479440658daa1a640cb8865015a4ed46438d5b00ca205417c4305a022328a17cc30520222bac56282f915dd019640a847502f230d4204832122c6171c42880650af64592056c19710ca1b5434c80ad1946130c68f928101da21c459b42d9960617e458b40ad8daa11d45b780ad15ba192c26293aa815b11d45b786d506e61b5436c847516de1b6c6c28815015a458416c40ad8daa1b6423a8b6f1b3e1b6c6c28815107202b416cc5cf0d32347c80880ed09a60b640bc80cb0812033420885ed098a4b4a16cc0930eea12cc1948651081d065e36c86d50d32065c9da8c871ab600641bb82d907c609a423c8ea687c7205426583e30a6628645888aa708362a4250cc72323a914ce5768a9f08362a221f1c533060b134c73e42d9990e20541a0825f0ec20c149e882a7267a0f8c291847919fe0b644284305902a26b411d8335060a22c44274533a71217f45624377803211d40bc8b6f17a23a7a0cbc6d52826506c0cb847916de3de4a5385cf09864a048724197a8521b5426583e1032e0ddc39191d514322a7a0cbc0530daa18ac36d86d923c607dc0cb819f00e6068c96186590a66396aa14cacf283f2b345618fe30e46487aa0dc47516de219aa09c793222d502e12f8f3685e70df419d8cd505e508861108742a25f3cac5a3912f0de54e3619b938ca8071c8c76747618f321d8217dc4bf00dd0b6617d82d8a7f7025c04d83cf266d4fd61cf8e60a7db04c451753e386b22d3464b528f84c24a3a9acd3590cb54f4e23b88be9e67449c79953d184be4f3602682a6a76b1e4400e4f3395523ccc54953b188f251aa9d3c3d1009a3e3a829ca3720a628ca67fc34119fd4e666178b0ca70b02642ad8f7e854b0f8c1525383a7862c74554537788f24c829acc5a909623fda9aac0730aa202440bd4e7b8e4639ec767534b8ade15a437950e5a1ca2b42940c72316253ca67949280a67b1e6415252fba792508a699c8d50ca6195c2aa816b1c425122156c3cd073108d61a182350559110ea518b0d13ce297c5828aef15c22c4c5558ad10e521dfc26e8d330eba1fd422152f1961a2bbc5708b1325db1de469952b5a3322aaa958c81508ea22fa8c0cb0d13ce297c5828aef15c22c4c5688aab09ba1dfc394904108861d72222c7cf0889110e3f98442859701d446086d90db60b2c23a8e9f02f21024203865129a60b526a8c343055a0c1442842cb80260b2c6a88406992f2c148c08ad08dfb1b5404d8501192e4bc437e526b955643f454a525f82ea3fda911cba30c29486e40b921b0aba140c6278a41065200b441c87c4a437386472f832b005947c645f91f108f2098494685a90edd47c688b847ca37b337455f4f79969a3de288bc823222d46667f68ad089a3134400a5161a7a20c22893cb110f9e2c5a85fc7850f0e2a1a83fcfd70ac23fdc0398c10992f208464b5055901a2e22438c479288d1bf67bf935910e21bf27e7c1e914d93ece52c839e9f4f11e445f4e838db21b6c00a4e7b844633da730ce4524d137be5ce847d148237ba729c6d91845362e3c78d8a9c9b31b4091865a9037206c88b4e4984c20f4c723cd891b8d38f609184b1061138de2ae8f7e9c33206c3e54db5858236d446393d69b9705dc6ddc4770c9936d616080ab0f1e231c26694b91b1720349464d858036004c28188231d05359e23a92a69ab7208c04984f30ed5355e23a8de09a0f208427e876a98b309a43b74bd191823924a6a4b5996b23922326c097179d0c9e643801285830b04055878f10c231b4193801b190e004c363817703ae388c9c088631c922304683432781560b043c78c6d10c2218c62c880518f222349a88171064e1b1c5e8864d0aba40047248e2298e7116c55f4327879e0c9c9464c5981560b0462c809702ee075c5e74c598f1e218c6368861079e3164326801122fe30d262cc78f18da0f3c00c801518b220448bf830711a24f344274c6d8b5e16cc3b54c598dca4c241844bd183aa075c8de4bcfa7c6103a193c81b059e1f2c61a855d00810c1e19383230ed90b0618380ab05821e3c468880f0b8a048c42a884d06024f9c3294233846645825dcc5011ca50b0618380ab0f1e2ee4160801b190e004c28ec1771fed0b0618380ab0f1e2ee4094864d24d61474160884909622f3a160c78f012e0b041e78406979f1474055878f060e2ee409486bd10c61dac18487710fde20440bb8409089a11c413593df114a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c1a38d8d23a901ae1f980c900ca01ac4e78a47141e2acc5748865075e1ca454f83471e7a2d84562844f1b463b3c8e3824d0ef233ac6764b6191864f5c5be92da80d70fcc5b081e10e5201aa0f0c5cf10ca07825b0c0c900ca2d8446193d716fa442a5b0cb6110ca2c725b0c06501920fcc5c48b610ef214cc5fa8bd127b221945bf844d130a0e0c1a3934097a31fbc5b84b8991864f5c5be8a6496c321945b0453389ca14ca3d3c7a723a92d8657f8ab715461ca49de4a118d4e347c0d886f892db042c15647e784c24c6a36ac8ff168603e439945338d464042259c039006a473c50743e3a672027c19c849085b7096c88042a7898a2b7a064c065019202ac4118b88819303242998b03162e19cc032932508ea3efa079c0190da9032603287e70a6603cc40f84b31946376445a82db13aa061c192809701360f8c153922b0f9a55fc9fb885114223f7463780c90a3f0d7432b42a7903e376445a82db030e4b8c192832f089a3e9c04d8abf276e0d3c3908779075e0e1c0768bc50c1e1414293851f054e25b495f43e380ca207c6ec88b505b6061c56894891aa62b241928097013655fc9fb885114223f742db8c6f0df604247e742dba7f620e49ce40f38fce14cc03284b3194620547d38dd9089a0b6c079419788323d92079c065013628646c689d5012e130c52f89e716262afc1a783af0ef2217c873838701da2f1430784d3032e141430f875914fa1fcc079929685b7019425987e70a66328c40a8dd9065e11347d3809b012e0b6c83f8ff7178a055426984f907c61ddc1e743e39432130c7158a27157e466494084c5069e0ebc1f1921f10be145c87381ff04e643ba50ccac915a2490c5664a11812e38dc04941978032065a504cac9089e2ada36ac4f124ed12ce03285f30daa12cc9588d448a133f2c1f144b38daa01943f385f30a660c2c44f8635102a3e9c32887a50966275428489cb8ef2173c4e591d9097e131c26286731a22173c82686a70d462fd45f690c9147e2abc4ca88e712060ebc0698971045f34a41178cfa8a13297c4f38a27160a2b4455f86a30d4e1de486e850893972b2455b888b8e42338a438cceb0d264a6c5a3484797ea44ac66382f105da1d0a3f3c06525611b6635391468dab14cc2f980651bc2355c23c86511bc20cbc04b809b27f6247c90d4651898617e69408b36845f1a9c39085cf0bf603e43ae8b75097e49b2110c5cf209a2fd457f8a4f1592088439085fd239e2ed4117453380ca20545b84509a7b22d821f9c0651afd0f8e20a849105be0fca1bbc415168d0b6e00c8775032f12c47bf40658db21b6c03281971b1602aa0cbc6db0db201940098e830022100c36a92db0d32065c16d8e5d284e29940098011008200ec00e85cf1a6217a44d284b51dea14d216dc0650db21b6c0cb8a651b2a004c741801112ce257c01884030daa4b6c34c82db06f6359493488651faa0d247ce83bb08263d0469783691a3e404406a84e51b0e03f42288915238e44ba1b9cfd51796550a16dc87d0db21b6c36a92db00263a0c008896712be00c42e78699221621947ea83a9068e4d4c68f80f901f61de475c92652489065e03286db0db201b64068a5480cb0194036819705b50c1601a8d8685971e5c40d41978156207c36d86d90daa0cbc19583cf189e1f2c3ca90c680db1b541f180651116328c34c86d50616019444581971a8a0f8c259837b13aa0b2c182803909a613942718d1f0ef203b49d8946717ea173c23c83730a123e747e880ed0f4a0ddc96a8a95073e0f1411f8eb921c23c2c036437781da0dec1858aab06ee48ec7a18d868a134ec423c8b0524561f349bb91b5073d0b2e56494891a4a28fc503830509ca344468f9275059512ce651830b0a122754182803909ca138c5fa9467096514265648a07147e2b2c5689489060a139426e91d924ea1bcc473934b28e512ce5b08443957e3a145f643e3908e01921bbc3a1263a3aa21b9c5cf01623eec04985ed096a2842165cfbb1b0d088601c8aff156e13942718b60832f01940cb84d3108e222c36a86990609065e40f86db0db21b5463c8e7d243502b61d78ea080cb205403280ab216a0b6a032c6d500ca007405681971a8a08846518ac515d220544618865131e2a7c55984cb0826113c697940f14e23edc0268cbf1fe20d04a28422180ca1b540cb869904420b2c18289d51a3e519c1b98b01159a3f44589437389c613945fa80390b9e0c2c394885f01760dcc1bb867323b222149a586731f3a49d447f842b198d0dde05d80ed06162b4459b835508f2348c1cc80f5079a29f21b9cac9160a15f49158355196e19ec9c842cb844201940cb85cf0473275411c8b01159a2a9c7c68b1284731ca48728239059508860328197102a0c2c34c88c310ca173c4c7822113be295c5848acd154e2aec68f844f01f245f2110c6990daa01940cb8d45118621942e780ad0a1a1b6c36c946703c21ca4165901109c6139468f80ed0b9e41345fa830b04422a6c5b092c5153108867ce837283c32a9456583492451065e4e582d9139611d403286d50c6a065c5748a4715d62bbc3948376832f272c056850d00ca1a6431a819708ea173c6c6830b17ea404468f904d28ce07849d982211602192c7ce87792a364324aac4221a8ce0dda0f0c0ed1b1a0c2c5898b0d160a3e74272877919d6) (ReplayFast.packedGroup 6 0x209c021c06b00ca03241108043022e2f14269860f0472376417d808f0fde04a46c6846709e23fdc0ba8041262a4a643ac89d488cf363450c863312da119c57f8b0d1f1a2a92021c06b00ca032411082391bb222e417d88330252061c047850724e62f5c306944f01da04340e68633255a195c29a865d00860d640988b4d03d22c12283c06500d603241108239011e376417d81290fde134c4ea8d8d08cf1de43ac42fb80d60194064822121e608e60e981cf26b22f12110c01108cd04a603580c900ca04a43488466811f01945bf406b80ca01ac11c82211a8a205c45a82fb00d608e403282211a8a4cdc2268817159e03241f18abd069e209c0478b168887398c2f44221847201ac032822107e7156c40e93850cb605bc74042fb8ab62e3c5f38e5f18361db2110c065019201ac11082fb04722684971939308f6141a110c2fb047201ac3d280c9113e18d43288ca313aa08841f98509075e110a284c5cf17ea110c25985330db20d3c2278da3070644b41c3824f049a2c9c07c8bff0a123e02110cab70ef208821f9cac9138e281c51f8ad129122abc93481ad1a32131c8648533136a0fcc22b8b27168e272c7ce465185f608e403580c900ca4cdc40b88b5089a4b8c65186510eda08fc353835b07e602b605684428d7f2c1455b834f011d0fce2e78ac9138e281c51f8ad129122abc1d785eb07e64762353c4cb163a439c45483850ce62fb45574651902e1e443c988390a061f14627850b842a09aa1f1d337102e11ec52a422195fe2b245048221069e0ebc1278384847301ac064806507c608e432892fa847308e4a11847722864f4a1f1c06b0192019417d850b07c62c84328c81d0ab62cd432d8f5b02e24fca285c37b08e6470c8a68d6487c701ac444850b08ee0bec0648e5d2216004400a80130806509c23b8e5d23b20ebc226912d0b9e17ac0088013002a259c018895f136a0f8a285c065134201aa11cc81d047222d217dc065104e01aa11cc55b166a54ac44882c90f8d08be0c48b4683c31c8c9de40d391ee331c46e86d501f24232035c06b05b2034c0f0806b0985034e032863500d608bc57781e115a2034c40988bf089a162c5898b0d0e52173c582885f06ae0d5417d86710cea173c394885f06aa0d5c7678a2713ce297c3bc8b8904724a243a287d325cd08e625f8239001225dc35342fb944e279c52f8d1924ea08e625f800916b625c45938b3b056e1fd45c240d380ca032403580d3045e2bbc0f08e5d08f622e445f88330fde173c0c3823912da18b417d84b51a96381468c42fb96262c3439492f10ef22ea4298422f83c201ac651806b03c2130c03581e101a608bc0648065101a22fc23d8e5d1a0e142c2c5844d16262b445828a2713ce297c2e7928123aa0bec1a4835706aa197433886750ca23c4454a8ec71e56331c47b8439121e12fc73385ed0f9a037c81b83370672214459385b71421194645f847b23e22cd2285c3c707760f1453e8aab152a4b6416d810685f72b445828a2713ce297c2e791d506aa3ae468c912d098a12fc71584390fce331c7638a94845f2c4c5688b05144e279c52f85cf0eee1e443c98e2b25022a5490f885f1d9e3ae42628ec706ae518c2f688f700de243c67c804501bd0786069837b019201948ca84731026142c6b240d380d6194417d806b003a032444f863501a6273c5238a0f15ce529c5778ab315d62ba41d78729234a221465b8881082210ac3e687d511ee018c66389171312078496d858b102608bc47f86bf08ae093c69280ff071508be0f18cc9224a1bea0f0c17708ee1022069c2fb00d6034c55f8ab724862aea069d3431b1a18d425988470ef20ebc5fa85cf176a078433991d90bd6490c52b8c991d724324262927907e60ebc8ec84bf0ce643242e78eb914ae17ac36c84571f8e14a4481895301a608ba0f0c1e11601211e1d784b317ea4d0c6c685cf07d2019452f8b05162614cc36c877919d6497459388ff10e2211c49a8813117e1134896849126720b9c3e98742926b03240328e5d0d23372c0bb801b1fed0bee035865100d60bec5738aef24862baa17dc06b05f603244068065117e11dc3bb928d089a1a4449a8b01157639443c3878514f22a4456e804d09ee170c29a84b523b124d640680c900ca22fc23b8777251a490c3bb806519361e1c32e8a8d16d60b6c9b746918eee019440688bf089a2afc7888e510f0a29f4570804d09ee170c749853485f701ac032880d117e11342598bf505f6295c580864b16262aec7a294911a2232641f9d12d07c7173c75c90c9097e239447b89111a520e1c5b380f901bd0bee5fa8065101a22fc23b83e9019207849218bf50b9e113452f9281157e39741d786d919d6162c89682fb0bd21d1473385ed05de3cac4728b2712ba0f8c6ff849106ca10ca1f1c8fb126a0d441a383e304590bee262928b15c107865278b05156e32dc3e78c9b241e1c8c6758e6716621a448d282fa80d701ac064806507e607845bf8b7d22d50fce5bf8b7d08f64e4c98f8011135107861f9806b00ca2df40f04b8999d6173c394885f06aa0d5c1e28ec7225a018c4bb86a726523e02353c6a7142234c42de41e183c21ca403280c90b9e4c5c432923d16fe11ec767926883c303240328b8903c101ae1f980c900ca01ac6a28b6191864f5c816406b87e601ac5758abb10ca)) (q (ReplayFast.packedGroup 6 0x27562068407039e4122419c503258e026c41949cb9e9a4adca2549a995a233cc56649959d1a2afa4aecea128020e2a49cce75163524d657d87cf15ed22a66fb8ae491230a8c2f68889898a2b82438c5c917ed211e22d8ab49067203c9744827860e31ea411c6cd180d07b608581ed01ce052240ec6cb0e291f9e8588d7b08111bf65568ac11fd22c6a372cd6928962292370caa3156e116c66744db89ae136c59446db9de22bec32f8b048dab3c0c1cd83990d9a1b2452046c5868e2e5235fc85f213a0dbc1a686a79686109c66346918f2e3922328c4b10c13048c2b045c1983618222d3c1d50a4115fe47389690b9e347c2fe8d87000a13a2293ccd1172e1fbc67345218dc2002c37245078a3e141c2f5451f8ba2173c57244df803608c45ed801309be13d471a45098cbe119e34d84668a0f3bc432f8afa89bf00f408e84d18462096415444959b8e09846c444518672114481b44679a32272437984b5092910862d385b30e39101605b818f16790fce1a28321064a101a1f1c60f021a08821d6c38f10f623441f582c115a621847d88b1a871f0f6455683d315820d1c1ee8a7f10c2340458d4373939a17b217dc253127224f45ad80890bb21a8c26f85fc85b3002c56341b38cd232d2064c1b303620e1a021c2bb0f71002e00586c50192010a11cc3ad14f504f63f18a29109d010e00586c5008604f45aa42118b8237aa0cbcf07147a0dca0c0c81f1f4d05ee33d8b46808704f4a5c804280cb06bc0c0901a8087010c0bd800b0d8a508c09e80650472300a032c04302f6508c09e93d7159e019455e834f15da173c5888211175a2c2a021c13d297204f40bd800b0d8a010c60182390441010e02182fb027a05ec16c8289159a01940cb8aba85b3010c17d813d02f6002c362821105b2019481588b485b30b645628ab3032f0d3c227800b0d8a065a16cc00b0d8a22e422690cf05b22abc00586c50a3d0b662e783af17ea41341c182d900161b147fb8657093619746948bad2ad9084609e821085f704f40bd800b0d8a4f5c14b82fb180622d41108b8b283a16b45e2861b28210bee17d813d02f64f5ca5c828885f705ec021813d04224f5ca5c800b14ca4b6c6b280150022004c39485cf12ce257c01891d5068e0d4c65b82d9121e34a4271860101ee0e0482c80df0eba34443bf865d26ba269216cccb705b2220c440842b0cf623da16cc7d50fae23da14bc47311710a2600a8011002626a2119c1eb092d010e0bd800b0d8a04f40218c03116a08e41108b8b0b5a50746ba8bc50cb6186c2398ba2808704f4a5c813d008608cc0bd821116262c343948e5d00ca2cda119c17b027a010c9eb93ea8423002c3628bcc808708440bd800b0d8a08cc5f880150026010a119c21100161b1445c8683046600549958b3927423fda119c00b0d8a1a0c5c191308423002c36288b90d06462a0c3cc47070905ee00586c5027a205445a4175904622d209ec8cb001504a669490aa8233173c1d4929325363ae429986d91691019636d8d9a8017019400580c9a0aa02aa056d1bd14f901ae2588502808700447fb8f7f00224d542b0400b8016010c5678b030a420194413806516fa002c03580c900ca508c11c8b7e811f4b9498140438086002c03580c9011e4bec40e855b17d6470c5c8817102f2101408c89f2811f002c16c8043801603240328b608017002c032806b008635d46ec8129011e0fcc09e8187089a02640648e9302ea2f149399307021e0e3c2a685a1015a14d4027817b0cae19747ad927b0d2e1fb40d38851052e0de49f1417b809e055406389e102f6430c428829706f207de26192b482eb35d46ec83f3027a026427a85a9015a3dfc329865b1fae005c7ad927b018e05bc43381f705620f341bc814905123a4209ec0990a021bf42a692728253019403580430252002e0218065001604d640991948017010c035800b103a156c5f591c3172205c40bc8405012a04667108b40801701ac032800b0c1a2f140478e93008602640648867165605d400b8119027a04d4108854d0ca615fca124211a2c60de472782328017002c6c6808f008601ac064806509a616c42d484fb0b463764329865b003a3d6c0b8840502ea1a5c2c38851068a219c1188217047e36bc9a1400b80d6023c0328e930086026406490950a02208472984d1178a18340ba801725f2084408c876b10ce04f409a842106f2100400541758192019404a8b6b1eb60b548b48b59242904a66ba8b9d1bb1023e021806516f9010e03580c900ca0884021808f08f62682056c6331fe9023e0218807011e01ac03280c90442010c4d081cf0cae196c2aa869702fe4f2497182fb03a62f142828175255a2754286865d09a602b41f18779025102b6035806501920884021808f1342074c30793c925c60bec5e2850502ea4ab40e786570cba0d6432d85550d2e069c2268527030e1afc2338bed276e02b41188c96815b02b40f4823f13da125a233d2e3247e046a1f1c00106b22b245038a3f15a237b47748e572192167c18e899485f7010c03280c900d6088404793c9266e205c1f1844d03a6073c7cb8bc50cb6195c26985550cba1a5c0bf81a7247e4c240fe84671c561e1417d89c7140e28fc56884c5219226447e6446784b6315217dcbed015a2a5426290331ec505d60869128825330bc565408f80ca) (ReplayFast.packedGroup 6 0x29342e88d5a8b2f0af4a1183af0b2e0194979800b149a17441378015002600444af803107d22894015835306a217ac2f486430c82060c24f84c51a5223845a18921122223a40af80df0096077c0db8130944b00545128fd500ca4bcc0058a4d002600448c68c318ba2443a512ca2519323972512c06525e6002c52685d119f60194979800b149a00543d682890016230c3ef8807116e1f143e183ff0abe15e444e47ad8ba22eb22cbc06525e6002c52685d1002a004c00886990b2e27a46bf886514ca3f540158c308b2f0194979800b149a174400a80130022259c4af8031054617a465b8cdf17da22044428d6505e215c466388f7123a25ac8b6849f0b2e34a42a487ad10bd1d5603292f30016293400a80130022259c4af8031089a1d5472e85d10cd2145465b8cdf110217a4208842b1aca15c42048cc708ae11640aa88ff20ee165c95c475580ca4bcc3aa92db089a4abc0058403149a197c512848923221bd2512c06525e6002c52685d1057a508c5128d65075e1d5496d844d255e35ec201865f0bd6005400980110056259c0188442944b11347838a3d27e91d5600a8013002228944f487551af721947ea475580ca4bcc0098015002235ec4c38d6508ae116403292f3002a004c008802b001629342eb875519f7299467d885e8eab01949798d65002a004c008802b057a508c1dd800b149a175c4b3895f0062217c395872d17562c9c5ad80f90ea935ee2268f07147a0e7c7224a2580ca4bcc0058a4d0bae09bc00a8013002228947308d61832e00ac6adc85f19f61c845324a2580ca4bcc0058a4d0bae113400a80130022359422b84591ab60a246b08c99005628945d688cb17c629926b0c01300223f545e7817d00e210dc6f84d5b80ca4bcc0058a4d0bae004c00a80110082259c4af8031147a313c5328bab11fe356c208842b085a102466381550cda191c2b388809ab70194979800b0a2a2932032c015002600447838a3d1b0a01922eec5d70d5e3ac42fe84a50a91019600a8013002200c44af8967057a508c2ee8e5d177e227c1378065032e12125dfc3bb1fdd019615e94230bba39744528d8714ca1ff460288a71af60054009801112ce257c0188d6122160ebc5df8987069e1064954846d09260fdc4848d8b00c92efe15e9423002a004c008896712be00c42ee8e5d1ac2442c1d78fef1faa229c34c8bbf051235ec201852d1ab62fe4a0489789b172d9c07b885d06a60d4469186009ac3177472e8015002600444b3895f00623c1c51e839d07420f2c7f78fd4977f2efc8ef8d8714c92efe00a801300223c1c51e8d848bbb17747838015002628f40088bbf1aee35ec20182bd2846227c6c38a6523be0a243ef88651faa0eec6b08a4d17f2356a2eecd7b08060af4a11889f002a004c008896712be00c41d7845b1b1629948ef82890fbe21947ea83471fe2331445287ef0ff61d3c3a987571ac229342ee8bf908da21cc2ef8ec29ac3233c341808b113a213c2088d609b17116c6c3c013002a00440208a3d0f2635dc3b74d7b9af6005400980111e0e28f461f88a7177f2efc4fc4d85889a116c9ff4d7b8d321a946bac22125b5356e96d8d53914e351634c82209a27004c00a8011008200ec30b8d078b96493a67dc013002a00440208a3d189e1c8c1444ced8d32399215ecced057a442c96d8013002a0044020803b19f6269462e84031a2618a468390589a27004c00a8011008200ec67d89a50f3638d2676ccfb134a1e6c00980150022010401d8cec9a0f4804979800b1ad6293267dc013002a004467d878f01562934673915899f7131467d8a4d0ba221848fd8e5c99f7004c00a8011008228f43b880aa99db187471a4ce78ba22e7e3348b6487631e3c63c42bd8026005400882bd1e260f4c7838a3d173e3f54673905901b60ee4020803b07624b6c67680ab19f6317430e86e30c1933eeaa18f07147a2e7c7ea8d81134933b600980150022010451e878f0ee10ec600980150022339c82c8f07147a2e7c7ea804119da1e3c1d84ced8026005400880ab149a32d4334915898bb188c62e42bd9e0e28f45cf8fd519ce41641dc8015002600446c588c7057a261c6898c8a99cf0054009801107aa4f0262ec79b18b91f9603882c90fc91cbe2ec872f10bd046e00a80130022229c613869902364b6a651d40511452c7658e8b0489bf185c27c8612835306a434a41098c3e01341eb810d0212137c0204c978ce62c6a5c5cdab17164ba2643c10d02120c9c01e4c7b8c1607541844c6f8c3a13e43ca860d18da0c240ea861098cb03642f54c4798ca3e5c08692ea986b21741e08368980f0e342268cbf08260d2410c83f506d20abc066821727f1300e8e680991d322fae38a871d034607d22a1c5430fe61ed22eec34710be33141c285df0bba42625f3ca4b0016298a5edc5d10a2a22042f482f1031e15c466388e512222f6c06f835f21d2217a5edc0b7221d2f4600280b5257241dc5e2c5970a912ea6352869b1582002c55a4b8b8b9a01d41a24b899272002c49a4377882e0dda50cc5d114312e0e58d869f15f52d8663c880524c61f0a5acc4c5292d2d569488f0696832cac55f4b37839e120a59ace85157d2cae58d9365187d2c8625690ea963b2afc58d923915f5286659685e8942330fc55949f38b9e2b9a4f6cf710016147a4f0d19f157d))) (q (q (ReplayFast.packedGroup 6 0x7a45568a7f07ae039c6fa4709900a1e4c020884f06820d0c42687c50f8615d42d080770022420c3b58c1b24c64a94711932a808327a45608793100a2c6438487df0f8a1f0c63b90830ed6048c11f825b09620104008871100ea306c0b9888f10ca2ab41a383af081211341c247118f261c243ef88050f8a1f0c841876b04b631dc09180110e2208fc4f48ac116320ebc03b87e51b4a2b4a388c4b1008201cc038816724c6306c344889316d91c2601f88d28dfb324c9b046ef900a1f8442885778aea1f0a01fc793100a2c6437e803f0aee1f842e488508aef2c6437e88cf007e2c6c3c98c770e121f3437788cf0f2600fc63b87090f9a1f8c71088050ed61c4400894770aed1c46512857702d61962384c80510a21c4438485c5002234cc5b045779636474c57e403f919e212c420803e82270d4486b403f86820d0c40289d100ee00fc70e8010807f20143c9876d068620144e8935115fa01dc19b89e915820ebc58d879304b60a3c74b87c315a615dc2a9803f02e61dac01f8099147a044c06580cd054528f62698af10a06175c29d8625216618024e8c3430f26201403989d114ca1f0a4e8c341002238ec039879316c11bf64f48ac10f26201458c8a3d066e0d0c1a083af108601dc37e8011090a171442687cd0fbe2c6c74b8ad313a2318c636871a98c707cc96e950f081127463778b1a8dfb20143c986fd0ed9210e3f085c910991bf64f48a3d06820d0c3c9880504b60a34143828f0dfa1f7c34687c50f86213444e8c1b0aea4a9237ecb19066e2b041d7823f16363a5c5698cdf0f9a1f84710884303de318c55686fd13a22bc432e8f6d0e35318e0f784372aca388c38d46fd95822ab437e8c63019a03b407b814914fd337e40287c3109a15d45324a3d8f26201458c884f0b0221542e28c77002228f43f188050f9629965128c78947b1e4c40288550b8a213c3e68e210b961f7c63b801115c61f8c4f48ac10eda2c6c11f8c1b02d20ebc658885b11060e1420890b8944b474493149f99836420a4f4c2610f26420a4d2c66915f112a640884a88c5f1c6c38c85cb0c5d159e3578afa8953203c00842e5964e239c5a3899f22de1ffa106c3f707ea1904443820d0952159c1728ee0930f1b7436f84f90ec20042152d3cd054925e6562834f1565259e1e68ef892bf20347cb41878fde061a3aac625009a341a084c4f102111c3623c847b251e00422fdc04d1e06043c69a81cb1c11165e01a803718c6280a18fc8a3063e229a201c0110d9e3b1215ecac1168a2aca0bdc47b0021022e4f6885e80db3a945454065973a22dc2d988b88063026c2424013898a29ba008c01125e600c40368a648023004451e8013002a3c1c0188a650116019208dc67b0faa2202045c7ef14a901966c288a48063005400880130b2e27e451e8031089a451201dd34b0bd100c601592f3114e22940bd8d4525b600c43a891d480631d2c01582bd0022004c00a92f3114e2294602811b02f6351496d8bf912f2022c3fe896700621ae459384030076257c03289a50b96473431291d5239e4164396872b01e22d6a032c02b25e60af4a1180652a861e0445287fd180a005400980110062259c453811b1a8a4b6c35c88f9125623fc4af8289078a44b482781eb198e0cec24b417b80564bcc45386991aea004c00a8011057a508c03295430f0200ac97988a502f61d5c42e885b0b2e046c20187fd0fde301445391df0e9601044b3803b12be00c45fc86b9239e25e459388f90176022c4a989191a2a03f414489a50b9614d497484b5119e34642558e5d0cf6152a144c0450b7d05ee15e942310b60194aa18781078a00ac979875d002a0044009811b080622943fe8c05114e1d2c02089670076257c01885fb25b644b45fc84dd09c61ae44bc89a505122c9c04585cb1faa14d443284b51cba3464654817a8bf700ac6a992f28b2f0af4a1180652a860f143c0802b25e6004c00a80110082259c4af80311e0e092422d929f0716444c42d885d06a630fc2cb88a50eba1a642fd81bf0ffa4b6c59388f90c262d6c48c84d7093a03fc4d28617080617a481b833b1e55165e61c87fb0b361d7a144c85b06960d3446e8d1512061ff43ad402b801629342e880150026004415e94230e42002c526802b1cba217c0329543195e1e044b3895f006219a4151951b0bd212fc144821d0e7e101444342898016293400a801300220af4a1180652a861e04390951b054632bc4b3895f0062463c3a182890f9a201c3e187c50a7a157c95c807503060b4c47b8d291ac900ae00a801300221c8415e942300ca550c3c088651faa0efc015870c832f09241d987810eb6216c1c48385037a1cac3af902f1a1e03dc07c8d231686412c80e406580ca4bcc00980150022002c52681970cd227a46bd82bd2846165c1d7806525e6002c52681970cbe100c33585d10eaa0054009801112ce00c40158cc5130e0dac2f689cd098a03e44d28d1325b5261e03292f3001629340cb866b002a004c008895f12ce199c3aa82bd2846165c1d7802b238e2d1c4a48927198a197c13780db20f6447424b459780ca4bcc0058a4d0ba209bc00a8013002235844fc419780ca4bcc0058a4d0ba20af4a11826f002a004c00889670062165c4fc8d65130e065c1dd802b0826110c2f54597802a00440098597130e0d3c03292f30016) (ReplayFast.packedGroup 6 0xd3406a836a8417216442e820a992f100c75f8c898da222e2639d0e921ae0ba41124c2b805a2e7416d8b86897b3e1c3a18741044612f2607c617109530360b380ca9803186c781450f8a1e17a21e7c023079d2ee679f8c008c9f227c3274ba990fa3cea36ac5f30da9101601184049643006c5904b3d921a50da456c37b1159150e3948542875b002c1d64a61902e2982326c1730c9905f64028e8082db205c3e1409182da02420b3c167012105ce0b98090822b045404840e181c20242071c0e3012105e60bc8090816302c40484019803205f200bc01702f9047600b811c945b11ec52049c594e6145453e461389ea187c30949b783b61c5a43ac65f24e121062e890448ad3174433385690bd1060604d80970a42060241acafb160a1a6c577481f98e62c6a12fc25f15311c4e58281e914f91b568ff946d0bfe328407b8a6e88073afc23d84028d7b232445c88b7103e1b4233bcc97160d05be0b780908c3b173c5fe45e18c2e3032117c491092608bc87843b390b222042f08740832f0ecc0cb927d218203ec42c885b218a23d470989028317062c0c986f48bf3043c36a44c38cee22021d5c3ab1fdd0f3e32186410306127c59e42fd87aa18847818b23079e28b417e43cf8c422c8c2808f0303ae389217ed3090c16120216dc1d7079d0b5e57f8f89160d0b060f386f8855712a43b742a99d5e29ac1dc8a9884bf116c556423b956e2ea455941f78b8614e2063c0ab0f2e08eca058c2b00160b04055879702a6097c00880c710c621840058e4d02aa07da063c79707ba189c87c86c3024639343298fd7018e1c4c0a6425f82a64f7c0058153052a0b04430800b1dde39ac261936483ef272c0fb423b82a602ac00582c110c21fbc9ef84a90476097a14ac621021a271212fc6e51ddd08ee1ee810b17bd085e30e8c2082a702ac0a9825f042e402c96586d70951085e055886302a61a443cb82ab068208ec155805105520a541a0800b05820d0c16b825f042d0aae028825f10c602ac0a9879705560bf400d82db064e1b5c00582c110ea41fc30742fd81560bf430c86c1181e1af45dc8d0885fb002c16088612265097e055886302a61a443cb825b04be08ea154c0ab10c6054c348879706820bf4154825b047702ac00582c110c2396c62b93090476210217ec00b058202ac43181530f2e21841438f37106a21ec11dc6192265054e43180ab0f2e002c16088611cba01440a983d304c242246448d3505fa08ea0a9c15315363e447ef41539396054c53f8c9317de2bc20a9c5f90996054c68089f7145e26dc7f74e5d90c2218c72e80ab0f2e002c16091330c4623442e5887b0d22397c3f786e49cbf1db414688549cbb002c16091b29cb7005c72d801125be31b472e4e5b8dae396a72ec12326e1396e00c809924bd394e27f876a82eb22e461181751ca311dc0084e4f8d9622d2724cef11931391e5368ac3003e2a12722cc9f002617a271dc6dd16f538de64f8a7c9c571a7c6f14baf84b62eba70ec32b1ff601ac70c4cbd805a205c5c381d70a42019465e85af1a192fc65f8817b16dd299e82f8a669c1304e41ce4e059566175c55a4dff955a409c5694df995322a0c535801f156137de04c8097104937c65f88b6f132605ea6f5ca8506922a026ecc455158d372e5468c271511032e065809096df2dbc3688b7e8f2b22dc0eb88b482232b4c1a48aac807b044401e461d8c3a1e5427c900b1b7316cc4204daf947e281c0444da3a44a00426cdc0ed23c1365e3e78a909b2b189438f472d8e5a217c104875c8d4f00a461e86a706dd364e76f8ebf1b2e00426c5ca9f1d661a946c3c00b155936160eb85209af70d144284d7590260042072c0e501211b4636786d09acb16cc29046d18da200426a2c5af03aa0042603c79313d20984603839f01da1dc43b684d30952045c0e681d515e218042eb8d64980f35146ad8d6107a62c6455682610f261dc43b69101079e36e46038ad29acb4d6457e4c078742301a6b0c2610f26391a6adc2610f26356a6a2c2610f2635146adc3cb1b124b826a2caad0f2609843b884ff0eda12a463b801b13d235126a9c3d12619351658a87231a8a2b4c4f68ece9a8b36e41cf81cd179d34d600d8eea905f23fc416c9470b71202e417882d0e3e072c38a48099012202c0084d13987a0dac014836f069a109c86b46bf876e08a43be872111361d1461e836b0ae212fc42e86be9a1f07240e3839e8063026401844bd96b612f45a34d078f3e0a922bdc7c50f9615ec2af4cfb916a22dc6cf81d70021337e23790fa98f7026404d84828bdf0d842f74c63889a371a5b6c40d080e073c2424b6b9f563b2a5b0c47708ea004236fc6df0021299646a8b6b01211f9e6fc87e6947b0b442064a25a4c61f1a4e8c72b1e01224e7df8b16911f13fc425c60d0d9221063088c7b0c191ef6008826b27291c466368308808315ec93180408e13220458d45778cd22b9204ac6150c1e13e4319409383ae364a048c091012a024c00840418f7a1daa01fc03f160e01043e687df1636325c4404041808227a45608793100a2c64426884f066e0ebc3848b1b108215dc388484195823a5c5694711900a1e4c020884f068601dc3848b1b13d22b0458c83af06820cdc426803f160e1f0c2d09251002205a43888409086e4722388c44d03a6072424884970852)) (q (ReplayFast.packedGroup 6 0x3b483f8389093634a25acc4f9181d061e0c38b58985734442f48f5321b1061e56293891bda2b441bd886509962a6c9de8723159a061c0058ed518562b1c3b588c509a62724564418786ca2b3c1d7837b15a6272c0c386e49bdb0d945678ac5075e0dec4e38a3f140e21f465b811300162b4c4e58e4711ae39746df86e51cd6545c08f88e5198e24ac7308232822732dc4e38a3f140e2b1c33482a3221e4cec8648d3501a2044a5accac516b22b44092c225119e04925accac5044a04945ac88cb15a52d665578365159e227c6f695170c3a3b7c4528b590fde26f45424edf938e28fc5038ebb2a312d66557822506ca2b3c65b95170b9e1ba43a589c7147e281c4528fef19521fbc663876d0ed6099c27980b121d22d62765c1bd114d3b162d58d8486cb2184568836510c6528a1b2c86306c93afe08a8117064d0d964308ad11d7e0dec1b24ebf8cd22b1c0058ad31536271c51f8a07155e272c85d4eb39d761a9481d8ca311fd3abe468887a835f06bc568420b8446082c84e4e938f3e3672746d1a314d92d766f888070fbe2d749ce879508f93a0e74d8eb69ceb2b0c82f8a6c9cc709841cf42d98d521a7416c8ad29cc3167c18988fe9cbf0ac4600825d1ed906be4e385d10cbe17ac442818f0bd222042b88a3f05e2331c48e8643016a057c0d786f497a31744321864117a2057c043854882532b1c33483b50b9e271c51f8a071a3e18046d78d190d5a127428a888105e215c4663812911ed391e5688acf14da0ed42f99401147e281c68f86b90d6e391c593846b246a2572723ca6d138e28fc7234e5d88b6418a723c5cf1b5e545c86f4daf8cfa3192092cdaf15962abc1b28acf06d62b4c6f685f3044a1ba44e38a3f140e04941ad886515a24e2430e8ebb196e328c2138acd100a27a45428b5910b6443c32e86690cf62b1c663951928ee23fc453830b0d3234cc9344b598f0e328c65b8ebb0c3a4754a8d8cc7168e23dca8c896111fe249c4528313063a3d7c24b8283043a07ac0228905024e00148384427996e046c663951922ea2292092cdaf15962abc1b28acf06d62b4c6f685f3044a2a6c092826113d21e4c63b89bd0ee22b3488092690fde134c3918d0f084e4e24433901123aa1a643578361158e17b4452868316b24da4317442795a62b343918acf2022487c43386990d5e2b0c56385cb20a1049654d85f3138e28fc5038a851fc61e1c72394a1084a109c9c48d01213a049486b915b0bd1391e3c3836f214e43f43a2857101ba179c64c81249b5f2abc1b28acf06d62b4c6f68e471b5e1e04390936b1946396e3c0826f1536271c51f8a071fc61c84123889b0e8a2c9c2b886bf1a0212fc06e92829c9b4df45a4482d831a20b26d7c365159e0dac5698e471536173c3908779176a1c84651909d10be0d348ab89c7147e36bc691893d04a2395a723cad3138e28fc5038dbd90ca36f45684ded95a6271c51f8a0707420eec1e28a9b150a21945688d39159636f67d08ebb196e328c5a44d39a5c209849774b49a2de47b45a44ca388be36f21b5c225155e264c36888b9116a11ec409926886cb0d94557886115a219a456380ab0d22197411288d10f1e0dac1ea862710f50dae3c788d107d6013c7238c5d0c46172c63384f70e2a209c0e5926886cb21845688c9907d50896112836b159e0d941f546e387aa0bf4310810f1df202ac3088f030b5e075c3714c738d32182c65145058dae49a225dc6ab23821bd21b5c22515922abc2828c73078e08945648aaf0a0a31cc69c8673159622043ed87790e42546c4e38a3f06d617ac2f480d9098a12ea6adc87d10cd34e663986731ab62a6c06d85eb294230d2639c673138e28fc5038c9b159a22043ec87db13d234d45658ac700162b4c7a791ed2a3255144534505950a0f145428ac9044a19cc5578365153631cc4408a6d159219cc4e38a3f140e34d42828ac69a6b2f6c15145058fb21f34564867310fa432464d8acd10d2271c51f8a070016475c56988d31e9e235ca8c8ac5114a229c1588967021e34e43f78699065e4b8c30a861f0a0a1d9c5c54c73844a2b243398787138e28fc1b585eb1d7217a406c84c511021f6c25dcb4712ea047c564867310fa37b40f4911486d7047c43e8ac90ce6271c51f8a0710b217441d9951b158e1f6c0058ad31e9e37b40f495192a8a312c4524365936a2b22112cac9155e2b444308865159e2a6c1b28a851fc61e1c1df820b1d724d4c092c3bf0f0e34044e38a3f140e3424262812501b608943a1872718e6429a112c4bf098a340410589c7147e281c112909d21ad089617882eb06ce12ec1124125877e04941b5836f21ae216c17890fc9a130efc3c38ed10e8a4d6c78582f1210d0d965688ac910ca2a6c1b28ad300162b1c2e8865f0bd6036c5368d71158634243cf804d08ce2b121b2cad110c22b3c4328a9b07762b444308ac904de219454d89c7147e281c1b28d35158a3dec1e88a6d20c238a269acac9113e219454d8d09098a17a485b865d0cbe29b456383d1021e4a1c1cd8c7b29dd34261378ac9138e28fc5038ac31c5229b42fdc3d10b73187c2fd4365959e2a6c42c885d27123cf41b2820b243e35043bc8ac314da311c5654365a712175442e826f1536271c51f8a070456088c4e68f831e36252466386710be20d949cf85b9250e113487884909a03) (q (ReplayFast.packedGroup 6 0x111c25a8d1923f21974a4089349afb21f449c8c0f1145356e2548e7c992b1e4427c8d0b1ab6045c64a4d5b89f23ddc45d86150c221a6430b8bfb0ce63492291c52326262cba291c9bd101a21f449c87ef0f9a356c0d685230796392c1e888bb193215cc45288a3089a117435b8e63184203b406b4d5b8a460f4c13092910f220044254834110a2213c96585cb11a61484964452384c24a443c88dc717be074c00884a9064a3e3c3b0852310a134fe0bb90b127ce195a669c6d70da60042662c7cf1611326e9ef93a5118e1b8a64ac4a91ca60452643c4ff0a023afa398c3510e6130d61e88c348e231844306810d0e2130e627f8501190d30d60878bde9863303c5fd8d371df630d47a78c30986b21f49f74c31863e328c610c7cf0fb614a2607c6a517f71f3c5804b598f9e1f6c52b8b4916110e5635c8394965f1f3c57549dd8f9e2b724d6c9dd135a2a524eecd97135b0f141db88df87d6449a45dc7cf14f114be36888ba8a0b0d3c8a444bd8f22121e2e1884c803300640e680168033522c0e6801886d70d0c8a543678de61bd42b688de844b30e43fd91b6825747b472641259b120e5a089c365159e271c51f8a0702262b0c112812b10ca2a6c3c284c5045e17a485b85ed01aa09fc1b38a07147e271c0898ac306ca2b3c112812b10ca2a6c3c284c5045e17a485b85ed01aa09fc43e822b0d26487c3a48acd0e420bc45658d0913ba04921b3ccc721d21d14152c36110bd09fe03085730ad612f4768852e845f13143c288590e8a32c4114822b04463c6c4748cc70ae615b42f8851b01b6011a095c12b06ca219a095cad1044a0d9456781131586271c51f8a0706b61e14262899104fe1974a4486730cd22b1c0058ad3025617b487188590ba64e242ea87db0f9e1d14a4e86c100de018c56692e70aba195c4bb81fd291647dc30a84d3235504ae568827f0cd22b1c0058ad30ce60d94567811315861e144c884c5044a271c51f8a07054a220c3ed88f700c62d1c476897723ee464c8d5822f078a04ac023422f845e546422e8c6917f50a960668669158e002c5698113158613141b28acf0f0a08944e38a3f140e104443f8f4b0e820864176820510b61c941bc88f70742237405980d1287229b41e68aae84ff0d94567811315861e145688991098a08944e38a3f140e17a464a85f1110a21742e885d30baa1f6c06685e508222b1c47b821900de002c46e8379150a2b4c0ff83a10796444c557422582262b0c1128a9b10ca2b44262867d26f108961b28acf02262b0c26282a504fe0892152c0dd07520d1c90b85f084ff0d940898ac3098a03745678aaf0bda17c42e8938903262b1c61a8e8c84c70ea41a3846c835f1fec5e04129900a420c09e8c1a824b2a144f48aae8227049408987911595044e1b281250e9600745638777159e271c51f8a0702522a6c4328ad10e4219a428a951b11020bc40d78113054a2b4c8429519196e229c35a8b4882270d94092874b003a2b1c0948a9b10ca2b443348881035e1e7c5428c9b159a1f343bb87210ba22b3c1248d3f1cae1fbc26987c30a7a190434c8461022506be33489c7147e281c5648225165e34d2094c12502521e7c542412986b60d94092874b003a2b1c56783bf02520dec11282a515a6421472d81878d6a35f2094c12506ca2b3c1df8777155e0d6c2658b63049209bc7f18367090e09fa092c263158a061c5658365159e271c51f8a0702522b4c0928dbd153504960d78ad104c62b140c38acb0e424e2469e8124835f0d941ad8d5a8253098c562800b158e175c0d7818715961c840948a9b1a7a0a96465836a8253002c5638ac506ca2b3c4e38a3f140e219456886691a6a232c08f836b280204a20d7c263158a061c5658ac9054a2b4c0058ac70d36303c0d742a59592310c1124263830e2b2c5ac8263044a0dec4e58c2115a62b2428682a50c3e29b42828865180a30c2282c365159e0dec4e38a3f140e2a6c265940f1c510a961b28acf030e2b2c5ac8ad304c608945648ccb159a48e4563837b1396308462487ef0ff630c443287df1536132c3e291d71fe23314a0789ad047e03b454282a50c1e0c842824c3186ca2b3c4e38a3f140e2b4475d90691c222d22131c18715962d645698365159e271c51f8a070c2e098c1bd8c2113961c843bc8e6b0d32183430784d301da395ca1c8cc504920934265835310ca2b4475d906922de435c973874484c72abc2e5818715962d6456982630d321b346f183751872229c451831f1012117c1b28acf138e28fc5038bdb10ca2b4465b8ebb05c92f6e4338dd124c1098e30b818715962d645698365159e39fc306860f09a613c408b811524d2098c3bc8cb3159a51fc404821919a6403a5accb5917b61b2c306860f11963c8a5edc00b158e303c5ed4c2186ca0ebc5674bdb9592089459785d115a2198c4e38a3f140e2f6c2f54c0f844a0dec5648365159e271c51f8a0710fa219454d84cb07521de42e8865f0bd217ac7a98bad098e03749224b5980162b1c30b861f159208945368b2f8cbe17444e38a3f140e17ac06d80d9153621942f48ad11d7212fc4408c311a521f6c47b42d9984213e46dc8b2e830f061c5ac8225159213e43b8823f18421fbc1b28acf138e28fc5039105188e257c62b84a914da2b4c0d683b5114a228c235869905b21a7c4818095158e) (ReplayFast.packedGroup 6 0x140445f844d1fca1dac3c98d97048a35cc02d8d348497102c43e800b126a198c0588995110a10b4208851d09520ebc3ec86f30dea16dc0f184890a620044382858b0a0216d4610876b0a7a1e4c3208d9710ba092a298c7d906163a7c61081550b1a1912205c87d0162265437483af169a102c3318b888a3b21f405889950c9a2cbc29888bb021a026432a89390aae30fc49a869917ae13fc28e453190fa02c44ca864d165e06b41d787d91e1a07a4298865512724d3c60b9069092e22941898c208cab20345b9464d90fa310c49c800b126a198c34d85d7169a221432184770822457a2abc69f0cc634dc7a78556881721f405889950a620d3c2328bfb0e96446420545578fb2384432a440b980a229c3ec86ab184201543e7840a8a631f3c566440b943e323210fc431184102c60588b2f10fa155c49c840b0fb219346cb89ad043e449c3c58c310dd2328c298807b0672117424b9069114a32a418e87f90506277c0228b4a8a63187465187d90a6254ec6104531994615cc30e8503996e308227ec5af0b52194a10fc87d0c9a26b42ab89390a621f34431878f1c9613f41b2845506c623444278337043d13f627e878f0a62102c28680b10c9a140c919801100361f34238878f2466434c5e7884f039a30ea281c78f0a061daa27ec78f0a621dac431878f0c9a02c4597887d0aae24e4205850d09a613f441988d1181e0d8c70583651b6a24d2326c5311379155e0588b2f0a6221f400589350aae113423d847908e600442c5864d0ede134c2d788b5119627245fd464d8bae21f46cb89ad117a1ac42ff8b4d036221fc24945578aae1a6443e800b126a02c45978be311962fec3318d25193222ec72583cd1b360e622abc531117d02c6298887d18b202c449c88bf06f64c146a440b18aae13fc62c8b8b022e0e7c1308d970ece12041cc8097016214042698531081614344378117073e08fc1cc83a10f9a21f48938c871176259c725842908aa19344d44c878f16011414191250a312e2e0588c590aae1404269840b10fa3b74008839f072e0c2c0768c87021e0e843bb878f0f2622ec8938d97008a4b4428c81311f9215b460a8b8a816331642ab850109a6102c43e80b11dba00441cf8397061603b4643810f07421ddc3c787931176449c6cb804525a2146460288a7026215b4a708b8b83123082437c82310de2e2a058c55709fe316408b839f04c2365c24080b10a02102c43e88a70d32325428e8173126a032c34f80cd1a1a2fea64acc59022e0e7c1308d9707320e8460281ad117b2d34834887f0ae622f262cc5570a0221f42268c95002211ec23889391a061e4c6cb89ad18b20ce45a6887f0921340e2ab887d0a023254008847b1272073c23881d7022e113427f853108161434681826104ce365c05880cb019a34345fd8b8b0ed2234a686c117035a17cc1bd887d0dd2300441188bb224e4b4408189170546301445389830d75340e298876c992b1134298887d061609a423c846f12721db462cc79310fa26b48348b4d180a21fc2b9915118411da643183651f1a392a382c69910fa004436e88a71271155e3e685310aae4cb43828bfb0c2a024c226887d0eea3fec7459331126a2f6449c47058126185430886c90e0a0c9400845578a621da45fd85570c2a3fec424c6c90d9a00422abc5310ede365c205887d0ed22fec4d68ed7224e343488888bb0f1601140768117022a04c43ba8ffb047e00441418f8b091e155c28a89348ed321f4298876f135a365c205837b109224e43b486151ff635223b7c79304c21dba424c40b0a6221f46cb89ad0ed218547fd869919a634dc18f8efb114e24d422f86631e9e30823b4c0ed021e3c1445d4655863e3082298c4a90a622cbc08b876917f61b3430a887d101a24e42548531165e045c3f786548ed321f44068939095214c459781170fde377c49a8bd70cab1da46ac453190fa203449c84a90fde1f3c68188a5168a228c5fd844d126a1a6469f942c881727742058523901e2972205c9dd081621f427987910ed6203449c87ef0612325459785231176340c5fd85cb0c4a212429884b51a96346432e86690caa24d2424c4f31ab5148e43e84f30f221dac4068939192a2cbc40887ef0612148c08f8b45009e24d468188a317f61a6441b8d4b1092356a205c9dd0f22102c6be84a918b200426becd5b0f22342c238864c9ab706b464a8b2f10fa148c4d68d971ab624e44068e7c9ab72d342b9887f10fa26a473b84550d6e41a445ec49106723082205c9dd117a21f42918d970f221f342698d5b1afa172c6dc91271b7a0f347258dd109020e7c1348769002221441a282f505fe391c0b9840a9c8f10a43e78ded9e5e2b326e8c6250b961e443e68ded08e237426f6c4a924b200426e8c1f103ae55bc38b4dbd89a635f431285cb117a1e441cc839b04ce290416d81f108e21c5c0a6865d01c6528a6dcc8d107aa3e926becc95165e2fec43e8d7c9ab7134c4ee8c95165e21f46ad8bfb1afb272449a800b1272303c8084d5b8b96148c45d84d3192a2cbc43e89ad0f221f346ad884d10a2232c19b89390b9e18048088daf01ea1adca8b8c2108ba125c24881212a71356e45e887d0fde20343b489391ab335641cf48bd992a2cbc6ad84d31179356e64a85230f22356c085804f0ed61fbc406887d127203b45978d7d106e))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc5a6412b90fa017449c800b126a0c1c5fd86631932392c25c88bb07ae155c09589dd009a2d3c3cf805b1b1a31343ec8def08ea062c0088b2f0b8613d429c45db90fa017449c800b126a0c1c5fd8663110a2d3420884090b1b055483b4557860e2fec25c8557117512e643e805d1272002c49a86631a4a1a8425c455790fa017449c800b126a0c1c5fd8663025627743cf804d0c3e119c59744b990fa017449c800b126a198c65b812b189a1f641e381e91a4a1a74610807b0df60df48234307825627743cf887d00ba24e400589350f9a172c4658d9d109a1b4440980110cd24f545a6405d90d2092c02d8d8d10fa01743bb801d044a24d40c392110aad017609589dd09722fec2e5824b00b636343e6887d00ba26b494c8cb7044a155c22f91c1114a125c3f78f9e80bb12e45fd805d078e0c1c45d44b98496455c3ec808d1b2219e4610405d84961de4137824b22ae016c6c687d91c0e08942c6845f0972308445d805d00aa10b40f2882e8b1b092c8ab8c4d0fb20e0c8349219168e30844a4840ba382102a25cc4b904de1634725805b1b1a092c1129157025627743ec934f08be087c610867917f5163602d8d8d049608947039157189a1f642148c9924fe2efc22f8c2111fe017441644b9849621f41e883d7132a4d3c7258ccb20190c1e09589dd10fa0e841d783bb132a392c10fc04d09a2172c3128e390a7612b40718107029d07163668d4e82570c1c10f887d127204ac0589127049612e422f91c123be229c35a86ab126a2fec0e288bb23463d1424984c50a0721fc2f441c5843e21f449c80b1224e12e422f87db0496477c1e39069038912e6125887d0162449c10f893922ae016c3c28d8d035e1f642814307843e21f449c812b00b602c489387850496363462687d9165e1374826885f1f42268c39684891966328c4808e0d164e02ec4a98b5b0a9612e4255421f8a1a087a095c87d02560c1a244c75d063a1d62095c05b1b1a092c43e80b1224e1e140958e07189a1f640d7865522ae122444282f1085a308403c845f0b1a229c0e286992a8a22ec6008bfa891321f443f84890dd25232244c87d0162449c125805b0f0a363409581af0c6e24d443f91570caa381c2f98bfb234622ec1e3848924fe24242ecc45f22a104ae02d887d0162449c3c2824b1b1a313459784dd0bae17642ed89350016268c7038ba10eba24e418e81af19461f6c7598d151692240c2df842d11da221402383c702550c1e49c800b060d195643e80b1224e016c3c28995075e21741258d8d0fb24d3c0d78ccb08da446483492190a5118de3ec866f0c6e0c7c453845f1841122643e80b1224e21fc02d878524fe36341258e07189a06bc45187f1114e1f6c22f81c5025607940c88c74860f174449a41c58496016c43e80b1224e1e146c683c7035e381c62687d914ae2d1c5a491ed1292117c0ef88a7038a125a058c489060e218c43e89951c9610a40584307860e1314125805b0ef61954597862110fa12244ca86df126a36343a282291b2e4f7c9d28bfb118e48e449c44898e0a12223b4c0730b92160c85247058dbe195459786191c920faa244c655165e14342448c9b1e060f540878b2300a605442d781cb1c4912264318e4b10fa1b7c24489348dbf016c0554297899a1b4414b46558be6016c43e80ab0a3e2d9433489348c9b32e41b243ef831e3d1a10fc00b043d062e34d8663110a0bc40c541b18dba1b7a0c5c5d70bfe062c37a8fe510be190c0d880bb198e0fbc993458d8fae378c8ef909b1965155e02d8d8d0496381c6268b588a63172c8a5424b80b6331210fc9dd10fa339c49a40b1a30a22ea02dc21f10fa02c44ca824b101a24e43f7805b224e2ccc6da8364843f21f405889950496203449c84a9035a1fbc02d91270fb224d44318e4b11462294359846b043d12268d488ba849721f402d912710c6392c0588995049624e43c7934f0eda08fc7f8430790c6392a125c87d00b6449c3c787cd118e21341258bfb0ed2231c0ba85a519f5092e43e805b224e1e3c3e688c7109e0c1c244405b80b621f41258939101a2fec43e800b126a146c28ec6691699146e46584df9b3e122636888b4849721f40588995075e4d3c834824a88170cf424b424b81624d3c3ec8c05049601e403d8c20849702c49a7887d132a0ebc90c87d900b631345a3897523ee249c663897f123a21f40588995187e1a649a78c05114a2fec1d7824b010a020488c831d062621741a7835306a235cc24884971686057c076887f03d6049c07b8b2f0d76137c32389dd093e094e3c2851a849721f40588995187e1a649a78c0500b62fec1d7874b189a1f646108ca3238206fc2368b2f092e35cc1a983510496410c4ee424b806e331c5a38937168625d412991f70f1609d428c849d0a35091691686ba80b721f40588995075e1f64205851d00b624e49a78c431c2230fc83488a5180a2cbc34c8c2106160c740088d730a02363a02dc40b07d221f43ec800b126a198c4428fe505e210b41228b2f0d36175c8f086f50c86016c5b5424590fa002c0588995126a198c442842d0816147425483af0fb21f3412586990d3a1a8445f8c21089a09140f484970df60cdc19c85b710a21e4c6cb42458fb221f4005893504961a8405889950cc62214216869d18420204205851d0952104434c926f14aa) (ReplayFast.packedGroup 6 0x1b40608b1906b651ec2174161a5122c3a060c431223e0db41a4873710be115420f888506da539461b82010c7a0db488f82ef083e22142b988df004a23ec4a288e512460d2467994710182058404281b911b110be1a4836d083e221488f8737270e217a0a4c149029a1894029436d8692107c1b688850bc610ba382c8090f8910be1a4911f01021e9420f836d083e22140c8911f0ae6008c46f8349085e427447288fb12462514a3886690862107c442911f0692178c06a885f02c206e4a728c370e0a1eba46cd07329c922ee20f8885001601b44d288d9083e2214005806d069226941dd93868c53288c4f18b2889fb1a6432443ad8db62212036c3ad00da107c27e851515f90e3e3ce838f10f513f61d6887d00261b6c65c43ad80da107c005823d01561e5c1d6800b047a031c16587971176301c4028c79158213f48c292f314fe400469986290aba48da16dcc6d05b51c16042816080db2cc422a87cd29ca0abc040841f06923e34833851500da1c14055406d883e21f40368af327be271249cca470d4a1be246fccb90ce619a45278a4b11be296c49c80db145e4f7c7528a32927302ac051841f06920db41148a330d2224ec51d49378d2228ea46fc669149619cc527841f069234bc51788d90b9e178c523836923460ea451d48d9a23e0d2442f8737197d23263c58516894312847ae48bd85623a4477c4237846e0de245dc65d10c6002c5568861163636d4326487987a22962078c2ed25ce331c037896101e24d5c30048758d4221d22cac4e70b2a166c320486f8e4e45023b4c8e511ee248c46e849f22d9176e087839f04d2176c0084763a956527c1cc45db8c3607122e0c45b17f1161e68c84b50de621e4808455f9f36303211ec863155a08f4210c86123cd0f6e2ed87c4853f07a41e18130847b2a5c468823d07b60fac114878f10f604ec431886116360a7c1ea89b115810f6e4318aad161e04ec54b8c930ec508f609d862710c60a7a0d4c7c50f9216b42af4145880e27545b6832f0ed90506203847108de004209dc79b11a2172c0a0813b00ea16145fb413b82821da4311879b11a221ec09d8c67028a468462e413b8282188c3cd88d110f61da41ea83db0b9621840098c7d164212b40558c5d035204ec0a286110e3a21bc04d842125d105063b486230f36234443d85cb10c2423c85e81450e3e1c742d785870282209c9748011100a1b1c34a807121862fda0a0c79b11a2172c311887b0ed242f40a2871f0b0e423c38e85af027605041ea83db10c2004c055926303521a54038819d17ee08f4861886f09e21b34065801124124e042e0947e90df1a6437380971c464ba46ff87ef10dd161e03a858717ed21be4e588aa9067026c04b86e68ed3172c468879b0c46013c62e853b095a1da426740f581ea03c4594482f8136025c2908d56905b1c3497043bd81c6032a0a9c8b7246222d2074c6191de2218c31080e91b6a0d943398a75151a243455183bd083e34ea074cef101d219740a947198f2e0b2c4028c5719a634cc00841538f2e31dc62b815319a600444028d328e0b20143e246df81ca032a36ac8691d0e1de401f8b0e8d7b061c47f917520f119e635686b11205176e8bf924710a1155e34d8ee523c1137e45a88b708ea06c2266c69916e112e63318d2482eb23140ba42978da2086a045cc5b1cbd004e431808b101a022c1068c8b119222e40458333002623244098c1d002202040e484770e3252846af420d902a1b42058c3332829022e43188c909be0d94005889f052e02c443083eb1b82322c45b88b513da107c226869901161c8450d89db14a62bd49a3820c8117227c04540b19192137c26580b1213e0d921d3c8b5131e1b4214bc297119242d445a4297919222da125c47908f635d2058c8c9052d004e431824b01622324009847908f61b4461180108027133405886230c3221841f585db0972004c1d385568973186425c8aee8bb7227c4f6800b10d22ac455a8b9f1491004e44f861913da188c313800b14e6004c2f4866910c229f22abc4cb089a2d9a125c6190496189c53884cd06ca218c54f89572745092e058824b08f211ec00886d111922dea125c619099a0d9444f89ed0c46002c43085db0e4219542ab8ab504962afa2abc6190c4e188c2668365113e27b41a78557245119566718ab08bb7218444f89ed00162b6c9a38b648aaf307434c86d4899b02c4464847508ee368a058c4cd0d7a188c430855701622c4c5848add010236a2058c5570162189c00585db15ea0fac4308b0d036629da31bc0db14e5176e3948365113e18644f6910681631af430c862315aa155c57480b10bb5133646484cd1911176e30c8ebc8aaf232429cd2a7191112e630c800b15ca188c56a824b8cd2131499d40b1816236a20bac1751ace1b4210dce511171062e3cd85cb0c46215c43d8e3f1805020643e805d224e016c05589350cd2326443e88df00bb092c02d8d8d189a1f6443e805d1272002c49a8cb70102365c4d692991c0e062c33485d10a2a2fb42f485eb10be0bc4663891d11b245b424f8405040640bc3e7821b0b322002183c6691a69062e3ec807900f601f4610412b866e214a040c87d00ba24e40058935060e2fec3318cb7189a1f6425c812b0bb61a8434e8c2100f6020469a412b90fa017449c800b126a0c1c5fd86630256)) (q (ReplayFast.packedGroup 6 0xb44164817302d2154c03b407b812e02640a08b6c80f3159c57740578f2e31e443080570d22218c1f5823d0f2e01e403d9083047e01f46da938f00d22acc53581b3156901f61b289cb00da4f7455f407b80f213fc28082cb00221a4443080570f2e2014841825b1f36208c03d8db50dae1c64a29847f167e31fc34b407b90c23e6c4118805042e218c1f586db163a01ec307886d00fa059c7408e2124a501f606580eb00e6173486a884c80f7218c1f588612462074406587e70c9901e6269805705961e5c1ee88050eda096c9ef80791ca64b7c3108295021a183c0e881cb01960544070828f1d021bbc931407990c208f403c83eb00da32641b28db51de101e6a03864e80af1e5c40b805680b32bbc41a901080af231c0a9405583624cd2025c67b1d6d008600680212052012a006c0a114b608b400680ab149500361c18a5f001a291c05180a700aa293c145825280ab01e403d805700fa015402c822d1a0a003452380a114b6004c53186af0746188c6988a4287470e8c0508a5b085e1e7451943a38142296c2178a33074628ec1e98eae8747003452380a114b6004c2e08a62801b028452d89b1085e28cc0508a5b001a0f6451b83a111bd00360508a5b045a02ac525800d149e21841f58c4114bd003600680a111a2296a006c0a114b608b42178a331bca290c0558a4b1e2e293c30c800c845b028452d822d10c628da116c42f1466028452d8937045a0e0c52f80a308b60e8c9804383814225f2116ca630142296c2178a330f2e231c4d240a583e21c7a050c38301422f9c53185b9014a028c24b844d149e519c524869916fe297a050c0a1045a28ea1c1c0a114760e0c531822d88b608b21c1c38314be16e44ee8b6e852f232c28d8d9f10260a5a1c1c0a1147616e405280a3092e3a5c226845b147e298c4658d9f1911094e33186f6845b16e41c14091812201da050c5b9014a028c24b844d045a10bc51980a101460e5c1cf83d113a908b603c807b00ae01f402a8059085e28cc1308d05047e08b451b85b911be297c1298869119e37c4531877908c633f43f78a57132a1bae3cf85cb17b50a1e1cb8879073d094e527822d146e16e42178a33014a02840518ed90516291c24b844d250e268a116c42f14660f2c11689c5149e16e405280a3014e1be424b844d12ce291c7f58286845b26542868253149e28bc2dc842f1466028403e807b00f20164051805500ae04cc09880d101da4b646828779045a291c76c828b8d360a1e3528be6845b01e403d805700fa015402c842f146603b496c8d0506b60dec4f789af0be6040c5e58915123208fc4988f8712b230b42738007093a08b43a242538516094c5218617050e045c50f85278d9239fa129c0a1014e1314129428b8dd628bc2dc80a1014653e4143ca2f085e28cc1e585b9014201f403d807900b2028c02a805725b234143bc8133019a28b41bc8219179608fc143828b0b96149a516c5b9082249fa375ca2f0b7210bc51980a101461baca7c92d88dd7290c03e807b00f2016402a80571a0a1dfc3754a1f8b7210bc519801125aa277622683829273098462a45b9875e28ec2dc8a6300160eec51b83c7145e277449c8a4712ce0ac423c8a2d26622df436d8a1e927316e45f389dd149e028c053869b0df116e64ee8a4f0146029c49c83bb146e0ebc51d83c7145e27741d0842f146601f403d807900b2015402b82b104c23414529877f0b72290a529c07900f6015c03e805500b210bc51983af14760f1c51783bb146e0ac41308d050742316c12e823f12ce113444f89dd149e028c0538cfd14ae2f6437c8fe514961a6432e8a65166e195a524c6631fc9287e4ee8fe5149d27764ee83af147527764ee83c7145d27761d089c5077628da4e2c995085e28cc3cf842f043e28ca4caca430f0a40d246cc4d3239d10be03c807b00ae01f402a8059085e34144e28a5b0f0209bc1e2905311b2271452d83c5132a28dc03c807b00ae01f402a8059085e34144e28a5b0f02029405080a3050608fc1248a3b092e11341cb839f079a275607693ec91bf10a493f442f938a296c3c3952f11b2015c02c807900f601f402a89c514b61e1c46f8219085e483c29449c590c20fac4ca8a5e9353197444e48df91be28dc4d48a5b077e08a43c38f68935326a44d8c86114bd26a646f8995146d269640681529347461c517499588520edc93f497d90c2296a46fc8df00ae016403c807b00fa01543c3842f10ca297c040897d019a21a429480a501420a8c92190e31496293c52193b5132a1db411f83c5050526563f784a90d8e489a4bec8d9132a28bc1e4805700fa016403d805500f210bc29480a1014604cc04087af0f0e1c8c4be4995885e23641e2927f070610441bc83cd0f5e28ec334845b17cd23664328a5e8f5f0204440442f814a236452d83c501421e1c21787ae91b3218c46c48df90c6296a46cca3711b208fc11480a501420edc13e48d9885e420a3d7c283086308fc8414321900a1f7c09ec7c5109e04f41908344885f1e443bb90351485108658d93cb2731090e8178243185a1674273441fa22a1bd21c7c38f0cde19b447d438f910a220421687d911f508f61c7841f0c4608f21c7c41f08422bc430c823d883e08f4468838e8843324c20f823d27be218c53f8bef1559107e21083ea86db253c19e40c19176) (ReplayFast.packedGroup 6 0x22dc76287c2968f21a47904b438136025c2904b3f87ba2ef41284b3783e204140a54b2f93fe0b8a594c7e9113904ce0f483c3053e4b5c0994a5b94b61522593c09b102635ea590c3d91d81298e2398fb31851297e28082aa94b7254c217436d81120db21c8c391019505ee23c817a94af315c2549233002129568cb8aac949329240084a5393d6276c3f889de949f16944284a4ba2c63a7a524c471179d291e801839a94871f5c3ea82e2947f2c0c57694830d36002c57c4a3b9d3a221251bcbc70c1d28ce0f381e323de0b8a517cebb196e0b8a516c8730c0128ae25983dc944f2bd46508ad69447159c4914a1f83c603fa50dca9f0bae2a8250bc72115d1284e24582e2941f13145cc874105de27521c7c3d905c500ce0198d28801b00341c74629801a18a2078c033001a03c23b4c033001a1da2117c033001a08ba33cc033001a19e213fc033001a09fa183c033001a0c1a07ac033001a03d2505c033001a46721b3c033001a0d9a35ec033001a1af2503c00d006630aa501c00d1a1127fe00680331cc127ee006803316910f3e019800d079d0eae00680330755065e019800d032d27de019800d1a69109e019800d084d0dde006837693df00cc00693728d4f003401986a68d7f00cc00686be89b700cc00684da93bb00340198d1285cb00cc00682e4880b00cc00684048bbb003401985dc8aff00cc006857e93b300cc00690d685f700cc00682fa86e700340198372851300cc006828893ab003497349cd806639ea069c033001a034a221c00d0066110a08cc033001a04624e2c00d26810c160068304936b00cc67b49b1801a3c2a4d7c00d006646c221cc0330871269e00680331f8120ae006882a934700340198fd8932b00cc0068e2892fb00cc0068caa92bf00cc8774909801a00cc484495980660034a8c4937801a00ccaa245bf801a00cc2df4931801a00cc89d4903801a00cc64648ff8066003477048fb801a00cc7f748f9806643a247bc033001a45d2473c00d252d2396019800d22b9027e006809e91c700340198c7091c300cc0068eb091bf00cc0068ecc91bb00cc7194603801a00cc30148c9806643c2037c033001a01ba43cc033001a27322a0c00d00661502436c03313b120f60068c689047003469147b3801a426a3d0c0331f051e5e0198f1a8e9b0034795471980663e1a388c00d00662ee2383c00d00663c3a37bc033001a3d5234bc00d00663d5a327c033001a3482326c00d00663b9a2dcc033001a3b0a2cfc00d00663fca2cbc03311c5002601980088acf00cc470451b80662d6a259c03311b9122e0198b42885f00cc0068b2687bb00cc006890287b3003401988fe878300cc00688e6877f00cc00688f8811300cc0068088874700344724383801a23ea031c00d00c50cd600688f685cf00345a342e3801a331a165c0331a550aa60068d14850700345ba4245a7be04ea10bc00d00663e843578b451bc60c7c0c388e712e2404439086af0cd21d34271951b0a9219020d9cba91101061601991e882d3483c0b3405b80b622020b3d28111121d120a9c85325ea0d12097c83d066903aea308ace81c3038c5e3814c80ff0034019834f166639942328eed223211b42cf8ec3011202f405c894510be37141fe82e30f65015630f860c80733444577403787ea0ff40c28fca806b01746e7403382a6288c0758a1b00fe27ec07089f7078e12cc0b489ff006a280c13092d9022e00cc50584a9259500d60a98a2300aa28ac01b80350071038603f89fb00aa28ac0a98a2301d6286c01b8035096630d4501803988b635ca019c153144600cc01c821680ff054c511878700fd020e25492cc80ff12cc0a98a23078a01fc82b89fe80ff0154515807f140e00cc0758a1b02a6288c01c8455114a1fbc7cb80e1141501fe0068167140600cc01b828105060b9c2f980551456020c03f8035134e06cc4b389f7025e04c406c8865144e0a7c245848f114e220c44285150ae609120d9c0eb14361134237847100221404254932d186618520b3c03700aa28ac01a845b0715038626288c880ab002c50985d100aa27fc0b382a901c2283c075895f1435015602a89fb01c2283c0a98a2301d6286c1df88ad0b2d015602a8a170016284c32f815314460b2c4ff80e1141e17440758a1b193e27dc61a8a030752165a02ac0eb14361e4c0708a0f059627fc0758a1b02a6288c02a81b313ed015630d911700a90b663cc84f90c3e1c42165c0e1141e03ac50d895f02ce002c50985d105532d9450541678016284c3348166842f1e147cc41538966218c0a989fb01d6286c6378a0b0f12085a0a9c15313ee03ac50d8033006a218c34889ff055241ba0a9c0eb1436054c01b803505fa18844318a0313fe0d1c14a89fb074a0e2214ac797212d054e430886d144e03ac50d886313fe054c509829513f6031c3838718852b03ac50d878f052a1e2416c8a0a852b218c10bc9ff006e00cc9a2415391a2310450b40eb82a603ac0708a0f042e1dec3be8a0b13f650d43d08de507b20fac1548596851722dc45a939d0361096e36d8bec84a71b24600422d87a2316a10bc037007230b20d9c3c102d300cc01a906e82cf219451340eb81d6054e51180370072395a075c3eb10c2234451389b5142d038601a8039239d029e3c88826814731ec24183331c3902866c58aa280fb))) (q (q (ReplayFast.packedGroup 6 0x454308478f875e116c87a8c3e8dc7084c5324691878e328c30e8d1907b2256443f831f114a27fc24846678a7e199c32046279b1a32c2310c5cb0c41188e3bc9219238a2e5a310c8cf0c4a1c7c0ed81f31672214c44e83371edd18660f386f48b77177c14143eb85c6048e0c3908507b101ae091806a87ab02cc1c343d380ea21c21d8c7c5248e214a0a8c1f10216054217ec4c50f12399a036c06d1b6a004c49483ea852b037c2b38910848b245434e86a1085e03fc846421b9b3e38ec0d8821a83f74c140d8408f811e00420cfc0b50306057a09dc6f503d20c1a036c36500da0faa074c19f03f502ae5338a8680af231c02b80ab10c603a4122813b18de1a449c740e9918e02ac58d829505fa03a434891ca85fb02ac02b88c70d32402c9b242958156015c637940681d3015c14a88c7163602ac4318aab0e960bf45778d1b15a236d41d880e885fb0a5453e88c7163602ac17e91ca876314345a2831f072a30fc47a857e852b231c582886315562d2c07486db1e3902ae14a805711a20fac311879b10f6231c05580e90ba22c34390813b07a634f455f429598d60a5457780ab118e2c145c186db01d2174458d8e37187e2afc51a8c2707aa479214ac0ab118e2c145c186db01d2174458d83eb193e30fc53e86e3157d059e0b9840880f3131c3338d1880b3061c18f842e80af015c0b383d50b76014c02c8621021e3be45918f0307362d3c9174059852a016457088c716362bbc03c8d3120222c3426983b08b77015c3488b0d02ce016402b8ae1118e4f7c5828b831a621b8c57743a584b216ea14ac86315c20a5454a8789162628840b4429580ae1a4402b83d3118e01640748ae116362c349e5877b1c822bbc0b3810f148d059e46388631556016407485d1111242dc53e40c78db635c202cc05700b22a544318db506ca3a945554059815627a4063405790c601646da8365052a2dac3138057118e0d8a02cc29516d6189c463862126ca2bbc5708057152a1e2402c8d3109a62c34431878f144231e40b34057918e015c58e88fb0749015e1d28057052a18644cd88fb15f5266e53e8abf15de03dc46391f916350e9602b8a7d11122dba02bc29515c2231c313862115de4d944cd82950c4e1884444940700ae031c36d85e8852b231c58d8abf16d62dec1d28a95052a015c0638b7501d10e965bd8abf15c21e24635822902ce1e3c841823f074a0d1c463911316352dee5b58b7b152a231c05580e90ba22b845b293df0db52dee444826f10c64d9a5bac8d124722c125b5c88914fa2dac5b7cc6b01b62dba5b5cc6b157e29f45cd8a9511f629f406d88c711122daa5b7c8c701562dae5d280e896b723dc1714b21982a2c825acc0b306092d2e4638b1b1b6a44d41b2450b8652142a4d2c4731d110a7e022829e918f322c463878f13492d1e4a0842e935f066c00c498381aa0374509492d808a114413b813291f7015c06348bba4ba208a434c9d1138913ee45d8aa2889713ec6e642e58f3e171c29d427b8706253a13bc91707b907de27b81f684eb3a642d3852103960542030c061010f2bf40098af9078a021c22f8ca3238209d44538497092621fc0df827b07160e1c13b827110b61d0a13dc01315f20f1457e845f13a6328c04382752382124c24b88a7037e23ec550887f15ca2ad41728a7329c204b413d82790bce1d22172c61b079a17e213ac01315f20f1422f8ca913a632dc57288fb114e06fc8e084930832454c1d1891105c624fc34c8497114a021444082e5156a112c42c885d0f2e300453994e104f209d410787ab057d112e4e983a312220b9c4b183830fde17ac8878ae500262be442d80b711fa037c003820904065384967827b15ae139c3ae8f9715e90b961e28497253e0e2c1c3879704ea0d4c2f5813101bd01860098af9078a32dc3748afd15ca274c03086bb121226244c1833922ae1174496896515ea32a4452849700c61fbc0f5867b1f2e220456b856d0f163c22030c01315f232dc57e89d311460c7c1ec844b00c2046c172444b93a628ba10fc79f043d0fce3c8880d014e4ba21d5c01315f22bec3c38991098a2ad41e289d315fa3aec423929f187e28bc65b8335180a25fc3cb890f0d7617b4891846c802703a400989ae81d30eac11e80e9151621a44e98f2115f637644318aa1076e23ea1d5cb4b15e608f40748b4715f62d644318aa107e60eac4688b310f9a112c238846f101200442e2937f02a5112e5a38afb047a2d640748a8b16962bcc4318aa111a22cc43e683f30756112c5ad8af5027641f456b444b85fe434c2258b678336337a1f9c86315422d1c57d823d07562d2c57988d101d2218c5508b59168e2bec59887cd07e611c4237880900221714446815287e723446ee840708120b2416783f316b609b41cf81cd10122fcc0084b5b8f1e20144274b5987d62d1c57b8afb16962bcc0748a8b2a0203a4545878902762b5a1d5c0e91516274c55a884707552d2e37489af87d621843cecafb03171b6c64c40e990d23c840748af510c62a845ac86db002608f457d869116962ad2074cb590db6004c11e8afb13a61e7446888631542062c57280e910f60f4c4d7418b96b21b6c57d88d110c62a849ef874b0be62d6c56b90d503152d6e5ac86db27be29cc4319061154126be4d78ab496b30fac4308c9915f52d2e4e989ae9693) (ReplayFast.packedGroup 6 0x103a2d3c6cb15fa11d40098afb15422cc43e680fb10921a6445388471bb21b241069321073e0e641f3823f04d20ca430d8af50282184467e88c1144a2bda2c9c0fb10921b2c57e8699114e211c6ec86c90b260e7c1cc832906e205022c9c0fb10921b2c57e86991146229c4238dd9041a182c9d68af70fe23fec57a44758b4e11d455a86cb15fa212407d820d0d3202cc5638dc915ee228c3f88af509b3511c1348c7288eb1b2c192cc6115f903ee459844d00262be448888b108f211d455a8ac7069e03ec56b85cb1d26029c545940f15e903ee0098af9041a22cc48888b10d962b9423a8ac708f22ad41a783af064a0c2c226869913a614343c28da519ba02a481180fb01f213642fe8a8b0f262bd4513909309ba271412689b50b2633922fec01315f20ebc56380a901f203ec66e8da50dd2274c1208ea509162a84492886515f6106483481eb83d6124a26cd023109e21543e685b70ace122c25988e907ba13642fe851910b2011c139874292232d4c57e48b3889a1b446198afc8f9f004c57c87870ef22a2c3b78af4841b3cb4106473d9516004c3c38af88bcb004c57c83e58776169a0d4d53d035108361068afc8507004c57c878513a6197434682dd098a082c675893081df3bb48b380ef050502461a3911880fb1f0c16782c900fa00442a7914f01210eae00985e515f103c64e983ab043a0f94078872516d11a8e3ec82e68bcb0204658448d90ca2bea045c01315f2022c1e38a728117004c57c808b075e2ad2045c11f0d460e4c246826f0dd20e840098af913a6022c572851f043e2b5c26287851a32518c33d8ebb05ce4aca246c013091a2be21c9c01315f20e4c246c3c515150e4e35183a100262be424687770ef22bd42f28ab525c20e4c96c45e580260ebc57c448d95e621f436d86a313a6432444087d9110a0e84208842d091a179403184c512ee107a2f2c5e90be203346a185e48e6f1c8411289fa8d472a8400983bb15f11a464248c008bef2bf4465821a88b31164217456799d20d441c2436d935e101a059c41307d2004c57c83bb01662bf46ec82fb9ad21c4473b40b387d202cc34c82fb15e61b2c1b68ae484e31e0457a40b388260d241f4801315f20eec2b385f7156a113c1b680c9197e0da46d280a9238e124418782710166048434845f78b32030457d456781822bec49d859915690db656380c115f6104c0098af907760d242b386990e5e16646bf85f7156a2bd4579844f019223eca0786a3238e0db4248472f80262be41dd8ac70692104c1b48afd1bb21ae424884931fda062446480b51f8517de56380c115f6233c34c801315f20eec2cc8d7f16ba2ad457a8af701521ca42fb8ece8acf2b1c0608afb00262be41dd834908260da465f89d305f639dc5798afd119e2d742d28af7156a1cbc6d280a9127633740ff80f9031241ec2b3892a85f72b1c39b82fb01822bec73b85a515f91cde2f9801315f22b1c20983bb0692030465f836915f639dc7a18afd0b4a2ad42278da50152471c2488f7504e20c3c059869181fe0cf44a6891885f7004c57c841306b62ad4227834f075e274c5728f41197e0da46d291c7092208647dd823f03fe09c4187833715160cf417d8d07128e1d2c4da8a268b4b2b1c46189930b3206c457285a517c622dc57a880715ee1ca443293bb154116962d285a790ca2a822d2c59902f61694459844d00262be44618df115e6264c0d88ae5158e274c1a483bb08264c2c65f91c709220cdc52188550f9a1f7c3bb8af7139a399c9a582e28b332dfc5be817a8a9711cc4098d650b4e0744510450380262be43c38779151627a457a44e193a60bbc1d1891105ce25d4171896b0e7e1cf443e89350e6e1f3c4ea879704de17a41f285ed10be19743398ef1016e0eac58e848b15ca047c80b849b009e2b5c30b85cb220a2bd428184d309c2484c2678073214a232c0304503895630bc2cc854a8757004c57c888305de274c1d1891105ce25d4171896b0f9a1ba443e85cf07561f3c39e87370bda24d442f8203016e27542458b1d13562bd4402901715ae1e442e5884d11961a4457e43ab8e7e220a102d15300262be421683af05da274c1718913040a21742e785d50a3e1e5c0ff83850712444c226845915fa4a1407f8ef115e61ebc6928699134108164e9842d05da10a41f283ab13aa0d44102885e87cb1cfc28143ab843a004c57c878704de274c176842d066a10a45508419158e0ebc1bd8411043221f444086731de21ce42f68741019a2d3c14b837907ca004c57c8787075e0dec08f8b6b07562b5a39cc4bf0e7200cc42f4b6b80262be44e985e725121d0457a8b4f188e2b925a7c85b0e4a46b40694b4b961e002c57a4b238382347a58ec5ed28c6037a543cbfd2a2e0e3a1c9c3931b1123d65fc8a9e90072014428428991ea02244ce88030efe1374144875c94cf1a6445a428990be08241448b3e94cb1c848404a478e4230b42448b3e948747d45be499b8436266a510ce431ada0e7a4cdc7df100e2d2445a49299afe20345f1876f0b5e05ea493c4f9177523ee12784570709234633489d30cf60b9a064c4590192124a463c85f0e6e220a43fc7cd0fbe2d4457b487b8cd219f44e98a428f37185c3cd423392b20b8c17388a513fe249c1194871849235ca431c2e71ba90f261e48f388f3713e43c88d0b111e)) (q (ReplayFast.packedGroup 6 0x1840fd808715ca1a6457986db1a3e349407682ad14e502160428087810e03c64618be2810f018434c84730b4901866bf8061158e021600a825b15f50186406919480bb0f741ab84b2808f06f45914015810a022c0098047156a2be437489d3196e00542f985cf0096021c57e8ebb145e1874651895900c2083421388a7114a2bd418e8af713fe08cc28189e915160f2402e4087808e2ad404280fb11960a5c0438ac701af02049154087880622e2030cca313f501760098af915161e1c56b8085011600542e7804b0be632dc02e86e913a61d2c1388afd010e3aec30e820d063e0c440788232802b004c57c8047156a021437489d315ca454c06b8a73002a2bd43cd8ad7098a1e1403088590e4617b457b80d113d21c648768a8a80c3004c57c8047156a2b9400a8af50f362b5c0429153196e017490f8cb1075613844f4821d15150056572808522a6011c55a801315f232dc02e8aa101f61de4390816509a6018456b83ab243e32c407c87cd09c233440fe821d0fde2a2c30a8117022a1f0c2ac8015273a4b52030c72100262be43bc8ae501ae29cc0429153011632dc4e9850d064a227c75d8a2f044a455c03041658e42004c57c877915ca035c539808522a6022c65b805d13a6395c24480f915ae0c9444f8ebb145e0894030c95907b20184453802129c103e60098af9243e32c40ff84e081af011c55a80fb1801017604284290116004c0238ab515f2274c64c88830cfa19ec3ed805d05c6140c843820b0f2e217c1a689d9013b17b41b08744810b2bec2f28047156a233c6f88afd01f6274c042845d08be2194550809d15ca147c30e909d07ba0f6448b80d7023e03d406a80fd0966180425f908b09c64cec56b8af50cba18849b484a881eb344461e85ed0ade12fc17184b3069a3cf206bc9d314e618dc65a8bef187a15bc25f82e301ea035a04ec047156a0214432844d002603ec57c8c01013a045c1cf8615073208fc26983e71cae098457a409d808e2ad44678df115fa02146ec8865154203ec6008637005229cc22f845d089a027452693ad15ee03e456b81218b96185c5f540f9919e2194550801315f221fc2628283227a487204ec0fb13a6162c2e2842f17d61e8430b8da10bd902160238ab5119e37c457e80fb0dd222943f7808515ca027450581ad238203e457a91df15ee1f7c4328aa101662b1c9f08b5f0fca0884346854f1f2503e60238ab5119e004c57c879b15ae21fc24b8493066e1044429884f113a16dc3bb87930cba2a2c7b184c502c902760238ab50fde233c6f88afd01f60c2c8ab87f915ea2bdc3ef89e916be0ec42e485c524c6293408b8614810b011c55a88cf1be22bf445287ef114e02143fc831315ee12443ef841110ca2274550868d111a1cba042c865010a004c57c8047156a44b44678df115fa328c45287ef114e274c550809d15ea240c4de8a8b0e7a43842cf409d9542004c57c912d0fde274c8ef86230e0e395c57b8a8b0dd64a82042c013008e2ad457c88cf1be22bf46028ca307ba2ef489685cf114a274c4328aa1213a095459f86230e0d011e0908aa1091a0484550804708b6004c57c83af0dd2274c65b88a5187e301404e842b010a17cc6df9517041a08cc05cc31d219902160098af9075e0484550804708b632dc04e842b180a30fc44f86e913a601848a982e305ce25fc4a486bb010a102a04ec49311061244442921911a22322023c01315f20ebc4e98afd10ca2bec65b83e515ae02742db804715ca17dc8a98ac70832113c1a780a91fa60fdc06482e3017247ba023c8cb00262be407d89d3008e2f3457a40478b9e13748ed877f032e1cb466c85130a3203e425b80470a3623aa04ecafd10ca2bec465801315f20ebc07d809c87cb2bf44328afb1196004c57c83af01f6172c04ec87b08322fb422784930cba0272192c5cb15fa232c30b85f7103a0d745634121868e004c57c83af0dd2274c0598ac7064a2bec467829715fa116c1f28ad710fe131479e91c7045e04844d485e887cb02cc563829715fa116c467834700262be41d7837b01f6274c2e58ccf238e03b46098ae50a3e22a431287150cba1a3444a8a0706d64a7c545432588520d1c0098af9075e32647f488f30bc6231a13fc4dd03130f648f985be8243333c1a38411254a124c1b480c90ac604840c4886284e3172c46583f281f71a6413885a715fa03ec5728ebb19460c7c106cae513a6147c65b8a8681f7004c57c8afb07ca0c9455a8afb00262be42d38afd04e22b9407d820d0d32274c432851f1542404468f84d301da1f3c1cf823f10662b5c5139023098a164c68c94630bda2fbc5458fbb04524384768827f26b625f2419c0130b4e2bf434c8865119e09c4419820d0b9639f457a8de315ee1f7c37583b0864b0c942d3c27115ca169c46580fb0d322f8c28f8a268b4f169c55a801315f20ebc46586d10b963a4c0538a8b15ea09246d2887b852e2b1a23ac44f08e9169e46586d1041a263a2c9d0111a3e134c076876b0eea0a4c11f8069156909c63658afd0d3209c461f8ab488eb0d3c20c8da51d2e0fd411f938c84e311d442480fb0b26004c57c9321073e2a2c13482708b2711d4106860b0f9d11d623a8afb0d962bf4364884901f61a6445188a7108e117c6ec85931542326459885a711660b3c57b88f710f522ce0a085fd935e) (q (ReplayFast.packedGroup 6 0x52b457f42bfa10a016211ec34902b60fda110c53d096a1622107c365159d02f611e8b188167151429f8a1281174ff43e487c516da16b40a040858776446a02fc6f305823a6c171404785ce480a00ad20d0669004e02f8aa1010a004c57c805f15420eec0458047002a2bcc6c880b315ea02348ab842f12821c8411087a5017a0c941a58223041e4a4c15f4325808e004c57c805f154202f44e9801515e636440598af522ae1c8472b8779011a10bc192885f069a146c24e809c864b274c3d040bd84421e940098af901662bd43bc801515e6011c02f8aa11b22455c04683dd122e21f44e980bd114e30fc451875707120c9459f8ae50c063ef21c4c7790e420eec1a58029044633a494990210e8a15c44d840bd80262be40598af50ef2017c55083bb0416005457980470d4a227c751801315f202cc57a87790e42017c5508d9122ae02341ee8bbd085e0f641dd89d306220c947ca88a505c61d5c3838e9b04a23ba41a38ccf10e602f42dc4325847e017c009801515e6011c0598af522ae02346c8844d108e116c59f839f072e09bc37843118ef21c841dd92930c4608ac1a688a10e8a146c24e8c2e8443004c57c80b315ea1de400a8af3008e017c5508d9122ae023421789410116227c57b8de30d2633f4857822085d3094410380071999040e137878107ce537c67e40b3808e227c00a81031d462b94059845b08ba004c57c8af300be2a846c883bb13a6347c28f861d213a0f641ee80f5122e035406d80fc8207011c059884701162b1c226805f154221f40098af9002a2bcc4e9810314e64a1c5458f7715ae050c34c82291f3a3c642628a02820717cc02380b308b6117400a8af300be2a846c889d303d2305c21783dd122e39540b98f53020505ce72a874d0206109406740b3802a2bcc023805f1542022c5638c27114e2b9434c80b3156a050c539801515e6004c0c74143821e3c0c30a84ff25fe3be41cf848102860e440b98edc831f047c72a80ed012902ce0098047002a2bcc02f8aa1114e1a646138ae5199e03b404a804700262be402f8aa1077600545798347238e024461388a5180a3e546c889d3023e16e400186f680bf005457980b314e607a40098af9078e011c4e98d9100be11744328afb182e40541ec818f1a6e3ff4171405f802a2bcc0238d91016629cc04588a7114a3014174805f15f50ba600a8af303d2004c57c83c7008e274c87f842b092e0c4c0c7c9370386130a02fc01515e607a40098af9078e0d6c43e849709260c4c4ff82e9128e256c4b9843300be063c0c986fb16f216f2142c2331216090406f818f11dd090605b83d48467244c1ec901f063a0e2a070c85d01c108162f58f5901c317542dc40b386b600544328afb0db60384442408b81662a84045848c83171154464848f17fe0b9c16f8fe080ff30141a7807f000616e2045c04708aa0054579808b083243fc45340c992ce05ec08786dd0c25011e0c58aa110ca004c57c801515e6011c53981e9078e062c5508afd13a62bec36d8cb7202a2fb44428d2511021ebc56386990192201c031919512ee2ad420f8205098a1e147b041ff90b24422023c047050a062c55088830919011e0c58aa100262be400a80470f0a1de43c3873b15ae2bd454582d915ca07fc68c404783162a840648015008e216442d910303ff219436d40c98fb21232023cafd050a00545798311008e147c19285d30b9e175442e811f03162a844e980c9092648640f18a33066a0fdc48b8ac701fe0e1c55a847312cd032608f801315f2274c2268967156a03241c98335122e12cc07f8389049a09040ff8af51516487c1194325802a2bcc65b81e71f3a2bec24986992371011e188801515e60a1408f818b15422bf44e98eb910be011c55a91a506a20c9422b839300c2079c7ce867528c61bec25f851b10d90e4e3ed848c864b3ae4249921903ce018619a89d9121e2c72023c01515e6004c57c8eb913a601841e68af5008e2b941588967047e11340bd84630926124490c858b03c6079c189838e808f018457a801515e6004c57c8eb913a62ed40238325089a0e641cb80ed047e347c23186991bd10c962489219225a0b8c1ec830f0626118a023c1e3008e124a188c01503162a841c9848c855b079c20f428583162a8424680e1823e00544e98ef1085610b444087d9066a243c07085e9130217c2070caa1023e00545798881050a2a2c1eb842b13a610b43ec806312ee0cd448782e310fa12d426284bf15ae107c026879f03b60ab40fe800301be141c30f80e109e214da156c8810fb21e5c88784050bd50a1621589d3085a1f640318977066a23b40098af90116005457987870506087427042839ec6107c024848f0509062e57e80b3158e062c57d82ad15ea018455a8347002a0a0c188872315ed0ab60c58afb15fa0ab43d2801501662b1c1928347156a11cc4618b7f0436152c45b43258e5202cc56383119186086c8ea8ae4855b062c57d801501662b1c57e8af70507230c4cd425b869a12ca0c5c87d002a062a119c2d915ad088657b872915fa005457986a915ee1fc44528f310f7632cc9c5831b094a151c4a9883c841b1d6c3af872b09cd06f62358c1e832f1b6c4404165a146465416781b081f7066c00b40f99cca1aac043d1191205018604380611542021600a879c80c302145638473002a) (ReplayFast.packedGroup 6 0x9b40c08ad10ba20caa136c1d1021e364c0058967056222c460d87cb24c618520ccc05702ca38840bf87cd051602b40058013048a066413689e7162e2c343898a7d078e188c36d80c71a4a1bec774869d008d09b60058013015a1f340b28180848b06045824199900e113445f869902ca0a2c005801303322b4425c8a6c8333015c403844d117e06c41858699015a0a2c3e68e2102fe002c00984530332279c58b8b0d0e2629f43bc8721078e34945cb86610df2335417185f507b106660058dcf0025065e02b8b03162e2b3c7ed8a7a830348ac6e78ac882cb1f3414580ad0016065c0c0821b1072201c710816516e613840bf87e10f9a0a2c056800b160a2afc0cc8393161906661d789e70be60fa400580130e421de43a1928903322aac8b184a3117e11342b391c5048a0d4c4ec424590be27445b185df091624ba0ccc3af0ef24a243908743068e43f4111822b10be274447d85df11ba146c490894b066a0cf43308ee90aca3324122815f0c89060627080ad1c4205fc3e6828b0016004c2738181032e279c5828aef106a2afc58692890bae0ebc3908779145a2e5c42f84e304060d4c24591e126960dfc31182e28303139c05687cd0516201c0058013232a1a642838197051602b43e684e1100e46544d2818104da357441f88390fc61f847108b0d25121c84a4a84b5033214d4026802a8a0f140c6e78e0b15cd09b62398d450b5e0e7c1cc801104da0f447118dd30055139e403800b015a20bc273876b09a61f341458013032e140e58289c915dd139e40387931072357445a8cfb116e075c2d58b910f79138602b87cd051602b400580131606373c58b43938726315c00844a3836222c46fe4165a32a05945b381b089033fe40e6428b8fbe230c056880716e20a2c5a44381808e1bca195cb0d11162afa060c489100102b640380c1015a232c45b40c191960a5c5ae40ad852e015c0058013015a201c4658e4f01822e740938ae90bae2b2c55c834f16162c344ed844d08320ebc1958011035a220c83487db0fb2217c069c7250e4e034a195c0ad100e232c0608b9d024e2b2c5868419015a2c3487b939c824f002c5c381d70da229041958c4f1c3212c42bd40ad80ae201c4658e4f0182002c009848116c20e043bc88070182232c226848116c22d7409385cb1c9e002c00980ad138e2b445628aaf0bae0ebc390906910be0d441a984a3110243243e687d905c62134245879f09c62a144398870894712045b080ad11962d74568800b0cd2004a056c807119612045b08b5d1c9e002c0568aef0aee128a056c8070182232c226848116c22d74093800b0026175c270865d09ce19a405644e78b96232c312871f0e2a07cc3688e2125e913864458abf13c22212093ce4f024d128e5f68aee824f015c0058013113e13841c081270ef21c844f684a3061e195456144a392f2217a187c4dd1459049e02b8127023e2af44f08e05155e2ac455987210926137484084a31202395c0da83570d5a0c3c18244e18016004c093811f09c22afc4e1830689c30ebc02b800b00260e060758a6515d9049e093823980ae4ab411c8abc824f015c27084e707022af44e189e1155e29ac55887210ef2124c26e84a3210224040da81271cae21bc3568357148e33e415444e787022aca270c85d0bae2bbc5628419110a18f41fb43818e42217c4ae8979069e0e044808ac28987015c5f244a390be195465089788903201c8bd447b8e960d1c4348a1710bd0e4602b8da915bd06a60d581a886e315f45f68eb486db17a401389f6859f002c00986db0ba2190209acb73015e0b3c00881b10269073602b800b00262bb42eb8a3f162e3a7432041358ab216a45e386148183232c64b403580ae002c060820f052e28ea00cc03500160a5c0e886db003220548ca86991686043c1b6401988e6002c00c839109460f341b88c2914c607340d881350021074602b886681f7002c009869903623ab4577403588e60e7c01a848104d22f3c0aa8297101a11ec8ca403580ae11cc1cc839f047e002c00984c3042a37cc12c840f01f60dc40e89195052e1fbc01a8f3289871384239839f098609b2270c05708e60e641cf8329080e0dc4433436d8f5e29f46928b0480332f3c00c836c898711cc1cc83cb073e0964270828d05260a5c2618e430362152c527852089c3430c70d93be89870a5c239839907960e7c130800b0026465411b848f81020d9211bc237161912368698850806b363494c875b161a00d457f4019979e0b54038801888f71a64235c00b00261b6c83b40fb880e03ec207423780ae1fbc58b9561073d01f603e87c48333015c58b926b22c630a4851816503320b3c11b826d079a298a227c1d703a6196c6b180ca88670f1c53f440b99a64952144c2cf08de33fa015ca7d0016004c0158b05106a495a015c0570016004c44f8b1706f629f437488cb1272325c5868b130512172c219840b1d26204c0154433919611ec89f41a3809a1e7c00585cb0c4a1b4438e87150a76068c2c1869488170e9c55f428995de175c3948ae1292a1dfc97684891bb60a22202c5e90bd603644ec406d954e3a94548405790c201b402b44038016004a1f2ce8f19790f565a382ba875700cc19a4393859e00bc0208e18872308542fe8df28713247417143659b9e220c2148aa2864b026404b8a488583)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c0068079032e227c4f6800b0db6004c0e6813b160a2bbc58680c500561e7c0268466839b009c68c89ce827704ec5738aff0ef21c844428d1910be1064216842b097e131c1718bb5123a25ac2a48180827704ec34e8b65110a17a4216842b098e27dc0d5c0470f61065e02b800b0db6004c5818b17147e015c4f1813a80f312040058013113e4a645ea8197160a2bbc41a8b0d08d62a5443a89c9175601e47ce8fb5078a138c2a04197a5322f5436d819715fe2ba434d813a832f4a6436d8885085610b45ea8bed110227b43ec872105c6217c48e8ff90303190432381bb249104d60158aee81f72aac3318aa2818b5254281402b8016004c2eb8835005629f468e8abe81831f646e740759f6a190a01ac4e301824f62006c807008203ec14580ad006a0034592844a806b2dcc5b08011117e2d5c34c815508d5003640380ad008203ec00680750a5a002c145868f0dba22fc5b980af0f8a1f0c03e83ff0a9e04d403b81f901ca06aa006c0fb018a00d403a826f01ce0a2c056800b0026060402b93830016004c0cb800d15fe310455241979532310455b400d8016004c1b2889f0f4a073444286630cde19b44eb8aa30fb6421c1a3800d066a26740cb41cd8016004c44f87a5085210b421589bf1cda1f643bc800d066a26740cb8351006627540d4c4bf0e89065e3bc885f11f623741268de71cae16744004181961a2afc55581678e421b1207dc0ad0516039c03a803501f609bc005801302ca1de45ea81970302059c3ed8ac914122adc0068419069e0ebc4a7849111f60cf20cbc0ad0516039c03a80fb0016004c0b2872115a2477455f4167815a0a2c07380350016004c0b2877917aa373c3318bc30fb61f6421682e712ea17445b2912113ed059657f8b0d0cc655b207dc00b00261b6c0b280f393ce2b445828b0d0e4217445b285e910be2b8425f84c706ae0d542fd848b0e2625cc20f40558e422e5201ac05705162c5c02a93c7006a2aa2062c075100e465414481b080ab015c00580ad05162c5c74e8fbf00ae01d4020828b015a201c00580af16e614b407d8699117e46545b0816715be13d42e180f300aa185434785b503f20314a45854f00ee458c0d5416780ae002c056828b162e3a746b8801281f7015c403828b015a2c5c0058e9d043603ec45f8b610026221444090c9085a1f6402b89e30b162c0c2e88b650701015627a805481f732ec2514075900e01d407d8dc9051602b40cb899701f6002c0098807015a0a2c0738075117e1a640b381970352259c0e5cd2506b106a60d49183155506a6a518057162e2b4420d8a94832f02b4145800b0db5059e02b830b276e059c74e8663163e2b2423a8ab682cf059c5f68881138e2b245658a85155e1f6c1248e5708c616741b3416780ae2b3c14e8a9281f701d4020939c80eb015c0738807036222fc07d81670022074c03a85250f4501d640380fb0082002c0cb926300ea15d46bd4197900e01043e1416780ae039c020880709ea16a42d187a30f8e214417a8b2681f7201c0d888bf01f6059c5b08041100e1f0c44681a882cf201c0d888bf02ce201c45f80e7051602b4005817b0b16185436d8196835316845934197889a03b40878197039606a44428ad083970d64089929917aa2fb420a8417160a2c3454a87131dd20a7c0b6c0470df503ee02b8807036222fc22688b501ce010414580ad0016004c42287a301f607f405787c50f860b1c0b6817b0a9e1b6c03b817f0a4a043c089819717da06a44f38a7d082a17442f485eb01a227620cbc057152629ec1e18196835353d45f68713092505b60d888bf02cf024c23e40fb80ae1e8c0d888bf089a002c292860d012603b430f81f900221b6c34785b50ab20454a4580c508fa059c07d8b0d152a21c455f40fb8ab2153c07d416780ae15642a78b1701f7221420881a881cf0104403800b01ce02bc01780fb16e606c496f8393232a436c62740fb808205b429e828b015a073440380e7008205b40b3905d189e00bc057806b0f2609ac8ca823f0eee0fa429e828b015a002c009821513ce2c14577883515c22a542eb83c50c82192487080fb1dfa19940db8fb50712057a0b3c0570082039c0178807015e05b414580ad0016297448f87911cfa29842798b61095e498c0b388bf0dde23042ba848d1a8a072c147828d05ca18b4136c0e31be908560568041100e039c057807d005e05b4145800b00d61e4c82e8c4f04d630a420883ac80d701ac3b540e7808205b429e88070f8a0a2c056800b0026039c60d8329042a01d49318c790f2609ac0cc86db059e0dc441a42458016004ca508bc309f62b220ccc1b1237e22fa073c28b015a247c073800b02cb1b6c5f6811281cf002c00980c715c10106056800b0fc6059407383e5107201048418c1b171d039e0b28e2102fe1f3414580ad0016004c0cc826d01ce09141bf818115a22bbc41a8b0d14fa00ac2eb87790e424a246928a95172e217c330835709733e14037437f80ae2c5c74e8a7b147e3492073c0570016004c056828b0f9a05940cc8e2106fe09b40c0817f15a22c145778835161a4a242eb87790e422e5c42f821906920d5c8f08f8519e24d2c55580ed00de0f340738a951bea06841bc426d83022b4457785d7065506660b287e30fc21f3414580ad100e09b40cc437f83022c5a136c00b0026) (ReplayFast.packedGroup 6 0x7742e88a9b082e10542228403154e39b455289bf175a21bc1ab83ed01661eec32487ef09990776229815b07f20fdc248849305be0ae442e835703ba06d40598648888b2a9c2228aaa8b5f1ca43f98bc08b5b19a42e88aa31de6469439885e9196e008a07dc881052e03ea092c791024916ae13381248b53100c006821b1196123a2d3c79304c2297a2d2c4af00210cbe158832f12cd07ce0f9855d0e2d10062ad80110b8a1c6c0f98b39113a164c1cc84010905168e35c8ecb1b85000e3ae8489167e000c18240d390b2034a08cc3470231090e3be824282d31e940b4418190ba06022d0c5d1112101f6057807c8b3f230c49441ed879a07b22cec6350dcd005e31a80168027196400945938cae004a2c3d453002505e60bc801282df05bc00945838d12004a0b5c16b002505c60b8801282ef05dc00945518aa2004a2bdc687002515de36b80128aeb1b1c009456f8d86004a2b2c6c10025157634280128ab71a0c00945558d02004a2a7c55b0025153636980128a7f153400945378aba004a29ac5550025034e42d80d28047008c3b444438cd22f42121c00704850ea6221836881230ea40484527804e2772292c87d2919031e31a80c68a43174433343c98f160f2228fc779172d146601189828a271e2c79a4511879a22f210fc3cd043d141e01389d8804b00944ea42118c4a08420fbc79103ed13ee3cc882c897b203c25e44d187961342116c22d1cbd13be3cc870c89cf186c2fc44e18f3e4e9a267c79b0ee512be30b852689472f74135448d8daa02f2240c8c31be100fe006803e88eb3854039446ba8f602f2233d2ab042d113e788819688973a1c05e442993fa09aa20dc1c925b90ffe25489bc873b264c0d842758ca6004a083c3bb00173aa41f083a1078e29a41ce8a9f014209d41ff800b153a0134083879917be3e3c5aa400b873a2a7c13a800a873b3aa41f083c714d22614943400b95460f841d085f301420e7455285f31d520f841d0800b0a2217fa005cea907c20e8450d800b28f6318c453439d8be6370c076839d1942113450d8c271b0d09d62f980a11d520f8411f82611c2a09d454e877f09ba532a13acea907c2098413a43ff87c20eec1e38a6902160e84987839d07760f842388a5484eb0f1c0838a6884b3196c00941a38efe13748208fbd0ff61ff413b415184b20e72083c3e11d521e7c9d3804d1c2a0e8408381a304ea05442e58e39119e3f542d885af109a354438a87df190909d61d083e11d52041c70a81a307fe51ec026879f154617ec6c58a9f04ea52f455388e32022161c00984d30cba235471a43ff8f3e4e9c0268bf10bf609d42cc41a39d5201343cf86250c3e2a8c54f81a3155a002c28480128347187c31280a1234e187c54f8625154602841f08ea90f3e4e9c1d081a311c6004c68f80ed0fbe475c008830d88e20e620d1c89f0c3e18940508a54820f0c3400e800d28f6041c312861f03462a8a083c01d001a51ec1f0810715360ffc52a845500261a645fc8f27153e30045514107803a0034a3d830d1d520f840838aa30bf6068e46b8a9e820f0074006947b07c23aa43cf93a7009a0e841f381510b9638e40d18a9f1faa354427785af020e11345fc840ba812004a1ffc00b07c23aa43cf93a7009a0e8452a86991e0602840a885cb1c723f5429d84ef1076133a083c3e107423a2408387e7029d068e0d1800d0039068e3f783e11d520f1c534801d07ce2a7ca3d88a5114635a45a2844d0d322a6c009914d101100761e38a691d520f8400e81a307cf3004424825d040d007600e801315462a9c1868e1507c20f9c715947a87cf006412241a3803a286c54f80131c2a2a9c39483c714d23aa413783e106f60f9c83687f50fe6006454d81a3153a1dfc26e885f06aa1d7465086b1167d0f9e54f8e151d520f8400983c714d22d145568aa725da2a740d1c79f274e232c0d1401d954e0c341e38a691c2a3aa41f0800b28f641b41f38a9f07fe00749768a9c803b007402685cb0c4a14ec25a808125110ffe54f94bd15450f9e08791a30bf62a743bf8e0319650c3655583bb032d081e08783d10735040e103830c80af015c081418f80ae063a1f2c0571f710f8602b93828787015c51f40eb80ae03aa04ac05701290eb602b86288727015c803438980ae224a1c0c0570c5d00fe02b803e854f015c153437f80ae449a1b8c05729f90a7602b829c803b015c00e436580ae52ca1acc05727850cf602b93e88653015c9db430b80ae3a9a172c05714890b3e02b862a853f015c1f3428b80ae2a4a144c057160509ae02b89e2842f015c588421580ae0f82109c057157907e602b88d2832f015c58b413b80ae2b7a073c05715d9031602b86328183015c55440ad80ae29ea039c0571615010602b87a28057015c5818b170082015c581800d017a1a7c009869900562c5c33989e319322fb44428aa9041e10ac37182131eb626e449b830b081600448a681772196113a020c673001a02f45f6820f114e11347a780790082158c7ff8411252a0304009404180ae18644f190c905c500ae02b8b03162e19cc00680bd13c62bb451f861917da083c01580131ffe10ac02080730ac61554171817d16163e8403ccd91063e0f62020c057278e3554700402b8b9e19cc00680bd0f4a3644472800d017a173c10b400d8f4a201c056828b0082)) (q (ReplayFast.packedGroup 6 0x15e430442b999020ae464144df86ca22921eace6901cd0c5e18b83d488e7158c2398f3089ab011420f449d92b2477a239c2af254a101a0fec8c30b32152c6ae407997fa01e20dcc53d04e902d605a821703fa02f41bf87d30fa20a240dc849d06b6477c2398072893b0c541bf449b914a1fe41accd91180a10ba0dcc0bd042e0c5442e828904d6117c22e818307b24d4c17141838fee1aa445140b586fe085c0fe80bd0fa61f4413580b500e60f940af85cf01ce060c2268365037202b41ac83148373043c943839f051608fc3be8cd08307085c0fe80bd016a477c039415fa292085a0abc42f12a61c8c5c28ccd000e12946598c0b0efa2cfa05ac157042e07f424d82890cbe174405e869f0fa61f4413585eb20ee060c1d189230ba2190483b87a9016a057c0dc88aa8937085c391849b23aa039a24dc37f02ae083c0fe8865093a113424d8365099b050c0879447079d126e43280c109360d9224ec1fd017a085c3e987d108e60a2224dc48f079e0ada247cc7708de09a423cc29f072d11ce060826b114a301422287ef0ff20b8417182ad29fd11166c8841d91ee22921c7c17708110d6606d83b91e7a350401482e30e7e1e5c2f642b9879e204491942b7851202b404a81b781da39520abc21703fa02f41bf87d30fa21c8c1448359036e1a6434f86ab0d52219420a84550182085c135815707ea0e3c20e8b5a82af03041f4821704d60adc15c842f05ce037420e833d02aa055c2c98259075a15ec24d8f7d055a0da220ac0bd07ca35a21c7c3fd0f76055429e8258818b031430641b7842e0dfc0fe8359071e06dc18a4327a5c24b643c9826118f6045c058832725ee04521e7c5770a9a00420dbc3cf017a1f4c3e8828904d6111423987f70ff2105407385cf26a6347c173864d085e06dc1fe441588aa1052239c0bd08a711544554445817a11543d588ab017910561448f751d4a02b461a828a87db3ddc0ee43cf817a0fa4735438f83fa02f41f4837486b30d2418ac86501810c3e33a8c6485c3079c0f1838e855b03041ac83b7137a0a2a11bc41107f107f620185d1042e0dfc4618723046e07f4073839d0436130a11bc8c314ce0a24201865f0ba2230c3e987d10e4609ac11b80e709be09160ad820e846f0a24201865f0ba2230c3e987d10e4609ac3e685f3116e2194060823700e64064109815b08e6083a0fec2890806197c10b87d30fa21c8c2f983c3102a204c00884030bae085c135885f02b634442f49077041e02dc1e7815503fa36ea11bc2890806197c4618d7f01e22d0c0eb801103f712f40eecb650275056e0ad85450c81072e04081cb10ca2bba0e5c0811b1a100c4328b050cbe100c0408b050d3600645688b130fa61f444f385d71a3212fc0ad419989c640420adc85f20ee0d5447f40fb81a2141a079c00b003a0034040839d06fe0e740068019080603cc0bd815b12ce4a14582865f102a44e40e540f388060e742e88b0d0ef2003400c8ad113ce2c4c6c6858b1c76232c582865f10be03cc2f4886f06ae2a5499480fa82b706c40bd8011117e045c11b4127919614ba00ec00b10ca0072047c8c50a710076006801d17c605ec41083a70f9a100c04084bd018e2b8200ec00d0032100c00e817b115e023c04088cb0a462c4c56889e725022c145778ae10fa61f4428190810bae1a6c26a835706aa122c80282e2811f11e40bd850103321dd200ec01d03f6425445f8de1011d007600680190806203446588bf0d3202045898ad115de279c9408b050fa61f442eb801d10be4014437811f06ae018200ecb050d32495c53e400b803a2a8c465815b001500b640b88c52632049c01640758b1e175c2748969123601d407e401d803a1f34201800b1b9e2aac461815b930a2f8a00ec403001a1ba4005801d0d3235fc2478aaa803b056c20189bf0de61bd42db81e9003a0c1c555401d8016100c006801d1afe230c5f18f9125ea42040d88a9e82b7197c20140fb897e21d4515401d90ba002c4df8403001a2a9c779865f016e21d400e8d7f0d32349432086431f3a037c2a2890b123a122c437815e803b100c32f86e9001a2a9c42d8aab1b9e2fb412287d50fae00642d68a9880170034201800b1556111404080fa8017100c2e8801d01822a943bc88c300162a9c73689bf175a056c3f787f30fea10bc1ec83dd12e60774733874304060ab454d8d5d0e722a62156c9bf08060fa41ab84cb096612041ce849d1546272454f41dd880626fc3e887d30f520b9c0ee8a9b0996056427e859883bb26fc173829715461d34156415b81822a943bc8aa708062eb400e88c3001639b44df8463185e08240ad87d10fa6077454d821b052e2a7c55180a11f3a3fac272804683bb03045528779137e100c1f4835709961664240839d0d322a8c54f900527b2284a0adc2091cce1d0c2a187b7093a0c54170842f1282146c1ab82ba803b0074201815b052e21d4551401d8182041c1f084810039002e060830f088a002c187844503ba03045528aa70ef216bc54d8403154a26fc1f68a9f073a2a642658da5175a27442dd439d91860e742cc43ed954a39b420189e521022a8c24084ca861f100c0608aa50ef239b41f68aab00322a642d48a9f0bae0c3a1f6c403113e230c14b821b154627b478a41dd818211140ad800b87c21204005415b9536100c0ad8aa7137e) (ReplayFast.packedGroup 6 0x79c0c58a6c83ab1244249833703b6215c429871b0b6616746fb81d703aa33d203dca7f00f62b022ddc78515c501ee5698cdd15e1005e162886b00f6005a2dbcb0705ae312455b45a98d361a7c578454797b22fe45734539878e29d45ec8a7e88b30f1c5374457878a2a345448e2d15090fc61e28a9687c7227c4e588a707860ebc11d436b8d4210ba17ac45708b1057e42e83f10c85056e3d2809706d601cc0ad87930f220f8c145415b8f4a0e4c0af82f5041e0dac039855b0ba21a343f5865d119e025c135815b0a720a2c2db834301ce213c35787ef11bd056e0af82f5041e0dac039868d0fd6156c467884d0fde16dc0ad80e68a73172c200415f85ea156c2e880eb0f4a057a17ac36b0ab617443d288650726030417a8d3d04250bd634687eb119e1a2c95280730ab6174432e82f503b912f612983710bb50bd63c885cb097a215c17a814086d71a343f588cf0a8e172c1b5828b0f4a025c29c458d8692083a2a3c13b0ef61e9404b8729054e1d0229cc86511360302281c5a9042511069dd80e6887f255c1fb8ac4887b153c13a4401812e085c1f1c2fd02750e9e7798b0486ff1ee43db87f70a8d0cfe29a87c8866714dc3e143318a021daa156c61b0559081e30d8849040e28da191c57504e90c5e254876a8523206414842ff8f86223429a8076855b21241f1407d82ee202403e42a18e821d2439382ed00490a462a787c2851f01ac50685b104e9092e2d882458a9e15bc13a42078c36223a0f7c53504e906963c9876a833705c4009415b8d5e114a0a3cee323f104e62ad82748163197489b855a801f52ac007409b82f2164a04cc8b904960e9a04bc0b100e6056c28180b50f9a0dfc24088cf113a02f404b809b013215bc2d986c90342066a04cc5c50136026424080bd119e1c6c38a92dd0272051c12986250802066e2d680e6812f0dfc43280b10f9a02d41bf88cf02b6227404b8503090220940cd81a18b96214c42682ff0f3e0d120cdc0b10a0602d41bf8481012e209400880bd07ca1f340ad88cf042e2274039813b0ef606840cd81a50b9236cc426847105420a441cb41a585fe10449528077062e081c0f781a5015a0a3414790d083371f3405a80b106fe056c467889d00e604ec3bd85030902025c41280bd07ca085c208872910a617249528317015a1a4419140978162140c05a837f090202f41f287cd02b6233c44e8073042e04dc0d08865068209743e681370276233c0cd8097113a104406082ad040e4a9421e83710b920a4c12283970d320f4469890a50c0e039a103c729062e02b410383239742039a18bc0c1041e0d2483342ad8276233c2088857109e172419992a5041e0d2470b80e7250e0e320d0c8cf051601041e992a50882083c75280c0826f233c2e592f5034214c44298331026d068646785cb25ea0d0419181378b96233c432839f072e0a7c09b8d9483371df43bd828b02760d0429840b181620dfa0a5c01109523fea058c15b0f9a02d4467889d0a0602c42e885cf01ce15942c98c012a1e1c6c2e492a50af102c60ad87cd016a233c44e80b1087610fc29c820e81631f340ad80b5119e22740fd850308220ab42e48077254a11040cd81a1034a083c0608349029602c450a828a8163030418b8dc7016226f218bc3490b19052e06083490b9604ec0a5831707360cfc2c6c3d1071b419c056433f8742030469d828a862f03043a582e504c20e340a4801f0159052e1cf839904d2098414f801100a6052c38181d8855b1f340ad80b5119e140c156885310ae12a43b28d0f0e36075c52842ad8f9a02d4467815b113a07ec28182ad0682004418b81d703aa398a18bc71b038e072473142ad8f9a02d4467815b113a07ec2818481042e0a2c5fb83450f2220c404b92f504d204ec3e887d3048a0ab49888ffa855b21f4374826b0b3a219406082ad16ca36040c8882a848b1c6c38a92dd028e38220fdc09b0b8a203c429884d05fe1e4c1a2415b816a1f3432e824506fe233c2ad85d103f602d4281824506fe01cc10b815b067e02f42ad868d07ca0c5c35780e7119e16342e8813b10ca094c060905f01590c5e39485d105ba162c42f845310ca03041a6834b1156117422f83ad062e15145c2415b842e01cc39480b506fe156c34682dd119e091432e87cd0d3247d417a82ff0fa21744135815b20ee083c0aa840c8b1b02642f0810f02410cfe05a85e30a05091605a85bb0dfe1c0434c865d042e09ac3e6858d0aca212436685d106fe1a3416e833f10a612a403987290489178e240837e848b1f4412245dfa28210e22dfc31f0d7916ee2dd858d81ce173c32e8503016a085c135837f072612042ad868d0fa21f4c05e86af048b091428183710b1a42c22ddc503016a1f341bf84810b6e1a3446785bb038a37dc3858617109a214c1a180408b7730042ad85d1119e197409081dc8b6f156c2e8865d0f3607722d8c5550aba01da007c00f002116b6720813a8a9705dc2ba85928a5f17142b7871a8a07085c2978213016a1f3428180c107c20d1c1bf83930ab61f443e988cf113a104479e834704d60b8c2a5879710bd16a669e80c08b1f12c480445798aca09d42c9819b1822304c30a84b1183214042b0454b844623ca29cc0c107263b3a297c5030182174410983931a79140e432837e89fb3d442c944e5a102039a271c2590b26))) (q (q (ReplayFast.packedGroup 6 0x2e5415e406981d6475200bc0550726084c43280c1068e01a40738b95002d01a643280c1068e0e4c8ea405580d22194094847b00aa2b04587816715590156034812908f6034c43283e10f4a15844e584cb0c26015455c46138a0a1b94a1c83850eae1d4c3a785d110e5158623d886507c21f7c46793e1109215844e18ab9153217443bc872100d6217c226845f08ba089470f83dd0d1a096ca8584bf0c6a2ac22b0c86507c2116c035c7df119e22943f7888d0d1a01aa094c0d310ca1f7c3d288cf100a07843e289cb055e044c09487930c42044c265874b07c20fd41fe86e51cd6301420981bb0bfa446454c4505830e021a069c06901a6141423d856115822c545698b0f0ba228c22b0c50501a6272c2b08abb23be2ae22b0c50500d211ec0698d8d0dca174467194f28a0b034c4e58069057a15845608b1515a617442824561857a219426585611cb22aea2b0c6e50fde3e5c1d7874b0dca30140c3856110b607d22b0c3af0ba2217c1a78acd1586271c3fc84c51082487c2179463238a0b9a15ec8cf10ca156c2b285c30b2614ac2c782bd0c1914ae6d98b2881a701a443280d315822c5455683470a5611ec3d68b0e8a57034c58a872310ca2ab456080690d8a005a069c86500d2034c23d8d8d0a56270c55d8ab9153217443f887791146196435986b5048e43f41ec87d30fa21afc06e82e28a57363422d88a50ba234f4836447b919e156c2b285c30b26542c60c8655057b185430d8ba281a721940348017057a116c06942bd899e2ac455d8a99098a1c8c3c285d10bda1d141b08b9481a71d2c1f088a5030e1fbc7cb85d101a6217c0fad1190e46240a069c5d107c2216c1a38aa7137e2a7447b84c5243e2104a3191c505c5005e467855b0aca04ac2c9852b02e205e400b85c90e2a1c6c30d81f480d301a443283e10ac20af44e584cb08f627b45788ac1161e2ab48e3848d0e4246b474180d288f721941f084cb1792272c60288a70d3213f42038bf915662ba42e8847a89fb1f7c467855b113a13f408942bd90ca158415e8af115822c3c77b8aac8b671f7c467855b0bc63e4a15ec0690fbe4f8446785610b661134a608e1f0d1a227495285e30c2606843f782bc8c27116c5588e41156516ce034856110ca229c45286990fde22343098bf90b662acc50b86c48ac301a443287a50e9607844e58561007e37fa310d027155915863728c0509960f8431085fd062644642488a9908262aba0f0c8050fbe233c017888d0d1a227495285c910861e4c1d8406980d204e65788ac1162a1c8c43281e080d3219409c85610ab601a42e588cf028a1a649af456187c24d7c2d986af0d66273c5598ae90ba2116c23d41458e2a1c6ca88859282730514034879110ca172c46781390ab61b9473587ef0d3239f442682750fd2194209cc1391cd5051603487910b96233c2918827002204ac0a2856125d1051603485cb119e1e444138523002204ac0a285618fde229415ec45b057905164678827109a35e444b8e1b028904ae2ad854a80d321940348d8d02562bc456081e1a77a2ab2095c86507c201a49af81e1114a04ac83694f30ac210fe209871083c33634a6394c108b62284a5f877917422aca034c86500d22bc45608b1503c22ab2034c86507c201a44e58e6b0d3204e42ad81130b2609d40aa905d1fda314c54c4139887e16ca034c86500d242fc09594c704be116c5588a83098a5082095c86507c2229445387ef0d3204ac2d98bf91e921b14559412b919e156c2c98171167201ae44e8411254a12442e4812a80d3219403494c704be116c5588ab322f23dac3c284c50e461d141b091d480d31e4c45288a70fde1a643b6806b047e04e45fc80690b6519961d78ac08cc31594600465ba50e11bc348465991461acc35a8bad069633f48ab8b3e8caf0b141f38ea88ca7194c53b46558aca1832329c3e7151d191e24b8cc10925034e56989eb13962b04896834f01a64752277c0e70b9e13ba322c5710ae634622f7c5d110be096c25f84ab0e8a18e42f7425184120942034c0691565190e2b780108c7f13e43b08849208518f625f8a2a8c231c8c453885f0d721adc1aa83570e8235a4207c4bf0ff228aa196c4f90c2e410c5d787990d9a212444786110ec2522c08a832d2092103a2dfc2e310561abc2df4637897e096a31ad2c1173118ce66f80108c5f05bc2c9462d8dd2282a315c5d11da518a697092d903a6028a310c621075e1862310cca3156518666df897908d9184e2ad81390a6a14dc9528077013605c451e4609914630542cd91aa8c0f216c1a383511d36283a2e1c565027113be7d180ac87e703c403284ef02f6170c1f9425b8696096a0d8c8c31afe20340328793184a06c44c383411b5501964618be31afe01946c2460383ce199462845ff9c1a47e426980ed01fa1dbc1cc811f053d179684e85e511c1129600284a511c117f60448eda8bf330d405645f78cc23ba22fac78515b117962a2851a8aa7154c3e145e38a6a01f4009456186ea1abc5628ae9214235a2253ca9d153e3904552443f8d5e2b147a4841308aa3b3c31f843e880f2a7c3578a54858b0f1c253403188e2076200bc077254a0b1400b84070aca00c42b082748b67097c47a459d960e115456441db840600920ebc0010922124c0eb92fd14fd075e45388a5180a4704189890903d2) (ReplayFast.packedGroup 6 0x15ac05440ab898212dc054c5df05c502760df818880b3016458a80a9161e027443280aa81672fa43bc8ceb0ba21c8c0a287450bda17a40c8872300de02cc7d44145897e141c25988ff0cd619e483b40ab95a61de439189eb08d60444556885f041633ac3498f3f0f2e0b8a04ec05901522c3c3bc8b150e4621942358aad19d61a4c05585d1175a0a1c105834d0a0e0272055c865155a11ac4f580170dd221f40948ae319262e64111893110563cf406e8bb68153016400b8c07152e02a45698ea5267d02a600b8059180e2a5c2258b150152219455682290ba21c8c8a4834b069a1a4c3a282870a0d015e087805680b30514055805910ca075492d83bb0ba236347678ba7159a057456541d58ba2363442f8bd504ee07545538349159907563f881d5249509de584847517aa521411e8aca82bb1fc43bc85d110be082c3498287058a0d3467e80b3127e42bc5c2414580b2005c0a2815d05f204de30b813682bb005c43281450cae02ac02c815c826f071446785cb095e004423782770e3e04dc59c88971bad09de346889926e905760c385d11b1a217c374815d154e2c24315834d050e08948ab89a30a520efc61e837d1256540a0aecbd51b1a05740ea8aa520da1d646f184d30d3211820aecbd50ba2363442f815d03ab061c16282eb11ee54920aecd8d154a41b454e875919a2455c6f191df1ed6135c41e8209016e146a0a2c865015601640a283bb08ea2a9c54f86af1bc5051602c80ab10ca057428683e903aa0512129c77915d1075692d85d11b1a217c5d3834b069a1de45848ae904ee1abc706861d08ba335c47041458156016443285d102ba172c6c6885f17aa094c1a5834d028a219412981870ba2005c467862b0162227420881d508ba0bac5758b090607208c70642eb8d7a0b16143862b057b1a4c17142878ba219ac9a64253953e41b45a2415d9b1a129c0c385d1174e217c1a5834d04a609dc22e815d0d661abc17c83dd15d22b5426d85ee84ef2fe48ef8ae884a72bac3578d4c8163197434680b10bd20b7425f8518828b1f3459c87430e8205fc43c40ab80b2005c467855b015615942c98c012a1e1c6c2e48145049f156c46780551f2502ae05580590289059e3bc8cb2828b156c43283750d32164c089815508aa35a47f6906c8157156c4328059002e233c02a812b113a4a940948041082202aa020c04107a504a62ad88cf00aa227495285c9025605142b78137002102ae2e48d8d02ce02ac1dd8475153e41b492d81288157172405541678f3e14c40a2884d068215bc41240ab9b1a02ac226845f08ba059c34c8d4d02bb228c6f18ae913b62a940ae91d482cf164c13a853f285d05763fb88a10fe213241ee8ae92046096a094cba1153902ae4538cc30925016600b80ab02ba0164432879b0dd204a42e8941f1ad201b439187f91d9e059a094cc350ba2093c22a8128849f39d454d423d8ba2061c31581fb90de301445287230ff223dc42f83dd085e0d5c2598377097e1244a318e6705d60b8a02cc01710ca0574055874b047a3aa40fd845500b22a6a11ec26103f6113422a8ac50d5e2e020fdc5d117f22a7c7a48ecf1589062e262901682bb02ac46788650ab614ac0ae85650b8630042c9858f2a1e185429781170295057643288cf0156156c295815d1d521d2c374811308aa062c2098349047a35a460284ed09260c4c8e08a0b0f4e17f20c5c455154e2a7c4df81fb0f9a1f44453889d0d72104489684930316124211ec1fb047a1c8c6f68a90847b43f45448deb23a907ee5538a9f137e2a6c54085cf0f0e18420aec55b0f2609844de87710952163c1914153937a054c23884a8815702a443288cf015611340ae80d303f60a7c2478397001e212486982670b8a203c5e788532a1e225438d41fb84a6176a0b3d0bf0ba22a9c7c88a81153a33ac35e885f098a3dac485897328c602dc80b80de82bb219405480ab08ba117c226815d07d21d2c0a9816700b3117422f85d100b22bac3578bfd0bfa228a02cc72300b21e1c11490fd0fa61f441058745097e146429340598e4611742e88a8913764754357834d0c3a179402c416786f62a7c7c891d50d5e347c45180bb0c3a1fbc13b85fe82a7233c3c989bd04c231dc2548771073e354c1438d0f1a8a42c43468380815705742e8874b0dd2054c3cd8187114a301445387ef0d3226f460090bf0002059c05582291ebe17f41ee91490c6e4d6a0b3d0bf154e3e4454e8a8114d23a0c47b84c512e6405a0aec3a1058a3aa45ef810b07fd054e5fc89cf15d62a7c7a4812915121e1c114820b0e8a34040c388a5180a103a094cd771379034e3c98261240a295a054c865119e156c09584a9137a015444e843b254a07ec18185c907a651bc0a581530ece4ea418585510b110156095855b1672225c0b88e9f0c86164a00bc055017a0d9400b821310ca03041a383e10fbe1e94467806900e604a41078413053a0a2c0b38da50152461411e824f067a0fd40698d6f02ba03fc83989431231059e107821310ca03041a387df07ea13f415785750e0904a6390886501820d1c5ca85b281a71abc72088ab02761fbc2e5879f109901a643280c10fbe20140f087c5041e0abc5e9401780aa0e4c00b805504262194060834700d2039c5ca847a80d301541098865277a030200bc0550726005c075806901ce)) (q (ReplayFast.packedGroup 6 0x4ac6238ab10f0a04de67582bc8257505c076809481231d2c069800f0d561aa434c801711422194083812b0bfa2a9c1898091031e13b455d8a7902862b32095c8a10fde1aac35486a50d321fe447b849b025604dc0a28c351eee0d8ca0f41458e46000404a8055022e1ddc52b41378e46050c0008f97137a42fc02a412b928e242c391805900aa1e143c3864703ce07a437680b11562311c53540b1a34a02c41a385b882533bb403f80ed023e0252069c00f0d561aa4352801715d63d2406993630fe21de462487592716477c8ab8d69107a02240ab894112a624f48578be905d1034e35289cf002e1aac3548865020e028403c80d31ad22294a3e844d08ba0f741ec847305c603d604287d310ba096c06fc4bf0155034e08380a10d4a273c35586a90fde1fe445088f7077e10bc4a3891900aa1e143c389951b96191c3768f5301fe333c4de823a8163469406f820480ab25cc67580410e9a0b8c02a82e10b7a0fbc24940418fa647143a1400f802e2c0405885f3001e2bfc3bc91df08be1174484859b1965003e0588017160221940838aa3001e2b242ce843f1ad1003e08385f30d32034c452844d08be117422d8909156e162c60a859b0286003c8d58041053d034e2f986990fee1fe448481b5037e1b840a18a7516ee04b2058c0171602005c57387230162219448691d48163005c57386b90d6e27cc39189d710fa02c44328107154647541a588a5089a117423983bf07ba0f644bd825b01ea12fc06e867f1a3102c600b8ae70d721adc4f9872313ae1fe447b88a107ba24944328107154647541a580f5225a036c1af81ea814b15ec0f7408b8512197c07385cf193e351c2bf4079a0d64d4a035c7210eb2082c4529157107a1e8418893531d721eca034c7fd0ff61aac450820b1f2a188c37b4059894626fa02ac2e10e9a1bea020d31315b1007e35287d300f20b8a00bc01700b202f400f886501820154020820f0692104c0348ea505160f9c1c6406990ca030410780730e421102020c059017a007c02a87df002e4f840358069119e227495285c9026e212460080410e364b7420d8d0f038e0a4c1cc828d10ad01ae00f87df011501a607387df27c216cc02a807310ca0304467889d08224a942e485ad03421fbc40481ad00d218940524069815a419c07386af04d60d341a588ab08ba0c0a02ac865018207841078455069201a200fc059017a085c0ad8097119e007c107805500e60f9403584530d321abc073950b072101ae10b80730e520f9404b8865018201ac67785c280d70d241ea807280ab016400f820f042e015403585d1280501ae02c831480ab016410780bd042e056c00b88cf10ca030429580550aca164c6008ea50af2543c145889d105226f202ac0590726219422080c0803f016405e821702b6025c00b8393003e01cc1f2805500d604dc09d877b191d01ae2e8886501820e4c10b815b012e233c07390930276172c035889d254a02ac11087b480d7219406083931672225c0bf809701ce424c09d85d1042e09ac3d6909d0156226c9d78543069a12d425f850705160abc159851b0f3e0504217821109dd015603988cf02520154127812b027622742e480412126039c2b2865b25ba1c6a00fc05910ca03041c980bd042e056c04b8017119e007c0a9806b051622741db822908224a941e987772151007e3a5879b027612f4056801f191e0a2c172877701a644041b840ab90be4b043a3406b912e21940608393042e056c04b88cf02a60a2c1db822905fa1d0c3a3813b0eee149c2e5852301b6209c00880ad1c464da202cc05900d612344328aad08d627ac3ef87a5002e233c43e80b115a604442098f3f1d4a4e6c0428a97180e0f9c5878af1015619144d840b180b22194035846b091a2ab44f587df0f4a233c43e83e903c216cc58785d10c560a1c39080ab13620b740428c3d04561a345cc8745113a2b8c25a84bf0bce4a942e5825b0b12248429e916c81571c843a18741134627bc4d3834d0cba44f41b4408b8d1a2264164808a80d7005c02c814500d621943d280ab030e02c48ab9085024610bc4a0811308aa0564203865702a905661a4841320ea32fa0aac941174e1744736862b0c46217c1bb922105c605641fc40b1a90a2b2c5528903114a0c4c27640ab8fbe233c08984551cee35a434c87ef1fce02aa035c5b30ba20fa443287a5030e02c48429157085e254c03583bb0cae39b454f862b10be033e8fc8bf901761772035c5b310ca02c48ab8187210a0f744b287df27c2233c035844d1c3e1a3444e92a50b92033c94c83d3076201043f78809101614345a2820d0c4a08fc23c40cf8ac6455c0c3908507ba2ef41ec8ba70ba20fa41bd826f019e0a1c171814787ba10bc84e8779010a0c4452384a504b5033e137844d06f639b442f825108c61fbc45080af0342210c2a994e3022a0a4a058c8650b6617443ef93e1119e11d4552909d0c5601ac14380b1089a227420892a50b92033c53b814707a60ec402088090c4a202a067c0db019e0dcc1b7414784de194c53b8ae907a2051a0a2c01700b21f7c467874b100a07844f487c506420abc3c8811300b221943ef87a5002e233c22a8e771ad2301434c80ab030e17f4189831d09da101c5408a9d18020f2453440ab8ab6164c44e8155046d02a62e8804511b602ac28985e90f06) (q (ReplayFast.packedGroup 6 0x188c1ee874d0066217c4739112806721746fd803281572ae456583af069e03e2045cab715922bfc1d7834f0e4206f48ea846d141500ee338803a8053197c34f82bf030e2ffc00fc5d1003d003e4a386468013005c0078289001202f410b8029042e38ac0394029802e0a24014837b0cbe174405e874b10ca030464f80ad07da0a2434f8d9111460c7c3fb808a805302f434f8365114d002600780bd00120f940398217002e0a24055885d0ba617541ea80b510ca030406f80c31bc61aa435580db077200a41d640b589be02f2055c00f017a00240398393042e005c05a828910ca02ac06040df815a0a6c0878f030c2a187c2699091027502ae42f8de30d561aa405580c388ba477a055c34b069a037c1d64009801e0e4c10b8017016a00242e780e710ca030c07a820f018a15341e78371015503d606080bd051211541b18f750bf1030e06080bd06ca229c1b285cf01ce02f41448699056e311c15380c304461d1a061c26b0f42126a004c0c3001e0e4c10b8017016a0022055c4cd091d00263a580bd002e219406082891f3a30fc135885f213a02ac75c834d097e131443c850704b600242cb848b0e8625bc4c5893d0f1a0dfc1db833b05661a9c12a917304f9030e007801707861a641c988650182140c0628ecf041d015e17e828a80ab1f4c66a8742801f003c00b8b07162a27ac02a8f9d10ca041c5568057161e1de4034c1370d261c8c10580c280af003c4328aad002e041c58380551f3a03d402b8f9d13d621741178ae3188e29fc0f48d41132a3ff43274057962a1c8c84e885f00ae01a207ac00f10ca2ab400b8b0700aa3e7458a89ed15e21c8c84e885f277a01a61a68ac1180e112c0348a9681a704ac19783ce80ab003c02a8b0f0ef2005c5838b150e4627ac4328107155a082c03c8693026e030e3cb885f069a141c2f6836126b502c62ea85d305c601bc4b087971732090a050c09f07064c8a048c7d319aa2e5a035c7230fa602c202ac699001e2c5400b8055180e0fc40358865018a5032035cc07152e112c583872313da217c43280a100f242741a680698d2608a4283935a80ab1a640078017160e2c5439189eb15820ebc02a805710be21945568079045e2b8c27c8c470c2a06dc53f4057868e4cfa02ac00f0271007e2f5819f20ed003e00f8017001e01544718b0080ab005c18f88a31bc61af43fb89730a42015c02a8afe80af197c78b8ca680ab005c45187f7063e1af43918c3f0fde275c55b805500d621941628aa2803f034c2f98017001e015c6c6935f00d2007c58492670ef2277c7ce8e7706f636441128865077e0f742178107154e248c48c80910416058c08086f7018608ac0d484b281a7005c00780571b1a4d7c034801f1612499c1bd8aeb22aa173c2998d311d7202566c8885f164202ec37c81e90609007e7ce837b1bc6229c451831f1b22276c22687f711ee0efc2178919003e17cc4328aa5026e024494c928714ed007e45187f71bc6276c6c8831f1f3a2ba416085cf003d01a65808de315fd015e007805700d239dc069800f002e229c2268865012a13641e740d3801e1d2c0698aeb11460c7c6c8861d0bf9034e6228f9d114e228c18f8d91089a1fbc3fb88f7077e10bc48c886501a61c8c1bd811f01ea2a7c09b8787137a2a2207acf7323aa02ec07e40d3988a0dec0698a9f012229c2069cf73202203b426983990ede0a7a058c2270e8501a66cc8f9d00d217cc39188a7187e228c18f8d9113861fdc43283bf085e097c48c809114d6311c558822f243e0a947b5409182e63492034cd991f3a311439188a3063e30fc6c88a110fee45e47b9801f90be3ae405d801f060a32c40f48b210df1015e00788a3002e003c12b8b010e461fbc3fb87f900aa229c226859d08aa219404a84cd091e0f3a02ac01713e62b9c1bd885f1946229c68f9011089a03b405d84d307320c143b7811f10ca0a7a007c017001e1a7c35986af0d6a2c0457385d100aa2bfc16b87790b6e31245d6938b23be455c11f8209089a2cfc1cf886500ad0156007869f002e1abc5738b010d3201546248ab71ad2219404a40558d3e174439186af15ce1ad435986990fde22843fc88f707820f74485897312d201a455b8d3d00a901a60358069078a14e461a8a8c80d71e1c2fa8a8d04c24b2a034c62b0ba21c8c4eb823d00822b2417181430cd6319453a40558e96275c1d785d10e46217c39891a5006612fc2a284ab09d61e14420921f163a518c02090170049003e00b800f0122219408386a90d56034c0588d8d00aa01a44ef8aa700d62c22034cd6906f6229422e8089078224f44a2897100d2054c231406988ba0f7422689db290a2a9403c847301ea341202ac1070162363435586a914a6228483680690fe21fe447b8055093502c602c8d8d01622294a60825f00d71de403540b180b241b4058806996121de4034415385d2055c5f490ae828b0224170894f0c8d04ae158810f047e0fec30a4055928e015494c82f90f0e17eca1d86468163228435586a90d4a1fc43fc88f7157210bc4858947075e01543c3864703ce07a437680b08123034c00786ab0d521a6400b809110ca35a404a812b298e2292095c8a508ba116c1ec812a812b031404a8c351eee507a04ac09501da3eba062c143012a123c08b84a900223e5c28080c48257041c02c825f00f2) (ReplayFast.packedGroup 6 0x4460048b2a820f329454640ff996633f48ef831b104503f633481cd060d01f60b88e2100f903d62b286170b961c5ca87859281e31d1494482ef03b50376465880d001a1e4431285cb014e215442686d10602321438a40d5900a1e4c40d8d79040d03161ca8a8681831594307408f80120742042c565208501b63fb88a280d3148c3c884f906120ae468585770b0e138a032c65d0b2500be6588ac2805b17cc7328b3308ca1a64094400b80ea007a004c02f0012003410b806500e600b4432800b080601a41ce81fd0b1a1eb2034c07304260d1c3d64065801200b401788c301e220343ca840305123c5c945813a805f00b4032802f001221940058403050e2e9c2e8800d073a16646c681fd0d32217c1a4890d069a255c565865f1e2e06641654065801200bc432802d020e002c20188c3001a0e74406859f1aba0fcc5d38287217e507c034806c805f002400680090806227c432800b005a00bc03285d11b1a217c04284ca80cb27b46c6885f020e0d1c55b89c315762ae411d87791f3a01a2017c009080600bc2e88865005a002c46180f1101a35fc04281b11c761e5426582151482249c029885f272e18143059013167a197c722402f805a0024032800910ca00b4083802f10b603c46bf844d16c211dc16d8523272a1e4c167823f26660854029811d20260e146fc402f8012227c4f6874b10ca002c201885f068e2adc0178ab2805b00242408009001a00b443280090806363404784cb1729023e0048085005a36344328009113e27b414b8efe805b0024997800908061744016817510ca132c0478b9d118a20346bf87950d32290442f8f4917624e5a042c8c3043501d634e836a80b31b3c368817b25a900be43a865f0bd217ac34d89c923c23fac2ab8f850a1e01d200bc30f01f5002600b802f10ca002405e80c1051209ac02c8f27041d01661f4865f0d3e061c7a980c48013219400b8059005e00245838aad1e3e29fc2e8865f0bd23bcc06a828710ea27ac649862b134e12fc65f8ad3010a03162e885e9097e4274511801e810b2ab458381071de603544f586990b521a7406285fb161e150454b4009801221f400b802f00b2219404287a500533c9c014408593ae2a8c0c385d1213a0a1c07a8f530bd617a428389a7097e021465f84b3121a248406e801e81eb2a8c07a84551fda18ec73b40f5820e18ac55182870ba2061c4eb837b1592037418f88a701ea2bfc84282bf05ce051c1158c3d0bce280a07ac8a3063e1e943a585fd0c3a349c573910515b103763158aa3050e174484e818713ae1a6435986af15ce031457f9157024610bc18882e2816b1a7c2e884bb11ca00ec2f48641063e421424f8a5a8053197c34f85d1097600a2045c91901fd00a601488e480b300bc004801710fa21941f087a500b227ac5838ac1155a1744779865f091a0d1c06e80d5075217a443c8425098e26c417188f90e85016602c805f91c6095a02cc3e10f4a1a7c55b8aa30ba20d1c22d885f0e421412017c00900b200bc02f808b041e029673b80bc80bf016400b8289017a0024017808b041e115443280c11eea02b434c83c3021e3c0c30a861f0116083c05e845500be3064a5b825880bf022c05a820e805f016405e8365114e0164109886501820d1c1f08365017a005c14480090d320f0c35580a5005e017c107829d08260fd42488d6906320b7c4ff919a80bf1f7c03e92a520b6017a017c0090fbe005c402802f220a1f143e1820f24a20d8c3c98c771af221441a182d2814b1a6405240598012016404587a5002e21f407a89eb160e2b4c24680b5161e2194083940d02222ab40428f3d08260da49cd80d5134626c475c89ed045e17ec57140f58012016407a808b08aa044a07ac00900b2022c3d2801701ea03f4432810702260d8c73b8e0f23d602bc602826f06b20f644a0894702b2191c376862302030f6448584290ef21c8434b82e31d063ba44c040fd80120164045801710ca041c07e8aa51596104c17d40fd811602d408940f580b2005c004808b1592229c6b48865020e10fc55140b593d24f6a045c7df00fa022c2bd85e28117337c9528409081a11c4164801100ee153c2c1819a80bf02942c9858300ed0166004801700b22c1c560808b00be2c3a057c1e7082e124a055c0251362147a03cc7210f2e257c4c693c50a3d017e39083af091a27ac3d2887d10ca2ab41a3807925264694105885f0156268c3d08797136215b417a805f0b362eca055c3af068e0e141268b63070e23ec08c929300f21c848d2885f13461e8411789b1038624544ca8a1e8117002400b803f10ca00bca06405980121e9400b886501ea02bc4e581070116132c02c86e51b22301405587fd085e02d44a0872102b2217c54c88e7070903e62c98c09081102be00480f5002e2194083805901f2364405794c108ba097c04683dd085e01e43bc872104161e8437b885f045606a412d40af8fbe229445387ef0d320ccc057809b0b060bfa07ccab715fe2a8c390845b22ae098c9de8a0a81eb005c43280090fbe1e943a588050f8a0abc01789cb0996041c37280f51b22240c7098313155e13b454c40f595922f4c551402f80121f7c40287c30a6a0ccc03e802f015e0bfc95284091812160c04d40df8d521aac0a240db8486087490f40b5955e271c1d78721037a229c35486ab06b2))))) (q (q (q (ReplayFast.packedGroup 6 0x6a404881910f0203240da93291b4e01d40cf85af13ca21d4496407584ae06d40d4850d039a174432f830f1a4a1bec34e80750ad2011c1bb82b505e503260488163006a100c0fc80f30192075a079c08f032206a40d8800d0806066c0e585d70d36478430192890a3e48a47c2934b017601ba064c0c9011d02460b181f504ae06d413781a9006a00340e381b1080604d43bc85f7012203cc0c781cd036e09f492e80af02e503ce16d81a9031e100c07992890ba20024437801683eb058c01a818f080606b40ebc0c7033d06b60d4879f009a1744284827b0bf6066a0b8cba7060d048636588cb0241058e01a800d0102056e915811281674ca405941598102220433180d71591040e2f08a40820315942f986e90dca39ac60287ef0ffa0ccc3e287c3121214d42a781ad00220b3416185b10c5e01da07fc1a1035238ac014403781c6053a01ac037006a07340d8818f0342066c390822f011b4754437808c806b00dc07f8b0f13d62bc456987210ef210645f68e9b245633cca0c89ed10de19f45da818905c6266401a843881ff07f401b87210ef22f54a0c91ed0202058c15c80ff058240f439b4101958a4e2465b80c481ff2b9c20c84550bb218b2046c7790e424dac1ab83951d0647ac07f863d02b101766df834f08ca07d48ea403780ba00dc4e5808d161e2b4c56087210ef210641a7851520d24694a0c8cf307ea0fdc0818ea0811b017401b89cb011a04044ed815a8203017401b808d13961de45ea815a811b272c56589c7155e1de416e8caf10e241a48b88736806f01742f981b1031e068401b81b70e421ba41a7885f0ba201e6232834f1cca4464602846d1211017608081b10ef21c840d0818f039a02348f5822503c235a41088079251212fc11b81310ba20b4c437805d10bd04c633081d701ea1574710407983621de46b4821123be39dc390822523d6486403c8123131a18ac3ee407985b606c43bc92190f9a073437485f30cc224240eb829f036a077c0dd81bf033e1974098822316ca011442e807904020ff2080c08d02022c3c4f58ad302e22fb43e680810cba19a433080f5053d040608081fd93b62b2ca42815b88322fb4834867b053239dc6b485d9165e1242080c08d0ef245bc5ea815b020202040b1916f02021f340eb835d053d075e30b81c50caa030440484f509e2403c08a415b85b61c843bc822523da50645ea916f011a1ba41bd85f305ba056c4ac8cb70cc2229c5058335070602c453681df037e259442f812d01b602dc47e41718e421de4a8d81018ef21c84a0c88832512108c25f82e30766177a046c2db02e207340d8818f034206a48f58e0f011a10bc0f080af0c461d34080417182e24a645ea80ef037a023c39081b30fb21f6c2f991ed044a07ac15c81630b3a034c20c81d683d706cc56481fd126e0d9a0b8c26f01de1de40778bd502e206f6569825b17d903be57f86732ad901fe3bc8b0e806f07340d8818f034206a40db81eb0ef21c841a781bd17b2229460291df1c1e27c47768089077e01fc07789451246128401b90730e890b7656589c702e22b4a16dc35b011d050e0a184cd08de0f3a16bc56508150b4e2349206859f470451c42cb978a110a164c2c90b610b162a5824500210b0635c8469114d068e10a819b0362067c2d181a2857340fc70787368243172c09082b903924a1215fc19b049e2fe215ec11706190ae636686170e390ade34c89b68567186c4258c39018106e644087b50cba06e2018ccdf002215d40f8810b00610a9632e829f8aca091413a8c190a6e185408b957702290a6e0d8819f0336084497681c6827b201409e409582ee0c9400d84e2807702340cd8215045e074462190111a62228c01d875101290a4e2a5807d048a18ca146c57502950a1e47b8e2f07b1002600483a6805700240154135801204d20b2c00902c909f600488cc84f70024195401980120062063c009018d09de004949484c700242104039801200e20b4c00902d1097e00489ac84b7002433b425780121c4a12ac0091681093e004881e849b00241c4424380121c2211dc0090b4108de0048888845f0024a03422b80122782114c0091669089e00492808447002464842218012192a10ac00926c9084600493ca841b0024678420b80124fc2103c009294d07f6004948883f3002419441ef80124dea0f5c0092879079e004945c83c30024a1941db801211220eac009089d07460048a34839b00244f341c780122c4a0e1c00903f106de0048abe832f00240cb41b5801229f20d8c009161906a60048b048343002458d419f80122b820cdc00915dd066600487ec8323002454a418f80122b420c4c7db0d4505fe1e7817b8a9e09620bac009161a08941ee8bbd078225c458993cb1c560ba467e41718ef221dc8b78721283205c48e0845f20d205ce13d864682e31de4390822510ee1cdc044842d129e521c442416382c6108c905416385321de4390822522de27ec326920682bb15949f2827482b7048c90882e282b321741ab839510460f042178e0d12e223c428d41558cc61eba0a9c45d1e49051e2a583fe828b1f3404088050f8a1f0c09e879124a227d41d841398bae1abc5a28bfd072a0c7c2fe41378012061c4f389b105c623dca9286bc810f1194236808682570abc0a04129900a04762e5879107b504662e587911099) (ReplayFast.packedGroup 6 0x272074c2db22ae1c848b782250226115420c8e7701d203bc3168cb7098a06ec07883f681df1ba4651827e81d33aec6228ad5016b541465187368127023c00e801b045a01ec3bc808f003a006c116843301262f541e383068127023c16d801d045a01ec2f9826f0dd2024c22c83c722ae29b439084c5132239dc22a8419196e06bc0788fad1211024e098861708ce529432a407b878e29da028c3c50321006e00e805107e2006c03d408791ae2a3203dc4570039006e047801d29ea14441978967003631ec6d891ba80a301440d081e100f60854453407b811e014400e83c7036a06c42fd832f0562259c0cf823f09061dfc1fd809280a3021c03d801d016a0be42fd83c700a229d205ac66917aa05948e981bd0afa1f6c3ec908510ee0ae40f5407b80f6021e043877901dd021e07781bd0366311439087db0fb221dc11281eb05722b9c4f9808c80f7007403d83c714da3f4453a407b811e17ec1978967021e0f3c2418615039e306412c407997aa0c1a00ac2db17aa2c3c12d8ac119261c84a0c91a50be2546c00a405d84b2017413a40678a9e096421e805d833a3a02028c8e314fd00d633987ae805b05a40e3401d80f6063c01a802d003a100c006822701e6063a00ec2db00a2067c00e800d044e32c2028c8ad05b6023c201819b0bae13ec0ea8191003a00340e382271cce217c3a1827106ae06a434d8603269612e2016c07b0342063c0e680350e96078403c819f0f0a35a473b87ef046e00b442082d30ba208f45b29463010e240c31d81b7063a0c4c18c89bd09220ff40c8806710b604dc658402d806a01ec0c781a103c201e40cf8785046e00b4374874b00ba00d403d818f0342078403c819f0f0a08dc0168e771ad20734028819b045e328c7b580cd02be023c03d81a10336328c0c78d69033e078401a874b0f4a03a4481819106723d7c81c84910432011420881b5079a0de2028c08f0dd21fbc0cf85f30cc206d402880af03221e4c1e5876f25c24b6462f84d103a64b7a057c04529c240e4505402d834239dc0e681a9042a3644057802d036e02d40e38227093633ac02082e6816b023c6c88e771ad21d2c3d289e91206064419c8f5f08a2124424b8219036a104437683cd136501e603d81a103c2063c01a8079016a2fe40cd84cf19da410a03cc07b034207840c780350e96056c042822f00f202140cd8ca3039a049401e81d502bf071c1138e8303f5056e03d81a1031e00d46b48e770fde3e5c10a4079836e0d3c8a4808680bb06dc02e8078816b17440d4869f0cbe02d45ec872302be217a054c5cf018901ee054807b005f02044418dad08321c8c017414b95c6324c3c28e70827f324c7384127a9a22d44110411d8f0a5342054c0a900f63aac6738ac281cb023c71088050f2631dc62b8d791ca60044072855e81d318a404740a982b604fc01a80e900f620143e187c520ba02a401a8805027e01ec3e1905d0a6a1f1414880e9023a052c08981210aea049a0adc7cd02b504fe089924d006a03a408e81130aca201414887c30f8a14d4090812786ba164a090c333024201dca2a82c70b0e0042090c33302d6403c0b7411d8806070c0a281b28233023c4b382b104ce290407193f881d300d4402840300f627a43c9803f08fe032c0908e6b0d320a3a06ec8050f260a3a065c793100a1dac7298c771af24b7c1e78f9b0b0e183c0ec80cb0b2604fc38780e88153142c3ba4087869e021a053c54d206101ee04780350f2202a42e5807b001a20344658271014e18fc08c885509f603743688127060211f40e48c85070101ee0d387cd0396220c03d81a70f9a00d40e5811d110608ac4e58791220a10c44ae41cb8152172c08e8035034e311c31281f50f9a474c71087cd03e61a6473581ca834f00d40d380a90252147401a81a7015204a404281f4834f02a401a879103f21f340fe81a70447023c2e5862507ae013411a853b0b0a06620fec08f03f21f3408e89cb015200d43a587a5220a00fc7108d8311061b94115895d063a186448141f9815200d40fe808103ee069e441807b9b5a2d343348035023a02a404281a700f507de04785cb0f2218941eb804d0eaa49040fb84f303f2038c59b41fd8152172c01a879110060d0c40289f90f8907e625492bd0021047601a80a90f3604740fac081110636b40d381cba4562b4a0d3cc4524562b1465181739d76058e30e8426823b0494402803d0cd222043e6811c807b1e448418267010631e4279803d024a15d42c381290b26032c0d38e20824b023c13083cb024902a6054813588060034059c08123a502a601a8791016602a4090c1b30f9a04844e581c3006a4db4402884f066e3a52090cad328fa39aa059c1c3006a06cc3e6936d0f2220144f49233109e28a41a240a9806a44149b64069a20a01a2048cca514e901d632e87ae806b058c09a81b5036202440c88075006a00340e38729031e073420180b3033e3b1c05440b3836206443c0800d038e073420181210336175c0599228826b058c0d88091032201d401a818f026a369c0db41358f02232c00681c7039a100c95d819b0f5a02ce1aa83570165024603a8163036200d400681c70e52063c201809101e747740db40c99196172c3cf86250eaa0134749853b095a1b44a184091811e01664658059013101d60b18035001a071c0c781b10806)) (q (ReplayFast.packedGroup 6 0x2f5401b8cb700ee10aca3281e70b9e091c0624077810e2a2201bc08f079a3be428880a72925005608f826f002a05940e681a10226174401b819f046e1e145b294630bda061c03b809d049e06dc5fc88a5180a090430385b880ef023c2e8822d0232066c357820c806f023c00d811302ca068400a83d7009a087c3cf86250b96360c3aa8159046a14ec03b84ad038e0afc22385852312042401b4113811e05940d0801507ae047c0d4811317b21134127845b1b8e259c0d1411382ca06a40d080150226093c5ec416580ca00520afc9eb060d017e3bc8aff0d3e017a032c669023e17441b64015803600540e681a100ca1ba409381c7044e05640cf82370f0a33ac3a087d302be093c8ef81b1026e08bc0cd8b6528c616fa0afc01b024e198408c829a82b3068407987550362134c0b3406585b606840e6811f00360fa40d48065033e36440ac809d049e06dc61388a5180a0a1487182050ae6486433a809f0f1d05660478065033e1e140d0811f06f604640a5c1a301a606c2032c2db0352068400d811f0226027412781b7022230fc7088c27114a301416c8699050a0844102807d00c9044e0d481a1023217ec0d88059842a229c22e803a802b006c00a80590226049c0a5801b024e02040ac82f9026e220c216842b188a1ebc33d82e302b71e145588ad515ba36fc30e828682b3006c093808104de42b43d7814d85b619ec441819305420ecc1ef84c5097e179c0ff82ed15620eac42f41378f260aca093c08f0a5a01f42d8801380260b1429a8a4a8227023c00a83d7009a1e7c07986250b961d5411a853b095a16c422381051cf209d2082c56504e90166047801b002a09bc10f810500b2044c08cc08f07ae34e2089c2db0102220c3d781931b1a546c3a1941919620ecc0128add15b6080c5d64059811e14b403e824b00610056137811f00b2044c0728c93160e2b8c3c281ef1ffe00fc216801481cb03bc072811d0f5d039616d80e481df006c01780dd811e01f406e402f803601f4017840d1d3e10242268c09090a229412c81d30fde03ba089c08f00b204140808c070dfa034c5a5410181260402082c08f07ae1ddc24a82f88203020409387ae81d3023c11883a48127006c03e8cdf005e01ba02cc01b023e143402c809313d6096c5608b070cca090c65b90c9110a1ebc3ec8189066a104403e891512ea00cc204841f221e11340f185cf0baa4192049c08f00b21e7c1eb804d046a070c00d80930192040462f924105aa03a45b6410181aa1eba064c08f003601f406e801b00fa03242068e9f08123024242825903a61f04077c5370f7e03bc17f409385b60164137809301cb02043d7867d0cf63a141108ebb075e116c2b38025241d024e047801b00fa024c06ec2d1147a458c3f0833e8127023c00d807d00b20f5c0178e9f0812302424281c904b2074c29b826c80b31e7c2fd812509c2024c06a80590ef22d2a02cc1c300b21eba06ac77903cd016600d807d00b20326047801b22c6171c00d807d0fc214d44268f2d04b1024e16d811f17aa024c578825b13da090ca8287db221e34440258335016e4832049cbd5005e01bc3d78d8d044219ec0f3820728324dac24e406f803601f402cc409089a11c445380110d3205ea017c08f003610448b188850a4a1f8432e85e2803b131412487211f8a395c8d284d700dd006e00d802f003a0f1c0da401b803600340408059003500be00e802f0036003412f805100b3474c201402f803a0164049809d003600340174093803a016404e801b08060034064815880b3023c04980590035024e049801b0806003401781d68127023c00d84fb0806024c0d6818e8127006c006936c80370074049801b1396199407280d5163e08e404e80f3078e03f4453869901ba00ba06ac01d163e08e4079809d01aa00ba079c08f0f26360c0fb8e210445039600e80930cca272c00d81c307c603cc00e8b1f047200741d08d77011e1e4c7298d7901c603940ed85811c4e0de2072c79302022154426834301ca0662080c3310b9903ce00e8b1f04720b641f140f1811e038c082814c81df1b7c04740e98822149205ac1b7076a06d2049c08f003a0e8400d80931ac202d4a7a8051023e0fc4074805301fa00bc40280670ec6028c0f8810b03da0e6c0a48e2104ce0ccc07140678ade019a074c08f07421e443128523010616ac3b181f1021611340a680e309e635dc3b540b5812600741d0801b1ac2014495183f1078a021a049c08f003600741d0808d29ea3be41978c7b1b62043c5f08118811b0c9c047401b803a006c4e58665012600741d78aaf1572270c55991790e420232049c01d012602741e383af155e2ae44e183072456035c3e6810081270074049809d875e06da049c01d075e08ac1148884803700741d0801b012653d41f884e72546014400e80b517ea027205ac3c5151d027600e8fa1078a328c8ab8a85085e48aca8281888127023c00d837b003a09bc04981b103420f1c0da821f045a067c0cd827705f23e842d191cf0e42000a049c01d0126027403d84330ef200741e38c4514da29c414c80b4813b023c049826f0036047c10f82f901d203f404e40e985b631145658b0f15b62ba4a4284191ad20a644c885cf0c3a54146518d0510de018418c835707e9027637480e915e22b8c4f684dd23b61c846508bb50912) (ReplayFast.packedGroup 6 0x1f409380dd17aa034c11c802f161e29fc12d8b0715824324390951b196e22140f4833507061044019894f081223ec226864681a700dc15e8cdf02fe0042066cae902722c3a063c2030049028616d80a081570b6c055408f843e023a04fc0e3011d022e0f6808e804b0b6c0124071a5b2023a032d2e1011d01868b1808e80b30b6c4a8405185b6241a024c435011d00e621b808e806f0f2c0474015879a023a005c01500360a5c00d8015001a00642018037039a071c0db82270352002c0cd85d710be1cc41a989c90db2180c2698039036220340d2869b039a06440ea876b00d61e440cf90231dfa284a01cc7791175002e01b81a9002a0034113801b003206dc0e38403001606c462381d68017073400d83e90ef249742e8865f234a17a442f873110ea12fc019851b1242002a01bc135002900c60598402805b2ba40b98b08803b16c4009401585b6047c00a801d0322075402881a1006e014c11b80390062093c0db8c05114a00b40c385d104762fe4a318241046646ba016c19f032201240288191114e1a6445287ef036e067c00d861b00b2183430784d309fe03b45e3851707160374139802c80b3006c105805900e20b5a018c19f046e047c1bd8061030e08ec06680310c36066c30e8bf90d5e47e422e8fbb060901863308049845e066c5b2946300c100e616d819f0342047c0d480c71b2200e412781b7184e3014452828501c23daa01cc1a1035236440cf811f00360dec01c8143045e066c10a81d11ed62ff418f8b588073023c1bd81a1023e052a01bc01d002a01440c881a103aa047c01b8049049e06dc60288a70072061c15f86af188e06c48ab872110e20efc8d2808a80730b6c0288191114e1a6445287ef009206dc94f85cb0c4a073408f81f300b2311c0cd912d00c200e468c8241097e0a52030c6e9039a006c32e8013038e33ac03585be80b3023c0db8191003606c4105887101ba388403e833301da0ef2024c50d023e006c1f4837b010e040c0d8822f0336455c3908bfd072a0f641ee8e8310be23a4024806100b247e405d830480c30b6c0cd81cd0072346405b84bf05522414101828080b306c48ab842f12aa25041bd86e900360fa432e867f0526064c0c681c7042212648178b9302ad00de16d801d002a01440d081cd023e006c1f481a91b2200dc12781b7184e30144528111050a081462386750f1e19c40f38623013d00de047801d035200540d081d50036021c0d880ff01a60162018c08f079a053c076810f23f2066a00ec015023e006c01b8031217e03f403089eb152e2b8c6498ac11ce232dc1838991002600742ae8b0f1c42201417f4061802a00c407e803700ca006c08382db217e2c7c00d865d0026020444180430cf6064c856811f076605341ef8ebb04320874030812902260424871845b048104a62b2861b020a19542c9854b0c1e12c42808265291503f601b8129011e0f3427380fc8253023c1e68015006242fc01b801b0cc201bc64989ed027e17a432e829280df311400d806f0cba0a4c0408883011e10441d983df04320bb41bc80cd21c62b5456e861d072a109a080c06f02520402037c06f003504a600d865d052602043134031806e005408f8031027a057c28681630cd204a20b1d2990cd222040408bd50f4a2c7c44282f1023e061c21681890e6e23aca608a8f1206012481c88a4827b00c401b801b020603f608f80fc8207023c1e682b11df2043c15e81028063023c01b8015003600c409e844b152e2b0465b815900fa004c2aa85b122c6416a0acc081162a39c41d9872300d61cc48d28506827b14340218c47022604a644087af0f9a04a2089cc4500861d2c00d865d00260204441811302331e1c5418a9115123aec08c41138326020433d8112823336fc0b14113963e047c75d833500c623b44cf80490212116c04e88a5180a2a4481c87fe82132aec559861d1946109a021c01b0086041e44287af082201e603e80790025010e94c8bd50036197400980811b1a0ecc74d87430e82506433e83350e722ae40628aba8027004c04740318036143401b80150cc2021c94c8bd502022a5c4f68af1161e32dc0258721195e018c1c18bb512e22514021807d006215bc0bd4043995e1c8400d83e901022c54738874326522cec10e80428203006c080806f910a1ebc208807d19be01ba080c37b0036197414980811106064c33d82db253202046c68bd500360fa43a183b30e82506491484bf066a080c4b281850176040430e8ca3239e1cdc274410195d62ba4062c2250939029e3e681290101004e03e8012810f021c04740798592103201bc11f02e200da02dcab708b6151a01bc015006e42fc0e18079014e025458f80ef028a016c2928e73013a3a12053c015006e42fc0808079823e01e201bc015023e00dc2258079952e0fc458389b913d6096c12190c9110a32dc0c482e311d625d4141873f043a1e5c2f440378386005401b80790f22474c3e6813d010101e608f929900f1021e3c88086806f070c00a8037163e02540a28791110603244408e851ce602743c38106813b1c8c440819300360fa48568e671d365064031838312e2251422d8c3f18924a742b387f9008502560778081194a16da01bc08f003600dc3bb9299010f020c238896c806f006c04987af0a4a104401b87910106388c04a40378036))) (q (q (ReplayFast.packedGroup 6 0x2140cf40398066001c0d0800b036a00140e3815319d6089c1e381cd00360fa41378013180a229c020803907b2251c17181e50c8d00e60e681df037e55340504033800e068400581b5000a071c0a98ceb044e073400d83e90362098c1088cfd044a378c8ef8ccb107a07044a0803300d640bc3d990af0f4203640ab8b850c7217aa019c007000a089c0d081b1044a071c0a98de323be0704044893d04c620f44a98ccb19fa084412887ad05d100be00381a1001606d400281c702a633ac11383c7039a06a412b802f1b22060c02a803303220f64217897305c61d3426a88da8067002c0da83c7034207341378013114a229c3fc80de805f001c00281c7044e002c0da83c704ae01540d081a9030636446db801b07d206c41088877297a332c04483c102ea055c4a2896901b60aea014c66b0bd5009e0f2912b093100163d28007001606d41e381a1039a006c01386e9003a17443158005027206c40cd8805220a067c11b946300520644318901709a625d43ba89c105cd00a60038027003600742e8800b036a00140d887a5034204e40cd9105046e518c0cf8b65030e0f1c0e6826f002627a448181b70c0e4462002c007001606d4013801b003a18ac2e881a1030e1e941e381cd07d21c8443b8225024602241e083dd085e217c4c6893d12d225c4019819b0052064406d800500b212cc22d84bf0c461f7494440058ba2001405b80bb017e15242f5823b025a192432e86170b960ada014c01b003a1e941378029005d00ce00d83e9019d00be00581b50c560f1c0e681b7049e0d4401986230cd602aa014c26f00360dec01b8e6f01d2094415e88491cae202400884d30b8a18542da85590229007600e804900f1009e00d87a5000e002c0da83c7034206a412b80291b2201f401381b1005e11342048061007214d40be402f914a312c4814027800e068400581b50352095c60b8d910f4a00a41e381cd00361c8443b803b07b20f0421785f3128e25a4013819101b61e841878eb905c60df4502402784de034c127864680271134032824e800f04d401387af0cd2009c04088830f5e064c856802f000e1ba433d842b05ce0b8c4ba893f12d6004c09f800b0086011c7338b3b253a01b2009c04b004e02040058013215a1ebc44180070cf6064c00d83e9005e10ac17194f5009e01a454b8af1162a39c44f681592292483c25a820300a220dc05d88d880d3020444187af0cf6064c85680130a1a220c21582e312d60b9c4b1800b009e006c208874b076601a43918e67013a12d425f8109106e0dfc27b812a80d3002c53c8a9115d602a430e845d0672229424b8ec92071012e0138081002642b43d78883000e1ba433d8193005e10ac171893f05ce25d432e8085020a14f4023c00b00360fa41ef80430e461ee45c682011959010e53c8a9103162b72003c00b005e53d401380810026220c3d78193215a088412d8007241e1c8c7338091013a01ac10e8e9b05ce0b8c48a896b0086519465189b511ee2ff459d87b480873a142f9806929a22cb40228d91026500be01380810026220c3d7865d215a006c1378007005e04fc018814d006e01ba018c7930aca04142a58e3d095235e404d402f804e002c00987af0102220c13780070cf6064c0428125047210ac0178b150e46031a017c08111061ebc0c990ad0cf610ac19a89330212116c005809d14023d9a003c193010242b4110825b241e1c8c1768e9b05c600944b5800704020dfa013c7a5004e00c4009801b100a223406e801d03860514440825b012600ba018c7a5004e004c01f89e90036049c077402382ee1e4494882ab04ca13cc0bc4013826a004c04091d3002636340408031001653d444088830856064c5ea804700462a5c5878a7f02c22c544f68af10cf64ca42f38bb505ce06542174023808e00c401181010085008e0098081110208846758022808f004c04088811b1a3a6c023802304b5011e00980810016220432e8d8d0aca03d46588add099206e2011cbd50102220c21588811b1a088406281e680271e940238023003601f40258013012a16c2025c031001653d45ea804700962a5c5878a7f160e2bc412d93611a2232dc390853324ea3ba48ea84bf016e1502023c7a5004e006c03e804705ae0256024905a808f00c40058bd50be6012c54b8b0f14fe2c1c12d90c90e4234940f48ee9196e02c437d8b650b22011a025c093012900c60258031001a012a013c5d10cd2006c1f488850bd210b42158027054622042b88063074625c4491916d093e0b2a063c9ed018d012e0668d8d010209bc440888303260ecc0259419018f1d0c063885e819b002c0708bd50f4a006c011812701ba03ec0178b070dfa27b45878a7f15e2096c56081e9193a0c3c28690c9009605b2011cbd500360fa42e88669054614540668307196e10ac2f4888101a215c401180630746001c396910f12e2248c221859b01c503ee00580e117aa006c093809313da2c3c53f8af104b62c1c9b085eb1b5e43240258b6501f61c9c5da81aa81c317cc07080fd17aa19a42e8851511020bc418382a3204a32dc0688571080a0cd45b2910f0e6a12fc104896506a216543ae8ab881fb03843d2801b006e0af473780110b162f5400d83e90cd2474c44282f10ba2409465b857100c60e8c4b88923221e12fc071c5490301038600d826f0016) (ReplayFast.packedGroup 6 0x3ac1fa4019800200260028217004e002200ac001002e006400d801500161004145401580060054201880513d2007403380530ec6028c08581f1011605241cd8e2104ce0ccc04f4019800a000400b8403003602f400180f3014e006401282170012000400280e70806009e33d867d000e00140138ebb05c5009e00080bd0072137a012c001000a007400fd22b041d006600080030f22189400a80870b56020c10781f101e235a42798ce0802f000400d8003188e198409b861b02760a9c145865501821e2428084ff021a30e45e382ad0ece005c10b80971ccd005e00184a90806007480782cd08fe04ba007c217012e0bf2005c003006e3582001c0010006100c0078073001a085c39480970016084c00b835306a200143348883085610b42839024802f0004272400b8002000c00588cb001e003404b80730722039c00b879f0b9636743688098802f000420185d700e6085c04b828b0efa005c1078019042600040028073110610ac2168bad06a60d442838d2c802f00143348419110d003e00280010006002c465821b041e106400680971105002e00280010006100c1448663001a025c44040038002002c07380bd001e2d1400080050016039c05e800f0d5e19a400183e900e61fec3fe8ca3077e248c00f400f800201cc05e800b0006003c10b80e719463e8400b80c3085d005e00280170f5e0014003867b0cfa0b9a00bcebb0009003e000801d0055002e0008073017a005c005828b000e0014390877d0cd2546c1238caf004e0faa005c001002e006c0018073000202f4005802504260d9461f86b50d66307c0078004804f54ec00240258c2e00dc0e28e6f0b4900862e881dc802f0014000801b000601cc39080bd0aca007400b401b80020014144802b0069005e10b809707ca06e2007c42f23a6001c0028cb70311000e00080170006003c14540178002000c145820f00360a72009d22b0009003e000820f049a0004002800700e61df439080bd2a36039c1238caf0cfa0b9c01286b90d6e10ba001c001041e01cc390800f0426000c68b80e680070004001800f002e004c01380210aca04142c98c192445009e000802101e9003e0008003002e004c107800f0036009434c8001004200dc12282750b2614dc52c8027002209741cd4027806e073c0a88586804b0004052401b800200140098017041e003c098922b17da1f341524017800a0004755820e8007000400980bd041e01cc390801701ce173c26180010b9e047c137837b011e04ec3bd84dd1f4239dc35c87210006180200bc001000a004c10784190c3614542b280170036008632e824c8037186c0ae40178b961e7c3aa804d0a7612b42238c7d04e9004e000820f0056003e00084148017000400285d10cd20772004c7af0009001e000826a800b065c000c0010036001c0068019036e002414b81a90016203420181b5000a07543c2819f1ad6066c49389871c6208fc45f80ed089a35ca003c00103420024002801b03aa004c3c2819f001e001c5fc832d0335001e0078001001200140ea8785033e04940db80130342002c0da8777010a066c11780f7114a001c6b9400f8012000400281d50f0a067c092801304de068400581b5078e095c12a81a9220a071c2228153001d0006000801b002e100c14b800d02aa008200bc001000a42fc004844b002e020465287af004219743348085188a046400480050eee006c2a58082804300143c38a8c802f0004002844b217e0024882802f0f0e01da000c135000202cc0008009007e27a400b9105005236dc334802f1431005e3d280090e96002c09c8a711b6e00bc013400180160024002801b005a020400b8029078e1ebc441865d023a19ec33e842b0062000417180210b76056c00240218036051c0044017805a0204005800904de143409282390f5e220c32e84110326000400b80330dd219ec215806305c600844c4803b162a2b044f687230e62469401285070e8d00ee00580010212116c61f88a5180a00ec16786bb01720f6201dca7914e200e665188f68067002c11c80011106096c7428221012251946218ca301ee10ac4f98733084d005e0048125000a1ddc00d84f9002e05dc18b402d84de00240028777003600fc00e89e901ca070c0644029800a002c3c28a6e804f016c58340179d3e03e2004c017026a00143bc80170012009c0028029005e1ebc32e82f9001602048e980f504a6173c1ca8001005900be002801b003a19a4812873b23a500a600b800501aa1ebc440802904a61cec68c4029804e001400b929905f21ddc06a81c311021f34014805f019100a60028777003600dc15e8e6f1012121c008402780fe001200bc0050ef206c2004c00500161de403d40078fde08fc66d40058016001c0da801b000a003400c80b5080617440db81c70e62089c14b81a904ae002432f8055002e4092002c007001606d400281c719d6073401c819100d600bc17180d9004e1744014402f807600bc0198007034200140e3815311ee0f6445188a50d6e1824127819b0f36067a013c00b0072013c0038191005e00cc0028227036a0f1c46d81e501b20114096819f01da1e4404285cb033608bc013912d28c60cdc13c844d049e12d43a188370f9a28741cf403b800e00e40c8802f0dd200cc00581b5078e06840c3845f19462294453819b015e)) (q (ReplayFast.packedGroup 3 0x25c10b8ebb1106046c4ac84110b160504204838f05ee008c1348010802f035c00240138002001400d800f0006007401e820f249a000c40287c3052241741468018801f0004001801b010a04ec009828b001e00040028565002d004e0008005004a006c0018027012e004c10780750061009e2018003003a11fc06540258002006c0018085027615942018019042e025c02b8001000601c4032808d022e169c1b840198002001400bc01d041e106491580050006201402e85350a9e1f343e2812122ee164a00ac001000a006c2018003002e039c00a83650032201400e820f004a0abc92687c4804b0014000820f0832) (q (ReplayFast.packedGroup 2 0x1c8e98004801300140008003012e27a401580a7054e00148fe80078002003c0738015015a001c1098239080602f400d949b041e007400440078002002c14580130802000420180bd001e039c6518013042e004420e8005000e3aec65b811b05c500460008005000e113420180bd0006002c0098017041e) (ReplayFast.packedGroup 1 0x14000801b0006003414b8097003d000e00080090426001c05e80030b82039a001c005000e19a444080050002000c0038669012e441401040098012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457643 : (runProg 6 (evenMask 217) (s2457643,get4 s2457643 0) p2457643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h42 h44 h50 h58 h59 h61 h64 h96 h120 h122 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457643 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2830 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3948,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z293 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z975 u148 148),Z4032,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1583 u96 96),Z2357⟩,⟨⟨Z499,Z3384,Z499,Z499⟩,⟨(R u70 Z1099 70),Z4142,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,Z2464⟩,⟨⟨(R u6 Z635 6),Z3752,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1336,(R u70 Z1947 70),Z2656⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2849,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u50 Z852 50),Z3970,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1490,Z2259⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3231,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z995,Z4054,Z995,Z995⟩,(R u1 Z1649 1),Z2386⟩,⟨⟨Z528,Z3445,Z528,Z528⟩,(R u71 Z1139 71),Z1831,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u70 Z673 70),Z3854,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u71 Z1988 71),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2900 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3988,Z900,Z900⟩,Z1526,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z386 1),Z3291,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1032,Z4076,Z1032,Z1032⟩,(R u42 Z1704 42),Z2409⟩,⟨⟨Z567,Z3519,Z567,Z567⟩,(R u120 Z1196 120),Z1863,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3908,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1391,Z2042,Z2742⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R u121 Z2973 121) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z933,Z4012,Z933,Z933⟩,Z1545,Z2331⟩,⟨⟨Z448,Z3323,Z448,Z448⟩,⟨(R u6 Z1063 6),Z4111,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1758,Z2430⟩,⟨⟨(R Z602 u5 5),Z3642,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1277,(R Z1901 u69 69),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z746,Z3930,Z746,Z746⟩,(R Z1423 u96 96),(R u42 Z2122 42),(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2835 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z806 1),Z3952,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1477 u89 89) u125 125),Z2205⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z4038,Z980,Z980⟩,(R u32 Z1590 32),Z2365⟩,⟨⟨Z504,Z3390,Z504,Z504⟩,⟨Z1105,Z4153,Z1105,Z1105⟩,Z1797,Z2469⟩,⟨⟨(R u6 Z644 6),Z3757,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1346 u59 59) u155 155),Z1952,(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2887 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u50 Z860 50),Z3976,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u32 Z1494 32),Z2269⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,Z4060,Z1001,Z1001⟩,(R u1 Z1659 1),Z2390⟩,⟨⟨Z538,Z3471,Z538,Z538⟩,(R u71 Z1148 71),Z1837,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z679 70),Z3896,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1379,(R u71 Z1997 71),Z2703⟩⟩,⟨⟨⟨Z163,(R u120 Z2904 120),Z163,Z163⟩,⟨Z907,Z3996,Z907,Z907⟩,(R Z1531 u96 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u65 Z405 65),Z3296,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z4082,Z1039,Z1039⟩,Z1720,Z2413⟩,⟨⟨Z574,Z3546,Z574,Z574⟩,(R u57 Z1223 57),(R Z1875 u5 5),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,(R u120 Z2051 120),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3052,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z4016,Z942,Z942⟩,Z1550,(R u42 Z2335 42)⟩,⟨⟨(R Z472 u106 106),Z3351,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u6 Z1071 6),Z4126,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1769,Z2435⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1918 6),Z2639⟩,⟨⟨(R u32 Z758 32),Z3936,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1428,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2839 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z821 65),Z3960,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z308 71),Z3198,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z4043,Z984,Z984⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R Z2377 u106 106)⟩,⟨⟨Z512,Z3417,Z512,Z512⟩,⟨(R u7 Z1118 7),Z4159,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2475⟩,⟨⟨(R u6 Z651 6),Z3813,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1356,(R u7 Z1967 7),(R u120 Z2679 120)⟩⟩,⟨⟨⟨Z88,(R u120 Z2892 120),Z88,Z88⟩,⟨Z873,Z3980,Z873,Z873⟩,Z1500,Z2274⟩,⟨⟨Z368,Z3247,Z368,Z368⟩,⟨Z1005,Z4065,Z1005,Z1005⟩,(R u65 Z1679 65),Z2395⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3489,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u71 Z1155 71),Z1846,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z691 7),Z3900,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,(R u71 Z2003 71),Z2712⟩⟩,⟨⟨⟨Z189,(R u120 Z2908 120),Z189,Z189⟩,⟨Z919,Z4000,Z919,Z919⟩,(R u32 Z1536 32),Z2317⟩,⟨⟨(R u42 Z425 42),(R u120 Z3307 120),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,(R (R Z1745 u106 106) u114 114),Z2418⟩,⟨⟨Z578,Z3553,Z578,Z578⟩,(R u57 Z1231 57),Z1883,Z2606⟩,⟨⟨(R u71 Z727 71),Z3920,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1409,(R u57 (R u42 Z2070 42) 57),(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3092 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z4022,Z952,Z952⟩,Z1572,(R u42 Z2340 42)⟩,⟨⟨Z478,Z3359,Z478,Z478⟩,⟨(R u6 Z1077 6),Z4131,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,Z2450⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,(R u122 Z1308 122),(R u6 Z1924 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z772,Z3940,Z772,Z772⟩,Z1440,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2844,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3964,Z845,Z845⟩,(R u32 Z1485 32),Z2255⟩,⟨⟨(R u71 Z312 71),(R u122 Z3203 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4048,Z990,Z990⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2382⟩,⟨⟨Z521,Z3427,Z521,Z521⟩,⟨(R u7 Z1126 7),Z4166,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1824 u44 44) u164 164),Z2484⟩,⟨⟨(R u70 Z664 70),Z3820,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1974 7),Z2683⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2896 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z895 u114 114),Z3984,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1514,Z2278⟩,⟨⟨(R u1 Z379 1),(R (R Z3260 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1022,Z4071,Z1022,Z1022⟩,(R u50 Z1696 50),Z2401⟩,⟨⟨Z560,Z3500,Z560,Z560⟩,(R u32 Z1168 32),Z1850,(R u50 Z2551 50)⟩,⟨⟨(R u7 Z700 7),Z3904,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1387 32),Z2016,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2926 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z4006,Z926,Z926⟩,(R u32 Z1540 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u42 Z434 42),Z3319,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R Z1055 u69 69),Z4105,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1751,Z2422⟩,⟨⟨Z590,Z3560,Z590,Z590⟩,Z1237,Z1890,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z735,Z3924,Z735,Z735⟩,Z1416,(R u57 Z2078 57),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3096,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z4027,Z963,Z963⟩,Z1578,Z2345⟩,⟨⟨Z490,Z3376,Z490,Z490⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z625,Z3743,Z625,Z625⟩,(R Z1316 u89 89),(R u70 Z1940 70),(R u50 Z2649 50)⟩,⟨⟨(R Z790 u96 96),Z3944,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1452 u61 61) u157 157),Z2185,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2831 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z800 1),Z3949,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1462,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z294 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z976 u148 148),Z4033,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1584 u96 96),Z2358⟩,⟨⟨Z500,Z3385,Z500,Z500⟩,⟨(R u70 Z1100 70),Z4144,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,Z2466⟩,⟨⟨(R u6 Z638 6),Z3753,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,(R u70 Z1949 70),Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2850,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u50 Z854 50),Z3973,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1491,Z2266⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z4055,Z998,Z998⟩,(R u1 Z1650 1),Z2387⟩,⟨⟨Z529,Z3446,Z529,Z529⟩,(R u71 Z1142 71),Z1832,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u70 Z674 70),Z3866,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1376 32),(R u71 Z1991 71),(R Z2697 u114 114)⟩⟩,⟨⟨⟨Z141,(R u120 Z2901 120),Z141,Z141⟩,⟨Z902,Z3991,Z902,Z902⟩,(R Z1528 u96 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z391 u137 137),(R u120 Z3292 120),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1034,Z4078,Z1034,Z1034⟩,(R u50 Z1705 50),Z2410⟩,⟨⟨Z569,Z3522,Z569,Z569⟩,(R u120 Z1202 120),Z1866,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R Z709 u143 143),Z3909,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u32 Z1392 32),(R u120 Z2043 120),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R u121 Z2976 121) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z4013,Z935,Z935⟩,Z1546,Z2332⟩,⟨⟨Z450,Z3325,Z450,Z450⟩,⟨(R u6 Z1065 6),Z4112,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,Z2432⟩,⟨⟨(R Z604 u5 5),Z3644,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1283,Z1905,Z2626⟩,⟨⟨(R u32 Z749 32),Z3933,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1424 u96 96),(R u42 Z2124 42),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2836 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z809 1),Z3955,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1478 u125 125),Z2214⟩,⟨⟨(R u71 Z301 71),(R u122 Z3195 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R u32 Z1595 32),Z2369⟩,⟨⟨Z506,Z3412,Z506,Z506⟩,⟨Z1110,Z4155,Z1110,Z1110⟩,Z1798,Z2472⟩,⟨⟨(R u6 Z647 6),Z3800,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1347 u59 59) u155 155),Z1958,Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2888 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u50 Z863 50),Z3977,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u32 Z1496 32),(R Z2270 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z4061,Z1002,Z1002⟩,(R Z1661 u161 161),Z2392⟩,⟨⟨Z541,Z3472,Z541,Z541⟩,(R u71 Z1150 71),Z1839,(R u57 Z2502 57)⟩,⟨⟨Z682,Z3897,Z682,Z682⟩,(R u32 Z1380 32),(R u71 Z1999 71),Z2704⟩⟩,⟨⟨⟨Z164,(R u120 Z2905 120),Z164,Z164⟩,⟨Z909,Z3997,Z909,Z909⟩,(R Z1533 u96 96),Z2304⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u120 Z3298 120),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1041,Z4084,Z1041,Z1041⟩,(R Z1742 u114 114),Z2414⟩,⟨⟨Z575,Z3547,Z575,Z575⟩,(R u57 Z1225 57),(R Z1876 u5 5),Z2594⟩,⟨⟨(R u71 Z721 71),Z3915,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R u120 Z2054 120),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 Z3089 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z4017,Z945,Z945⟩,Z1552,(R u42 Z2336 42)⟩,⟨⟨(R Z473 u106 106),Z3352,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u6 Z1073 6),Z4127,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1771,Z2437⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1920 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z761,Z3937,Z761,Z761⟩,Z1429,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2840 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z824 65),Z3961,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1482 32),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z309 71),Z3200,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z4045,Z986,Z986⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R Z2378 u106 106)⟩,⟨⟨Z513,Z3422,Z513,Z513⟩,⟨(R u7 Z1120 7),Z4160,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1820 u44 44) u164 164),Z2477⟩,⟨⟨(R u6 Z653 6),Z3816,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1365,(R u7 Z1968 7),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2893 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3981,Z876,Z876⟩,Z1506,(R Z2275 u106 106)⟩,⟨⟨(R u1 Z370 1),Z3257,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1008,Z4067,Z1008,Z1008⟩,(R (R Z1687 u105 105) u113 113),Z2396⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3491,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u71 Z1156 71),Z1847,(R u50 Z2545 50)⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1384,(R u71 Z2004 71),Z2713⟩⟩,⟨⟨⟨Z190,(R u120 Z2909 120),Z190,Z190⟩,⟨Z921,Z4003,Z921,Z921⟩,(R u32 Z1537 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u42 Z428 42),(R Z3313 u96 96),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R Z1051 u69 69),Z4089,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2419⟩,⟨⟨Z579,Z3555,Z579,Z579⟩,(R u57 Z1232 57),Z1884,Z2607⟩,⟨⟨(R u71 Z729 71),Z3921,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,(R u57 (R u42 Z2072 42) 57),(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3093 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z954,Z4023,Z954,Z954⟩,Z1573,(R u42 Z2341 42)⟩,⟨⟨Z480,Z3372,Z480,Z480⟩,⟨(R Z1079 u150 150),Z4132,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1775,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,(R u122 Z1313 122),(R u6 Z1925 6),(R Z2645 u123 123)⟩,⟨⟨Z778,Z3941,Z778,Z778⟩,(R Z1449 u157 157),Z2170,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2845,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3967,Z847,Z847⟩,Z1486,Z2256⟩,⟨⟨(R u71 Z313 71),Z3204,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z4049,Z992,Z992⟩,Z1640,Z2383⟩,⟨⟨Z522,Z3430,Z522,Z522⟩,⟨(R u7 Z1127 7),Z4167,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1825 u44 44) u164 164),Z2485⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1976 7),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2897 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z896 u114 114),Z3985,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1516,Z2280⟩,⟨⟨(R u1 Z382 1),(R Z3261 u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z4072,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u42 Z1698 42),Z2404⟩,⟨⟨Z561,Z3501,Z561,Z561⟩,(R u32 Z1174 32),Z1851,(R u50 Z2553 50)⟩,⟨⟨(R u7 Z701 7),Z3905,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1388 32),Z2022,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2927 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z928,Z4009,Z928,Z928⟩,(R u32 Z1541 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u42 Z437 42),Z3320,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R Z1056 u69 69),Z4107,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1752,Z2424⟩,⟨⟨Z596,Z3598,Z596,Z596⟩,Z1269,Z1892,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z739,Z3927,Z739,Z739⟩,Z1417,(R u57 Z2080 57),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3103 u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z970,Z4029,Z970,Z970⟩,Z1579,(R u42 Z2346 42)⟩,⟨⟨Z493,Z3378,Z493,Z493⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,(R u70 Z1941 70),(R u50 Z2650 50)⟩,⟨⟨(R Z791 u96 96),Z3945,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1453 u61 61) u157 157),Z2188,Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2833 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),Z3950,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1468,Z2201⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z977 u148 148),Z4034,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1585 u96 96),Z2359⟩,⟨⟨Z501,Z3386,Z501,Z501⟩,⟨(R u70 Z1102 70),Z4145,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,Z2467⟩,⟨⟨(R u6 Z641 6),Z3754,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1950 70),(R u50 Z2661 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2858,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,Z3974,Z856,Z856⟩,(R u32 Z1492 32),Z2267⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z4057,Z999,Z999⟩,(R u1 Z1653 1),Z2388⟩,⟨⟨Z530,Z3469,Z530,Z530⟩,(R u71 Z1144 71),Z1833,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1377,(R u71 Z1993 71),Z2700⟩⟩,⟨⟨⟨Z161,(R u120 Z2902 120),Z161,Z161⟩,⟨Z903,Z3992,Z903,Z903⟩,(R Z1529 u96 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u65 Z396 65),Z3293,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1035,Z4080,Z1035,Z1035⟩,(R u50 (R u42 Z1707 42) 50),Z2411⟩,⟨⟨Z570,Z3524,Z570,Z570⟩,(R Z1210 u96 96),Z1869,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3910,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1393 32),(R u120 Z2045 120),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z4014,Z937,Z937⟩,Z1547,Z2333⟩,⟨⟨Z453,Z3327,Z453,Z453⟩,⟨(R u6 Z1067 6),Z4123,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1763,Z2433⟩,⟨⟨(R Z605 u5 5),Z3645,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1286,(R u6 Z1912 6),Z2627⟩,⟨⟨(R u32 Z751 32),Z3934,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1426 u96 96),(R u42 Z2126 42),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2837 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z811 1),Z3956,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 Z302 71),(R u122 Z3196 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z4040,Z982,Z982⟩,(R u32 Z1599 32),Z2371⟩,⟨⟨Z507,Z3413,Z507,Z507⟩,⟨(R u7 Z1113 7),Z4156,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,Z2473⟩,⟨⟨(R u6 Z648 6),Z3810,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1353,(R u7 Z1962 7),(R Z2672 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2890 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z866,Z3978,Z866,Z866⟩,(R u32 Z1497 32),(R Z2272 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3245,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z4062,Z1003,Z1003⟩,(R u65 Z1670 65),Z2393⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3475,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u71 Z1152 71),Z1841,(R u57 Z2503 57)⟩,⟨⟨Z686,Z3898,Z686,Z686⟩,(R u32 Z1381 32),(R u71 Z2000 71),Z2706⟩⟩,⟨⟨⟨Z187,(R u120 Z2906 120),Z187,Z187⟩,⟨Z913,Z3998,Z913,Z913⟩,Z1534,Z2306⟩,⟨⟨Z421,(R u120 Z3301 120),Z421,Z421⟩,⟨Z1043,Z4085,Z1043,Z1043⟩,(R (R Z1743 u106 106) u114 114),Z2415⟩,⟨⟨Z576,Z3548,Z576,Z576⟩,(R u57 Z1226 57),Z1880,Z2600⟩,⟨⟨(R u71 Z723 71),Z3916,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,Z2059,Z2753⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3090 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z947,Z4018,Z947,Z947⟩,Z1553,Z2337⟩,⟨⟨Z474,Z3353,Z474,Z474⟩,⟨(R u6 Z1074 6),Z4129,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1772,Z2439⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1921 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z766,Z3938,Z766,Z766⟩,Z1433,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R Z2804 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2841 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z830 65),Z3962,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1483 32),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z310 71),(R u122 Z3201 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z4046,Z988,Z988⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R Z2380 u106 106)⟩,⟨⟨Z516,Z3424,Z516,Z516⟩,⟨(R u7 Z1122 7),Z4161,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1821 u44 44) u164 164),Z2482⟩,⟨⟨(R Z656 u142 142),Z3817,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1369 u89 89),(R u7 Z1971 7),Z2681⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2894 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3982,Z882,Z882⟩,Z1512,Z2276⟩,⟨⟨(R u1 Z373 1),(R (R Z3258 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1013,Z4068,Z1013,Z1013⟩,Z1693,Z2398⟩,⟨⟨Z557,Z3495,Z557,Z557⟩,Z1158,Z1848,(R u50 Z2547 50)⟩,⟨⟨(R u7 Z695 7),Z3902,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1385,Z2005,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2910 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z924,Z4004,Z924,Z924⟩,(R u32 Z1538 32),(R Z2324 u105 105)⟩,⟨⟨(R u42 Z431 42),Z3317,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R Z1053 u69 69),Z4103,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1748,Z2420⟩,⟨⟨Z580,Z3557,Z580,Z580⟩,(R u57 Z1234 57),Z1886,Z2610⟩,⟨⟨(R u71 Z730 71),Z3922,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1411,(R u57 (R u42 Z2074 42) 57),Z2761⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3094 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z957,Z4024,Z957,Z957⟩,Z1575,(R u42 Z2342 42)⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,(R u122 Z1314 122),(R u70 Z1935 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z786 u96 96),Z3942,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1450 u61 61) u157 157),Z2181,Z2819⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2846,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z849 50),Z3968,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1487,Z2257⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3208 u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z993,Z4051,Z993,Z993⟩,(R u1 Z1644 1),Z2384⟩,⟨⟨Z526,Z3441,Z526,Z526⟩,(R u7 Z1129 7),Z1828,Z2486⟩,⟨⟨(R u70 Z668 70),Z3824,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1373 u123 123),(R u7 Z1977 7),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2898 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z897 u114 114),Z3986,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1517,Z2283⟩,⟨⟨(R u1 Z383 1),(R Z3262 u123 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1027 u5 5),Z4074,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1699 50),Z2406⟩,⟨⟨Z563,Z3505,Z563,Z563⟩,(R Z1186 u56 56),Z1852,(R u50 Z2554 50)⟩,⟨⟨(R u7 Z703 7),Z3906,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1389,(R Z2034 u56 56),Z2729⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2928 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z929,Z4010,Z929,Z929⟩,(R u32 Z1543 32),Z2329⟩,⟨⟨(R u42 Z440 42),Z3321,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1057,Z4108,Z1057,Z1057⟩,Z1754,Z2425⟩,⟨⟨Z599,Z3602,Z599,Z599⟩,Z1274,Z1895,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u32 Z742 32),Z3928,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1421,(R u57 Z2081 57),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z972 u148 148),Z4030,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1581 u96 96),(R u42 Z2348 42)⟩,⟨⟨Z495,Z3380,Z495,Z495⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,Z2462⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1333,(R u70 Z1944 70),(R u50 Z2651 50)⟩,⟨⟨Z792,Z3946,Z792,Z792⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2834 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z804 1),Z3951,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1476 u89 89) u125 125),Z2203⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z4036,Z978,Z978⟩,(R u32 Z1589 32),Z2363⟩,⟨⟨Z503,Z3388,Z503,Z503⟩,⟨(R u70 Z1103 70),Z4146,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1796,Z2468⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1951 70),(R u50 Z2662 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2886 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u50 Z858 50),Z3975,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u32 Z1493 32),Z2268⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1000,Z4058,Z1000,Z1000⟩,(R u1 Z1655 1),Z2389⟩,⟨⟨Z532,Z3470,Z532,Z532⟩,(R u71 Z1146 71),Z1834,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u70 Z677 70),Z3895,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1378,(R u71 Z1994 71),Z2701⟩⟩,⟨⟨⟨Z162,(R u120 Z2903 120),Z162,Z162⟩,⟨Z905,Z3995,Z905,Z905⟩,(R Z1530 u96 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u65 Z399 65),(R u120 Z3295 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1037,Z4081,Z1037,Z1037⟩,(R u50 (R u42 Z1710 42) 50),Z2412⟩,⟨⟨Z572,Z3545,Z572,Z572⟩,(R u57 Z1220 57),(R Z1874 u5 5),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1394 32),(R u120 Z2049 120),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z4015,Z939,Z939⟩,Z1549,(R u42 Z2334 42)⟩,⟨⟨Z459,Z3328,Z459,Z459⟩,⟨(R u6 Z1069 6),Z4124,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1768,Z2434⟩,⟨⟨Z607,Z3647,Z607,Z607⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1915 6),Z2630⟩,⟨⟨(R u32 Z755 32),Z3935,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1427 u96 96),(R u42 Z2135 42),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2838 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z814 u145 145),Z3959,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 Z303 71),(R u122 Z3197 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z983,Z4042,Z983,Z983⟩,(R u32 Z1601 32),(R Z2376 u106 106)⟩,⟨⟨Z510,Z3415,Z510,Z510⟩,⟨(R u7 Z1116 7),Z4157,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,Z2474⟩,⟨⟨(R u6 Z650 6),Z3811,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1354,(R u7 Z1965 7),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2891 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z872,Z3979,Z872,Z872⟩,Z1499,(R Z2273 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3246,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1004,Z4063,Z1004,Z1004⟩,(R u65 Z1673 65),Z2394⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3488,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u71 Z1153 71),Z1842,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z688 7),Z3899,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1382 32),(R u71 Z2002 71),Z2707⟩⟩,⟨⟨⟨Z188,(R u120 Z2907 120),Z188,Z188⟩,⟨Z916,Z3999,Z916,Z916⟩,(R u32 Z1535 32),Z2311⟩,⟨⟨Z424,(R u120 Z3304 120),Z424,Z424⟩,⟨Z1045,Z4087,Z1045,Z1045⟩,(R (R Z1744 u106 106) u114 114),Z2416⟩,⟨⟨Z577,Z3550,Z577,Z577⟩,(R u57 Z1229 57),Z1881,Z2601⟩,⟨⟨(R u71 Z726 71),Z3919,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R u57 (R u42 Z2067 42) 57),(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3091 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z4020,Z951,Z951⟩,Z1571,Z2339⟩,⟨⟨Z477,Z3355,Z477,Z477⟩,⟨(R u6 Z1076 6),Z4130,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,Z2444⟩,⟨⟨Z613,Z3665,Z613,Z613⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1923 6),(R Z2643 u113 113)⟩,⟨⟨Z769,Z3939,Z769,Z769⟩,Z1434,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3963,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1484 32),Z2254⟩,⟨⟨(R u71 Z311 71),(R u122 Z3202 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z4047,Z989,Z989⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R Z2381 u106 106)⟩,⟨⟨Z519,Z3425,Z519,Z519⟩,⟨(R u7 Z1124 7),Z4165,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1823 u44 44) u164 164),Z2483⟩,⟨⟨(R u70 Z661 70),Z3818,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1973 7),Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2895 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z894 u114 114),Z3983,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1513,Z2277⟩,⟨⟨(R u1 Z376 1),(R (R Z3259 u123 123) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1019,Z4069,Z1019,Z1019⟩,(R u42 Z1695 42),Z2399⟩,⟨⟨Z559,Z3498,Z559,Z559⟩,Z1163,Z1849,(R u50 Z2548 50)⟩,⟨⟨(R u7 Z697 7),Z3903,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1386 32),Z2011,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2911 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z4005,Z925,Z925⟩,(R u32 Z1539 32),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z433,Z3318,Z433,Z433⟩,⟨(R Z1054 u69 69),Z4104,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1749,Z2421⟩,⟨⟨Z586,Z3559,Z586,Z586⟩,(R u57 Z1235 57),Z1889,Z2613⟩,⟨⟨(R u71 Z732 71),Z3923,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1415,(R u57 Z2076 57),Z2762⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3095,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z958,Z4026,Z958,Z958⟩,Z1576,Z2343⟩,⟨⟨Z484,Z3375,Z484,Z484⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,(R u122 Z1315 122),(R u70 Z1938 70),Z2647⟩,⟨⟨(R Z789 u96 96),Z3943,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1451 u61 61) u157 157),Z2183,Z2820⟩⟩⟩,⟨⟨⟨⟨Z35,Z2847,Z35,Z35⟩,⟨Z850,Z3969,Z850,Z850⟩,Z1488,Z2258⟩,⟨⟨Z315,Z3211,Z315,Z315⟩,⟨Z994,Z4053,Z994,Z994⟩,(R u1 Z1647 1),Z2385⟩,⟨⟨Z527,Z3443,Z527,Z527⟩,(R u7 Z1130 7),Z1830,Z2487⟩,⟨⟨(R u70 Z670 70),Z3825,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1978 7),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2899 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3987,Z898,Z898⟩,Z1525,Z2289⟩,⟨⟨(R u1 Z385 1),(R (R Z3263 u123 123) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1028 u5 5),Z4075,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u50 (R u42 Z1701 42) 50),Z2408⟩,⟨⟨Z566,Z3517,Z566,Z566⟩,(R u120 Z1193 120),Z1860,(R u50 Z2560 50)⟩,⟨⟨(R u7 Z704 7),Z3907,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1390,(R Z2035 u56 56),Z2736⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z4011,Z931,Z931⟩,(R u32 Z1544 32),(R u42 Z2330 42)⟩,⟨⟨Z442,Z3322,Z442,Z442⟩,⟨(R u6 Z1060 6),Z4110,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1757,Z2427⟩,⟨⟨(R Z601 u5 5),Z3613,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1275,(R Z1900 u69 69),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u32 Z745 32),Z3929,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1422 u96 96),(R u57 Z2083 57),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3178,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z973 u148 148),Z4031,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1582 u96 96),Z2353⟩,⟨⟨Z496,Z3382,Z496,Z496⟩,⟨(R u70 Z1097 70),Z4141,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,Z2463⟩,⟨⟨Z633,Z3750,Z633,Z633⟩,Z1334,(R u70 Z1946 70),Z2655⟩,⟨⟨(R u1 Z795 1),Z3947,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2829 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457643 ok2457643)
