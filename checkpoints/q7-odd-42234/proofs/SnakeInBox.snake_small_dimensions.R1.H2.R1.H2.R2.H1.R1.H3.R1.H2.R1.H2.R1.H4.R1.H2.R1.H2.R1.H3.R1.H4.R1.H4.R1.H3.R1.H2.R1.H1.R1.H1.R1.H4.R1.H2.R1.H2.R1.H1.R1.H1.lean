import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2462810 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (lf 129204361715875) (lf 12027736550504854511682) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 139650460008506) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 14832738507) (lf 140203773485287)) (node (lf 14832607389) (lf 101717107974313) (lf 8120885273) (lf 140203706269886)) (node (lf 125905692598437) (lf 1135011022027194524) (lf 1712289) (lf 3473719))) (node (node (node (lf 630829) (lf 126454038577176) (lf 630829) (lf 630829)) (lf 7315234853) (lf 1646665) (lf 13355938164705535475754)) (node (node (lf 2214797333) (lf 125358687682646) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782372) (lf 7449862223) (lf 1657385143260479568)) (node (lf 10671579287) (lf 33539064487979) (lf 999920078253867210) (lf 3547567)) (node (lf 10847144912193109418018) (lf 105015911309471) (lf 13134568224772871192612) (lf 3342663))) (node (node (node (lf 5570224147) (lf 139649252048936) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 8560226109437932765320) (lf 7315742765)) (node (node (lf 50029859659795) (lf 139653412798566) (lf 50029859659795) (lf 50029859659795)) (lf 1499191) (lf 14027432137) (lf 16980549861)) (node (lf 2617548835) (lf 855787295844221098) (lf 1135028616763637916) (lf 3326223)) (node (lf 1384489) (lf 1441184869865881632) (lf 56631493189671) (lf 3424613))) (node (node (node (lf 99516071190675) (lf 117659958689846) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 129206509461699) (lf 1135037413930598572)) (node (lf 1286173) (lf 31339772813337) (lf 5839151127) (lf 1711436585126035516)) (node (lf 55528088969251) (lf 8389107765) (lf 17114587343) (lf 3227943)) (node (lf 8560118009301034123428) (lf 112713432342723) (lf 66527500755045) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 118211393167559) (lf 136904835899593)) (node (node (lf 100615985488019) (lf 128656283091016) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 14832738501) (lf 140203773485231)) (node (lf 2214846487) (lf 136901614297257) (lf 52233044189211) (lf 17047716088)) (node (lf 1026915284316102818) (lf 4228341791) (lf 6778806339) (lf 3522875))) (node (node (node (lf 1679533) (lf 139648178307096) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 99135754491495030974873608) (lf 131407546245291)) (node (node (lf 101715094462601) (lf 138552827412566) (lf 101715094462601) (lf 101715094462601)) (lf 103915996995749) (lf 13893198023) (lf 1657384043480219696)) (node (lf 14966579351) (lf 11584825526706189451290) (lf 999919527894007962) (lf 3227913)) (node (lf 100617059377319) (lf 140200551833775) (lf 130307766132901) (lf 3244363))) (node (node (node (lf 12013707411) (lf 1474612) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 1663051) (lf 7315693613)) (node (node (lf 87421711769747) (lf 138555109113976) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835849238) (lf 5839151171) (lf 2039929)) (node (lf 2886000675) (lf 855786745484361882) (lf 69825364451407) (lf 3162395)) (node (lf 89464347826477860678565896) (lf 5570617411) (lf 13208364209916567142438) (lf 3424615))) (node (node (node (lf 98966248267922) (lf 128655075131446) (lf 98966248267922) (lf 98966248267922)) (lf 3288703017) (lf 1053955576194228418) (lf 1957999)) (node (lf 6241394717) (lf 8120639543) (lf 12617996332616565440534) (lf 2089087)) (node (lf 55528894308389) (lf 68723570810909) (lf 122610245099679) (lf 3162411)) (node (lf 8560118009301034107016) (lf 112163609419970) (lf 7047274537) (lf 3252619)))) (node (node (node (node (lf 145138219417609) (lf 3539327) (lf 145138219417609) (lf 145138219417609)) (lf 1417261) (lf 127007486173379) (lf 1117020816129425608)) (node (node (lf 819742003801809042) (lf 1753174) (lf 819742003801809042) (lf 819742003801809042)) (lf 12148170915) (lf 1695823) (lf 1144045712696983726)) (node (lf 4228112411) (lf 136901614280857) (lf 122610379350219) (lf 3219847)) (node (lf 1368103) (lf 8523341879) (lf 6913024035) (lf 3440961))) (node (node (node (lf 148439304618014) (lf 109962437656616) (lf 148439304618014) (lf 148439304618014)) (lf 15906250925) (lf 128107132035271) (lf 130857723322538)) (node (node (lf 720660063086346376) (lf 126459138850916) (lf 720660063086346376) (lf 720660063086346376)) (lf 101716973625493) (lf 16040714439) (lf 203416228479026)) (node (lf 2214846489) (lf 105016045559963) (lf 1567303803656044572) (lf 3260685)) (node (lf 127005338427555) (lf 1144019321196298398) (lf 130307497435301) (lf 3342673))) (node (node (node (lf 14161207443) (lf 126455917625396) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 12175328513094859710530) (lf 139104127639781)) (node (lf 120407060603027) (lf 855785096552530086) (lf 14698602707) (lf 136905641238713)) (node (lf 11476967587) (lf 4094124061) (lf 12913148743045081579550) (lf 3277089)) (node (lf 101716168335497) (lf 13624729795) (lf 131407143297191) (lf 3441003))) (node (node (node (lf 30238247673875) (lf 109963645616186) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526761) (lf 7315497035) (lf 7449927759)) (node (lf 10805813403) (lf 3825639449) (lf 122609976533143) (lf 210015244501054)) (node (lf 10773348927599370608674) (lf 139100906021037) (lf 140202699579551) (lf 3375413)) (node (lf 10994520702001000833058) (lf 125358017413317) (lf 7047258185) (lf 3449251)))) (node (node (node (node (lf 13423018121) (lf 102264782405656) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 1035941177416278210) (lf 1117020815994978472)) (node (node (lf 963870386419851410) (lf 1917034) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282388627) (lf 7449747535) (lf 7449976937)) (node (lf 6375858207) (lf 1116994424628641944) (lf 122610245066955) (lf 3350935)) (node (lf 56628540137507) (lf 69823216705583) (lf 59930162520101) (lf 3195205))) (node (node (node (lf 13825851550) (lf 126455112319016) (lf 13825851550) (lf 13825851550)) (lf 8707709976289488486564) (lf 128106595131529) (lf 1941613)) (node (node (lf 828750302635262088) (lf 139653278580836) (lf 828750302635262088) (lf 828750302635262088)) (lf 9002857885867424759956) (lf 5436448841) (lf 16376283314)) (node (lf 10805829785) (lf 105015911276715) (lf 139103053766861) (lf 3211535)) (node (lf 1035923583082487970) (lf 1441185969646010416) (lf 1099005867796758692) (lf 3318163))) (node (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 120410282221763) (lf 139104127639725)) (node (lf 120409073901723) (lf 855784546461073558) (lf 14698569875) (lf 68726792364093)) (node (lf 12013887651) (lf 68723570860085) (lf 14967070879) (lf 3227941)) (node (lf 128105521160357) (lf 1613893) (lf 1071984270166769830) (lf 3375473))) (node (node (node (lf 47832447049751) (lf 126456320278586) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 6241755205) (lf 69826438324327)) (node (lf 10805813397) (lf 3825541145) (lf 122060220711062) (lf 17114718431)) (node (lf 99517413499043) (lf 851282596235411612) (lf 1826977) (lf 3522869)) (node (lf 102815948431523) (lf 56630687899719) (lf 8121032745) (lf 3219847))))) (node (node (node (node (node (lf 548899) (lf 3473789) (lf 548899) (lf 548899)) (lf 129205167055019) (lf 113812943986883) (lf 136904835915977)) (node (node (lf 100615985504407) (lf 1638472) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 15906480331) (lf 131407411994831)) (node (lf 8117414157133615939732) (lf 101717107974297) (lf 8120770585) (lf 2089213)) (node (lf 125906229469349) (lf 1564735) (lf 122060556337312) (lf 3359035))) (node (node (node (lf 147339658756124) (lf 128653061865496) (lf 147339658756124) (lf 147339658756124)) (lf 7315365933) (lf 44535120453701) (lf 13355938164705535279146)) (node (node (lf 88520954929301) (lf 126458199326806) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782356) (lf 14027448523) (lf 1657385143260479536)) (node (lf 12819095707) (lf 34638576115755) (lf 999920078253867162) (lf 3383707)) (node (lf 96218610196643) (lf 140200551866551) (lf 13134568226422339960868) (lf 3457353))) (node (node (node (lf 5570256915) (lf 100067638165556) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 1044945627757707400) (lf 68726792478821)) (node (node (lf 50031738707987) (lf 136355146301546) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947558) (lf 114912791199944) (lf 16980549813)) (node (lf 2885984291) (lf 855787295844221082) (lf 1826911) (lf 3227925)) (node (lf 26940786663461) (lf 4765294659) (lf 13208364209916567371846) (lf 3457381))) (node (node (node (lf 99516339626131) (lf 119858981978166) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 129207314800843) (lf 1067481769849749676)) (node (lf 1946378261) (lf 66524279136309) (lf 6376054855) (lf 16980484317)) (node (lf 55528894275619) (lf 8389107757) (lf 17114587295) (lf 3309863)) (node (lf 8560081976655523119240) (lf 125907571876035) (lf 57731273498665) (lf 3359091)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 127007486189767) (lf 136904835899561)) (node (node (lf 118208171532435) (lf 136352864600136) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 15906480325) (lf 140203773452495)) (node (lf 4228128799) (lf 136901614297241) (lf 51133398278171) (lf 3162371)) (node (lf 1026919682362613922) (lf 8523341883) (lf 6778806307) (lf 3350935))) (node (node (node (lf 13691617436) (lf 98967321215016) (lf 13691617436) (lf 13691617436)) (lf 15906218155) (lf 114912455614661) (lf 130307900137643)) (node (node (lf 88520954912905) (lf 139652339056726) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447589) (lf 14966972619) (lf 811091)) (node (lf 14966841503) (lf 11584834533905444192282) (lf 1810525) (lf 3178765)) (node (lf 127005338443943) (lf 140200551833759) (lf 134705812644037) (lf 3342667))) (node (node (node (lf 14161191059) (lf 117659824472116) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 58829979639883) (lf 8389501005)) (node (node (lf 102815008792731) (lf 139654620758136) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091751) (lf 5839151123) (lf 206716307046456)) (node (lf 3422871587) (lf 1548349) (lf 69825364451359) (lf 3277083)) (node (lf 101716168335525) (lf 13356277955) (lf 131407277777095) (lf 3457383))) (node (node (node (lf 98966516703378) (lf 136351656640566) (lf 98966516703378) (lf 98966516703378)) (lf 3288703017) (lf 1053962173398221003) (lf 7449960551)) (node (lf 4093878293) (lf 66524279136297) (lf 122609976631495) (lf 69826438225983)) (node (lf 55528894341157) (lf 103916399665325) (lf 140202699612367) (lf 3195179)) (node (lf 1400875) (lf 1026932878649893058) (lf 66527500754985) (lf 3375481)))) (node (node (node (node (lf 145140366901257) (lf 92369177608216) (lf 145140366901257) (lf 145140366901257)) (lf 3020251173) (lf 127008023044291) (lf 1117020816129425576)) (node (node (lf 963857191877664914) (lf 1785946) (lf 963857191877664914) (lf 963857191877664914)) (lf 12148170899) (lf 5436465227) (lf 1076488969238724782)) (node (lf 6375596059) (lf 136901614182553) (lf 121510733439179) (lf 3227907)) (node (lf 56627600613411) (lf 8523341871) (lf 7181459523) (lf 3473729))) (node (node (node (lf 1433759) (lf 1376296) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 114912455614601) (lf 1071986469458493610)) (node (node (lf 828750302635278484) (lf 128658162139236) (lf 828750302635278484) (lf 828750302635278484)) (lf 103915996881045) (lf 16040845519) (lf 2007251)) (node (lf 2214830105) (lf 103916399648939) (lf 14832853197) (lf 3293453)) (node (lf 127005875298467) (lf 1144019321196232862) (lf 1099008067021611204) (lf 3424599))) (node (node (node (lf 12013756563) (lf 128654940913716) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 113813212455107) (lf 130307900350669)) (node (lf 120409073885339) (lf 855785096552530070) (lf 14430134467) (lf 16712016057)) (node (lf 12013838499) (lf 8389107771) (lf 14967070935) (lf 3293473)) (node (lf 128105521160359) (lf 14161600707) (lf 130857454854342) (lf 3457387))) (node (node (node (lf 30238650343447) (lf 1523770) (lf 30238650343447) (lf 30238650343447)) (lf 11879694508) (lf 5436448837) (lf 7449927727)) (node (lf 10537361557) (lf 8120639541) (lf 122060220809414) (lf 1720444884026638398)) (node (lf 95119098552483) (lf 139100906021021) (lf 9371950412022486253726) (lf 3391797)) (node (lf 10994736874783114616866) (lf 1630279) (lf 7047258153) (lf 3473785)))) (node (node (node (node (lf 13423149193) (lf 1245208) (lf 13423149193) (lf 13423149193)) (lf 4094042157) (lf 1035945575462789314) (lf 1925227)) (node (node (lf 1253401) (lf 2031736) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 5302214727) (lf 7449976913)) (node (lf 10805829787) (lf 1116994424494424216) (lf 122610245066907) (lf 3416479)) (node (lf 56628540203047) (lf 69823216672815) (lf 13134568226422340206660) (lf 3162439))) (node (node (node (lf 1543675923) (lf 128654135607336) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 128107132035209) (lf 7315742821)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (lf 9002839869819446395028) (lf 1513254010252525640) (lf 16980582645)) (node (lf 10805813401) (lf 105015911276699) (lf 139103053766813) (lf 3244303)) (node (lf 1035927981128999074) (lf 1441185969646010400) (lf 1099008066820014244) (lf 3342687))) (node (node (node (lf 29138736029715) (lf 102266795671606) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 129206375243971) (lf 139104127590605)) (node (lf 120409073868947) (lf 1515577) (lf 981902380672499858) (lf 208915598770268)) (node (lf 801734203301724323) (lf 68723570860077) (lf 14967038159) (lf 3309861)) (node (lf 128104447385737) (lf 55530236715075) (lf 130857387475110) (lf 3408241))) (node (node (node (lf 10256777031044749778962) (lf 128655343566906) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691421747) (lf 7315628109) (lf 61030076833839)) (node (lf 12684894365) (lf 8120639529) (lf 999917328870719638) (lf 17114718399)) (node (lf 125905692565667) (lf 1135011022429913260) (lf 1810641) (lf 3359031)) (node (lf 129204227498147) (lf 56630687883331) (lf 7047028777) (lf 3375485))))) (node (node (node (node (node (lf 141841429446674) (lf 3539325) (lf 141841429446674) (lf 141841429446674)) (lf 129205167022243) (lf 118210990497987) (lf 136904835915945)) (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 14027432133) (lf 131407411994799)) (node (lf 1302559) (lf 136901614297269) (lf 1794139) (lf 2089209)) (node (lf 125906229502117) (lf 4228341815) (lf 6913040483) (lf 3391803))) (node (node (node (lf 1417373) (lf 136349643374616) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 5436416071) (lf 13355938164155175485482)) (node (node (lf 101715094462613) (lf 128657222615126) (lf 101715094462613) (lf 101715094462613)) (lf 11363446580124630417428) (lf 14027448519) (lf 1657385143260282928)) (node (lf 14966579355) (lf 11584834534455804051498) (lf 999920078253801626) (lf 3178761)) (node (lf 100616656707747) (lf 140200551866543) (lf 134706081112293) (lf 3162443))) (node (node (node (lf 10134659219) (lf 102266661453876) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 1044949476249747592) (lf 8389501029)) (node (node (lf 10404224882845128286226) (lf 138554169589866) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947542) (lf 1728595) (lf 16443547829)) (node (lf 3422855203) (lf 855787295844155546) (lf 69825364451415) (lf 3277077)) (node (lf 89464347826477860678582308) (lf 5033730115) (lf 13208364209916567371814) (lf 3359079))) (node (node (node (lf 99516339658901) (lf 125356540198966) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 129207314768067) (lf 1135037413930401964)) (node (lf 6241361947) (lf 3825655849) (lf 52232641470535) (lf 16980484285)) (node (lf 29140078370853) (lf 8389107741) (lf 122610245099727) (lf 3424553)) (node (lf 8560118005452542083208) (lf 125907840311491) (lf 8121032807) (lf 3391859)))) (node (node (node (node (lf 13020446866) (lf 3441023) (lf 13020446866) (lf 13020446866)) (lf 1053944578930204834) (lf 127008023060679) (lf 128108474212521)) (node (node (lf 118209782145171) (lf 138551887888456) (lf 118209782145171) (lf 118209782145171)) (lf 12282405043) (lf 15906611405) (lf 140203773452463)) (node (lf 6375612447) (lf 101716973658265) (lf 12765570287955625000986) (lf 3187075)) (node (lf 1026919682631049378) (lf 4228309039) (lf 7181492323) (lf 3375425))) (node (node (node (lf 385055) (lf 100066832859176) (lf 385055) (lf 385055)) (lf 11879686309) (lf 128106595147973) (lf 131407411765419)) (node (node (lf 101715631349897) (lf 128657491050586) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447573) (lf 16040714443) (lf 811059)) (node (lf 8191210140627843104918) (lf 105016045559987) (lf 68725718605901) (lf 3195149)) (node (lf 127005875314855) (lf 860289795624386718) (lf 134705812644005) (lf 3178833))) (node (node (node (lf 10403111059) (lf 119858847760436) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 58829979607107) (lf 8389500973)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841239) (lf 6107586627) (lf 16712114409)) (node (lf 6644097059) (lf 4094124085) (lf 69825364418639) (lf 3211553)) (node (lf 128104447402149) (lf 13624713411) (lf 131407277777063) (lf 3359083))) (node (node (node (lf 98966516727957) (lf 138550679928886) (lf 98966516727957) (lf 98966516727957)) (lf 401453) (lf 1679437) (lf 8523735147)) (node (lf 6241361941) (lf 66524279136281) (lf 122609976631447) (lf 210015244632158)) (node (lf 10773132750418941878306) (lf 103916399665309) (lf 140202699612319) (lf 3244331)) (node (lf 58827831877675) (lf 125357748953282) (lf 57731273269289) (lf 3408249)))) (node (node (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 4094009387) (lf 127008023109831) (lf 1049465172316979368)) (node (node (lf 963870386017198226) (lf 1867876) (lf 963870386017198226) (lf 963870386017198226)) (lf 12550856883) (lf 5436465223) (lf 1144045712696787118)) (node (lf 4228112407) (lf 833265998702641304) (lf 121510733439131) (lf 3293443)) (node (lf 56628003282983) (lf 8523341855) (lf 7181459491) (lf 3522881))) (node (node (node (lf 1695903) (lf 117659019165736) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 128106595147913) (lf 129758144315562)) (node (node (lf 828746454143238280) (lf 136354743648356) (lf 828746454143238280) (lf 828746454143238280)) (lf 6936804533563976614036) (lf 8781650092566125297862) (lf 2007219)) (node (lf 1297054836638056472) (lf 103916399648923) (lf 16980353243) (lf 3326221)) (node (lf 127005875364007) (lf 1144019320927797406) (lf 1099008067021611172) (lf 3391835))) (node (node (node (lf 14161240211) (lf 136351522422836) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 120410416455883) (lf 130307900350637)) (node (lf 102815008776339) (lf 828762948696850582) (lf 14430134419) (lf 136905574121656)) (node (lf 11476983971) (lf 33539064504365) (lf 14967070927) (lf 3178789)) (node (lf 128104984289445) (lf 14161633475) (lf 130857454854310) (lf 3162479))) (node (node (node (lf 47832447000599) (lf 117660227125306) (lf 47832447000599) (lf 47832447000599)) (lf 11879694504) (lf 6241787981) (lf 8523735119)) (node (lf 12684861595) (lf 66524279119913) (lf 122060220809366) (lf 1720444884026638398)) (node (lf 99517145063587) (lf 139100905971885) (lf 1827037) (lf 3424565)) (node (lf 102816082665643) (lf 56629748359235) (lf 66527500738601) (lf 3539321)))) (node (node (node (node (lf 368669) (lf 117657945423896) (lf 368669) (lf 368669)) (lf 7315267629) (lf 1035945575865450695) (lf 61030076801067)) (node (node (lf 18143619768341) (lf 2064508) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 6375989323) (lf 7449976881)) (node (lf 10805829783) (lf 1531963) (lf 122610245001371) (lf 3449251)) (node (lf 10846928735012546469922) (lf 69823216672799) (lf 13134568226422340206628) (lf 3211591))) (node (node (node (lf 1812111379) (lf 136350717116456) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 1044949476249747652) (lf 8389501035)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 9002857884217955877012) (lf 14027448525) (lf 16712114405)) (node (lf 88521290514584) (lf 105015911211163) (lf 16980353229) (lf 3260687)) (node (lf 1035927981531660455) (lf 1441185969645944864) (lf 1892455) (lf 3375461))) (node (node (node (lf 1243008891927830546) (lf 109963377180726) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16040452263) (lf 129207314784459) (lf 139104127590573)) (node (lf 837756402579759250) (lf 3825655861) (lf 1761367) (lf 208915598770236)) (node (lf 1351717) (lf 4094074925) (lf 17114587351) (lf 3162407)) (node (lf 128105521225897) (lf 55530505183301) (lf 1908841) (lf 3441009))) (node (node (node (lf 87421443301523) (lf 136351925076026) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 14027432139) (lf 69826438291535)) (node (lf 12684861589) (lf 8120639513) (lf 8120885321) (lf 17114587327)) (node (lf 125906229436579) (lf 1135011022429913244) (lf 14832771233) (lf 3408183)) (node (lf 129205167038635) (lf 56630687948871) (lf 136904835916005) (lf 3391869))))) (node (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 127007083520195) (lf 128108608430249)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 15906513101) (lf 140203773485263)) (node (lf 2214846491) (lf 101717107875993) (lf 52233044189259) (lf 2072825)) (node (lf 810742502202319010) (lf 4228341807) (lf 7181475939) (lf 3440955))) (node (node (node (lf 1679517) (lf 138548666662936) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 44535120437257) (lf 131407546245323)) (node (node (lf 101715631349911) (lf 136353804124246) (lf 101715631349911) (lf 101715631349911)) (lf 11363464594523139899412) (lf 16040730831) (lf 1657385142991847472)) (node (lf 12819095703) (lf 11584834534455804051482) (lf 990912328639266970) (lf 3211529)) (node (lf 127004935774371) (lf 140200551866527) (lf 130307766132933) (lf 3195211))) (node (node (node (lf 10403094675) (lf 109963242962996) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 1044949476249731208) (lf 7315693645)) (node (node (lf 10404368998033204142098) (lf 139653681234026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437233557518980268054) (lf 6107619411) (lf 1135043461982748852)) (node (lf 6644080675) (lf 846779546229620890) (lf 52232909938719) (lf 3227927)) (node (lf 89464347826477860678582280) (lf 5033746499) (lf 13208337187768711561254) (lf 3408231))) (node (node (node (lf 85772108734610) (lf 126456051843126) (lf 85772108734610) (lf 85772108734610)) (lf 401455) (lf 981897982156300482) (lf 1135037413527748780)) (node (lf 4093911069) (lf 3825655833) (lf 52232641470487) (lf 1139544861982818492)) (node (lf 55528357437477) (lf 68723570810925) (lf 140202699612375) (lf 3457321)) (node (lf 8560118009301034123400) (lf 125907840344261) (lf 7047274569) (lf 3424627)))) (node (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 118211393151171) (lf 136904835670185)) (node (node (lf 118209782210711) (lf 139651399532616) (lf 118209782210711) (lf 118209782210711)) (lf 12550840499) (lf 8707854109071898132676) (lf 1144045712696983758)) (node (lf 2080595991) (lf 136901614280873) (lf 12765570287405265141786) (lf 3195139)) (node (lf 1026919682631073957) (lf 4228309023) (lf 6913024067) (lf 3408193))) (node (node (node (lf 647199) (lf 102265856147496) (lf 647199) (lf 647199)) (lf 12685025453) (lf 110514274869385) (lf 130857723322570)) (node (node (lf 6789122479188201341064) (lf 138553095848026) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 134702859493557) (lf 14966972615) (lf 679987)) (node (lf 1318945) (lf 105016045559979) (lf 68725718605853) (lf 3244301)) (node (lf 100617059360931) (lf 1144019321196298414) (lf 128108474179749) (lf 3211601))) (node (node (node (lf 12013723795) (lf 125356405981236) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 12175256455500821782594) (lf 68726792429613)) (node (lf 102814874558611) (lf 105015642742935) (lf 6107586579) (lf 16712114361)) (node (lf 11208532131) (lf 4094124077) (lf 69825364418591) (lf 3244321)) (node (lf 128104984289447) (lf 14161584323) (lf 128108608413863) (lf 3391851))) (node (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 401449) (lf 5167996997) (lf 8523735143)) (node (lf 6241624093) (lf 3825639465) (lf 118211661586583) (lf 210015244632126)) (node (lf 10773348923201055662114) (lf 139100906021045) (lf 140202699579599) (lf 3309867)) (node (lf 58827831894059) (lf 125358017388738) (lf 8121032805) (lf 3424633)))) (node (node (node (node (lf 11275534473) (lf 100065759117336) (lf 11275534473) (lf 11275534473)) (lf 7315234859) (lf 963883583378350274) (lf 1117020816129196200)) (node (node (lf 963870386419859607) (lf 1884262) (lf 963870386419859607) (lf 963870386419859607)) (lf 12282388643) (lf 6376005711) (lf 1144045712428351662)) (node (lf 6375596055) (lf 1116994424628740264) (lf 121510733373595) (lf 3326211)) (node (lf 56628540153895) (lf 69823216705591) (lf 1876069) (lf 3547567))) (node (node (node (lf 1695919) (lf 125355600674856) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 128107132035269) (lf 130857655943338)) (node (node (lf 828750302635278472) (lf 138553766936676) (lf 828750302635278472) (lf 828750302635278472)) (lf 9002857885867424759972) (lf 1712209) (lf 1728691)) (node (lf 10805829789) (lf 103916399583387) (lf 14832853149) (lf 3162383)) (node (lf 819750800968704162) (lf 4228358193) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 129206509478091) (lf 139104127639757)) (node (lf 120407194820755) (lf 855785096552431766) (lf 14698569923) (lf 2072701)) (node (lf 12013854883) (lf 33539064504349) (lf 17114587355) (lf 3195173)) (node (lf 101716168319113) (lf 945866985711370435) (lf 127558852591782) (lf 3285391))) (node (node (node (lf 47832446984211) (lf 125356808634426) (lf 47832446984211) (lf 47832446984211)) (lf 11879678120) (lf 7315529805) (lf 8523735087)) (node (lf 14832345243) (lf 66524279119897) (lf 118211594469526) (lf 1720444884026638398)) (node (lf 125905424130211) (lf 139100905971869) (lf 1827025) (lf 3473717)) (node (lf 129204361732267) (lf 56630151028807) (lf 8121032777) (lf 3187075)))) (node (node (node (node (lf 630813) (lf 125354526933016) (lf 630813) (lf 630813)) (lf 4094009381) (lf 1035945575865442498) (lf 13355938164705535475786)) (node (node (lf 2214797335) (lf 2080894) (lf 2214797335) (lf 2214797335)) (lf 1482805) (lf 6375989319) (lf 7449944113)) (node (lf 12819112095) (lf 34638710399019) (lf 120410684874907) (lf 3482023)) (node (lf 10847144907794660253730) (lf 105015911309487) (lf 13134550210374361710628) (lf 3227975))) (node (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 936859236700815496) (lf 7315742797)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 9002857885867424645268) (lf 14027448521) (lf 16712114357)) (node (lf 1335331) (lf 102816351084699) (lf 16980353181) (lf 3293455)) (node (lf 1035927981531652258) (lf 1441185969377509408) (lf 61029808365607) (lf 3391845))) (node (node (node (lf 86321931657363) (lf 1490998) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 120410416439491) (lf 1135037413930598604)) (node (lf 981871590655615122) (lf 31339772813353) (lf 5839151175) (lf 208915598639164)) (node (lf 29139809902627) (lf 4094074909) (lf 14967038111) (lf 3211559)) (node (lf 6789194545579406164104) (lf 1459208065542299714) (lf 7047274597) (lf 3457393))) (node (node (node (lf 100615582834835) (lf 138550948364346) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 13758980293) (lf 110621361574202983892762670)) (node (lf 14832345237) (lf 66524279021593) (lf 5839069209) (lf 140203773386943)) (node (lf 99517413531813) (lf 1135011022429847708) (lf 1810593) (lf 3424567)) (node (lf 102816082649251) (lf 12027664488512367419458) (lf 128108608659657) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2462810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fa3e2ca2d0f892a96263889295471a8c550c6dd12d21f6a54fc3e70b6519861a4834101ea244a32fc65f0052198254ec0550d711e6e3fb879a953716742d1858907bd2a660d682d08f931fc43e485c4952f17cc4ff4a9585060e5c1934a9383660b621d8c027004a198a1d7c3b100660eba548c54f0de12a3e2e48a8d8f921fc440686ee951709bc1c583b895130e8449c4a87924a0a8229ec53d0a7e00aa542c02700520de2541c12b07652a0615d82b701fa019a53fc35310f529f6172828314f70e1416147e58fca1ac253cc1770b6929ae0cb8a6b0b8529de13e827b10b51dde0b48777143929d609384fa94e7148c29283d508d129c62c2858711751cde3fb87368eef1ddc1504a6f879a11a23eac7f70fa929b613e82a094d71e041614a6984f62472533c6430db5299613786a894c7177c2cd4a61852a1ae23e0c7f10f81297e14686b894bb163433c8a1294b720043bf82c493e7002402689f294b3014c06e4a57851a1b1435c47ef8fde1fc440689ba94ab255c3764a4394861bc2529ca0b0dd929460d385d4949f25d4526c96b0d95292e33486ee94930a3c35c4a478bfa1752522c6ef1487255c3654a41882613ca3efc7e10fbd28fe1c586ee947b18ec51e44db800e002c26d4a3d8b0e167251dc6010b6528e635682c2946f0b1403c82c28e771cec0184a358c7a1b6a519c00901b627ca3e6c7cd0c4128c61ac86de8e1b2374322870c945f25043fd4779900a1de41504807900e28b640487d894571a5c3174a29851e0d0a513c9b50dbd289638686ca9447021c18580b6944319ac2c685c2943f09ec1504a1d82d224fa50dc1690b3d28660e186a2942f18e42cd4a15881a180c2224a13832e171238dc1970d62171438d87e494230e444d98a0f85862836406877f8fe21dfa505c80d14131fc43e44a07832e281613781c694070f64500c3f3087d27fe13786a293fb19b437649fb89b203724fcc9270b3927de0d985da93eb06cc2eb49f388d214a23cac3bb0e431c843ca49f18cf2170a4f7c283058923a647487c093db19e42e249eb87ba166a4f4c5430a41279e03a89e5870a0b124f1c6430db927861c882c893bf161c31d85ef0b351c3e3fc870e8e5b1cb401849dd80ea0b1a4edc27b058911c6312862108e2113a4ecc6791375275e179827d069a0a82475c1ad05b11cae39580228e1b23ac3f7470b8e1a1c2a4eac3610dbd1bce1c586f28f4b1fdc3d2437d879a11fc1f7437b86fa00941bd47238dbe1fec391880711fd274e027809093a306b40f349cf8362175a4e6c48907d1272e24483ee9393272441885f3110927262fd85f1106d245e29d8916938f102c2e949c5834a0b523d1c7e10f45270e2ad89c1881213e24dfc1b305a926f62bc80b693770e4437749b9832217524dbc6db136b25543fd49b387221bc23d9c7f10f6526c618886bf0da926be25e848e931f0fe42e147bb892e263a3a0c7bb0e3300c438c8740935b0d64193498d89a226324d5c67d0dd926a618286d4934f036c1a447658fe21d924d2c9550f79268e4748774934319bc4cfc5850b8526762c2866f1337177c2e24999835a17524cbc29507460d0a4cac40d0ba5264e12d803893231dcc3c7498f89321bb23b9c7ff0ee526362a984f48f7f1ffc3df498b91c219bc4ac4989881a13e23bdc77b10121e3238ec71d0fdd1d263fb8748930f183c4ad498582560ed24c1c6f109421bba4c0c26f039125fe32285df127d25f633a86ec8ecf0dbc1a1471f8ece0ee438f879292f71b140c1860d0b6925e63f987cb0b8925de146830505a525d61a986de92e71c7c3b349718aa6148a4b7c65d005525b636f896b8fda25a63ff87fc92cf25543b849658abe13d238dc71b0f8d258e2a184f492c319a42ea47798e421de24afc723100e1bba4aec7ed0ffe1dcc152495b8d7e0c3c36a47778f861dda4acc6ef12af1fac4aac809100d254e4a087ea92a31fbc3f887dc929f159c27d494d87ee170a3b0c7e90ec1252e19287838e461e0a4a4c40d0bad1e7e3f4879e928f0fcc2e14925924a1dca4a2c28d060a0b524a1c27d06b20a824a0c8090f8924fe2c2859c927b09ec403880d0e461c743b8878d0efe0a8c1dd809d058924ee2dc85b509160fa249cc4b1125924de34684b1007124d610286369267161c31d862092631afc35c492f8b0e190c30f47cd8ff620243e6492d84be00e2495c4830a4d24a635b83350a45249e3df89258ffe1fb203cc07900ee23ca3c0c7810f971f843e5492382ba16ea490c3a70ae21c0248fc0db0a451f0e38f87c2923b01d4162491b832e0b0a48cc5bb0b66182c0c349178a7200aa48ac3731201244e3188637046e2446241802a8e73101427b472d8e721c4601187110e59243e33585c48e171c2c002490d88ca18d2485c00500461c2c3fb872a92130b0c483c7eb120b20243bd49038bde1672480c6590cae00aa47fc3970ddd23f632288fb86c21b7247cc40d09e523de20188f588be0f5a479c199033623c600280310e1e1fe439c48ef8e7200c2476c05900ad23ae36d88e98e3a2002473c3cd0c5d23960d385d691c7021c27b48e18bca1b2a46fc1ad0bad23762f786ca91b7179442848d991a2234c174818305f620b246bc5e5112d235642e84fd10c1234e16d82b711a30ba41798842919f233c45a85df1179233e2f785e51161) (ReplayFast.packedGroup 6 0xc94193816302d6044c5cd40e3869a09f4406880b10221dd438e873f0e42275c15188dd064a0c9c1dd81430426038c08380a102de04d43a9875a97a71eb425d4bd18abe156c01c4bc993be26944fe415f82be2f2218fc31f0ddd0e661cc8bcf8cee1bba4b7c65b12dd1ec635984f28e4b1c9400940238976008c3d84bcd8c76166a1aac27d05de2d745e6838b06a92f363ff87f517971c841c58bc896bb0bbc1c58bc916ae1bc21aacb5d069a057e3c8878f0f1a1dd439f895506aa29b4193815f06492f261a68b5a96bb0d345ae4ba3852e2e8a1adc35b178f193436e4a19933a191450c893e978b065c59f41938b22064c2e24bb18d8219442ff8bb10c612f0e1e6847f07d52a6e3cc871102ce2a6a1c3c387071223c25ccc23d038d1cc63988134848b1dd4151415f93061bbc0af8113048a23bc3368b98978325a43be4bbf8d7a16d42dd860907d1268e4d18a30977b268c1514bbb92d2258a5dcc26b0c9a1a8a5dbc5dd0da92ed62fe8ab49767180c4ca4b55869a2d525d3cba70a412ec63dc85b4975f13645d6c2990d712eae3b481f28c7f12e431f86a097530a5c35c4ba7824a149a398c7310ea12e960da85da974706bc1684ba18e7e1e3a483c5eb032e1b2c4838b3e86af09f41ab4b9f8bfe265256ec6c10ca21b9a1abc35715b92e7623d8710973723bc5ccc76b03e52e5e32885ba972b07ac3184b9386b61b7410b832496a70a0c5a9494b8cde225a3dbc27d06b228c436e847b129614c407280ed064e0a8c3ba87868a6314c438b87b6929709f44a54b9194da0d545c7c15f1215252e1aa821712961dc230ec61d03e52e362688b62971719bc4284b898cda214a5c3c58b0b121c3a5c2c6bd1696104c49d4b8382aa081a4b1c77d10160b14378806f12c52e061c2886e96ff103427b4b7d882a00e25bdc32716f302ec2914b7781760c9a3a3c71d0f0d01ee1628adf0e8e01ea5bac66d11652dce0fd863096e3003c0e34b6f8caa16ea5b6c1690b452dae2558a6e86ab09f41aa4b698cde23fa5b3c3f30f152d96267871294870e2c17d8a4296c7021c27a4b61899a1e2252aca550d952d7e2dc85b3046a061a5aecb5510792d6e13783b896b3021c169435586aa05941504b578e4220425aac26f05de0ee25a9c39705892d462c68679169f1e2440586ec969b12c420b4b4b8bfa174a5a4c0c312152d1e01f850e8f6b09bc3da47478e8e1cea5a2c78910151ea638987a896870bec179882a96832d0417582f510852d0641582e310592cfe14182c2967b15bc2b8803896770e141a983b8967308143304b3790f60e1419342ed85da20b417f881685db0bb41758812966b21a432188649667096412e815a966306c42ed4b2f806e12ac31b87d7040d2cb6094809693db16344f64b1f963e2cae1c586f096472c8c463864311712ca658d89fd10d12c9e335861e964b049406e4b23918e2c7445c4b2194e2190c2cd4b1f9366216a58ec5870b352c6e1cb86f0963321e44338283072e0c9258bc2910d712c560948092962717cc2fc88b496232c4441682e710252c4617c82e5102d2c3e31e864511651fde43287f710852c2e04682d296130d6432287f713461b724d0c02701b9202631787d70ccd1ee60a887b88fff17e436547f9902a0c2c42147f782d2250a3f8c8650616207a3f4c2bb057208cc0c447e78c061b523f2c38505ca0ee23f1c46507ad1f5e317822b0c6d1ee611381868f6b0a0c1c282e5032e0b0c3bdc77b07711e9e13d8b0a8eef178c3bb478b8bbe2682126c24d1611008e3c58022800b1e2c00240318f7200c238ac7b90e291d4e3dc87528e631f5c39847178fae1c5a389c7e90e251d663f487588e8f1fa43a347438fd21d0a394c7e90e511e5e3fc87a68ed71fe43b547578ff21d5a3b4c7f70ed11d763fb875c8d631fc435847898ffe1f923c2c7ff0f691cfe3ff87848e6b202439a473d8f2e1e22358c7e70d611cd63f186b080631cfc01847318e7a00c2011c73500451cbe39780228e2f1cc401140058e2e001238ac71500091c4e3898004927b0b8449e49198d7a246254ec053153927ce26c89f2946713645194a93852e2a4a561c31315851d9e1478766943b178c50e4b0d8c122ad2564c227159129be23f8a6e96171ab4142816d0b392c261128272960f0a5454c4b0580520e02581c4630a412c06231863495ff10542ed4afd900e1bba57dc4630c5d108e21186a095f32b6c4414af788c61a0c31747e18c162ad23e9c7e10fa52bd600a80b895e716d41f386648eeb1fc43ba4af18a8a224a3e7c7ff0f9d2bbe206843c95db0f9c2db4aeb8ca618bc23f85b28ffb1ff43f64ae9824a0d0a573c4c711212b960fe83408e6f1cdc0184ae384560822570c47f0b750da61b486de95bf092c12482c295bb03b4151473380461ee43994adb89fa224256cc71d0d952b5e35b834295ab18e42dd4ad38c7a1b72550caa10d412b462c288948e1f1c3c0024acf84060d023ccc7f90f312b3631d88989597011c079806a959305440c64ac782ae05541a04ac5900e1a8a561c015016d2b0603a881a957f005422347fd8ffe1ff436e4abd833216442e24abb8cf21bb255cc20506812ade243843e956b1af436a4ab387c616ca558c63d11312abe20284f2955b159c3804aab89a21ae2516c3f314592aa627e8882954f140440d4a2d896e)) (q (ReplayFast.packedGroup 6 0x247a674c17d0579339e2fd8981801e0be44c04ce58d6e135403382bc99c70d8c1dc4ce1892e12843504cdf8cda28fa48ec39112393376232852099b7180446f4cd984de0f0266bc5f913fd335615d80451501334e31c869d0dce0d2c1dc41d385b2074c1694cd181b60d1a667c6430b3933263228cc90b35333606d852699971f6c4b48a3499931f0c40186da968b131c5a28c76809f014402786b8998f02e405b80450131303e2228c0f088d331601887630339330e32983e50c5e12c41eb4cc1851e0a3465fc35310b532f61b7828f068132ee31d861e9973216c4408a5d10f532de4088721077132d616a8c6905a52e8600480668fcb0e1414187e517420c92659c2050c6932ae15d82b701fa32aa658c28f056e32be1b5836d005532b6362829105760adc2da85b901fa122c655c237005532a614d8bcf853a003211ec23d179d256e302895a994f0c3c188801692a309bc3ff89510d45329635e85ba99471364650c4d700192d962468101005513362668b64993f03c406f4c9d8356175211fc6ef130631c411f88ee857f21fc53d886c856b0afc35a82b493bf17542e9840703660032493c8dd124e277a58ac0511629326e13d82dd0585326635b82d105aa049c0494c13888e304c2214069809601a264bc2bb00962a0264ac26d0e59324e08080f706891dde16f8776992315143764c8f88fe119a646c22f04e5322e07a80dc9913089c1034a8785c609ec54386ca97c3125c5f0454f8a9e0e5437a4c8786c21b82642c08f05a5268e4d18942985f1a146174c838242024a640c12101bd31fe2a289fc98fb023c16c4c49837209746244c7b8cf21bba63cc6690c6131de2a286f098eb1484259862e98e71a1c2b5870098e3042c08686f098df0b3c27d4c6d84a209ca635c033012531a612d81b898cf19ac632c26f06c22a8a631c6d305a131861dc86dd18bf25a43c74c5b848e316a62ec14b02820a8262dc23b0771242e01d890a98b31b142dd4c578c8a1b7262ac36f0579314e1d2834098a30d7415082190771313e1018348989b1d640b74c4b893e170a624c2550c61311e1018636988b097c1da4c4384060e941a44c4186c20e4413d82dd101a20443ba877f0e420a8416181c3187f0d841dc4b8f84120d1a0b2c165171d2f1e33686ee977b181436a4429977a1b721cec1b70bb5045e1ce82c5022e1bc21b3c367178d004621485030021113e1e2844e987b15b42904c3b8f961fcc4704c398d9630de39a87ea92f3065c17589790ffd1c6e335858d0e3530d61df80e707712b7e1338adf0d4530ce1a986dc98630e6c56f86ee985f080c3184c2d87220b0a615c5f502d227e64fc86ca98531d540b64c278b12162c3854c2584de19bc5514c2385b61b52610c12f0b05307e13787e4983b0fe45104c1b82d217cc1378bf10f220ee260cc5d50bb6180c20b4c178c1e1b5260ac6550ca600aa609c3d3094a107a608c3fb07fa23c21bac37506ee00aa606c2331819303e1e5841e981b03d41c04c0b868608a41a4477784f60d843bb4c0986a61ed2603c6a112a21b2a602c11b0b05300e120814903e13006514834704ae2b8a5ffc6c5030616d25fec26f0bf21a9a5fdc36105de05a45f84a5b872209ec52d88fa818b17cc322826f1016203c4b487df018a1aa25fcc5f30b0e19b42cd8bf7952e2fd63df87da953712ec54d87ae818b191436e836306ca0d4c36d8bf308ea00bc24984950932125c298872b152e131c3a487dd0fb61ecc3c2850f018a00fc2744bf38dba1b6c1b2836308ea008a5f8c7c10eea16745f5c6ad05412866182894505a201141d080928f330e8c1a044238d66148c2948101090200aa1efc58b04fe1e221dbc6450b0a177c3378a190dde0f7c2e187c7141225a43ee86dd076e1a8a1efc66f14321bb42ef85850c8a108c24f8beb0fba1f6c3e089690b361b6c1e183df0f3a138c1ff43df88f21e641ef4bed860a0b425f5c66f14321bb424f84230dde2fac08c85df0b0a191435087370f5a2fb42cd87c310061b6c23a84ba97db127c23984ba943319bc2ef85850c8a2034405880f0f8228244b487df127e166c4ce8a190db61b7410f814108f203bc399875b11f605b2211c66f0bbe16143228bed0dda203440787c10fbe108c2cd4bed8cde177c3228bed17df10943504bed8cde177c2c286450fba1f6c3ec87c112d2255449f859b0db61b74377821f07ba03bc5f5871117c52fae33785df0c8a091c11e899d0f8a1a8a5f4c56f17cf1a2c3804be5824202425f1c49f17c304644774bdf858a091c163405b80b60a04151490f8b1a243a5eec5a90b5e123a5edc5f50d952f660718832924b24941514bd78286084c0f94bcb8bde20da5aec5531719051e0a3816e81c7038c39ecb5d07160bbc39e47b781ca14c239ec73d1796201239ec73d0f6d2f5635e88948e7b152c2a4835904fa28c41ad85090a5a14bc19387110e7a23bc4088398976319143504b9b8e7a2012061c0c3017e0172071c0e302be1c1c41f415f84fa2d741c5834d05de057a1f5c42d07960faa3a3c5f30e8d28f63a085508ea70f4425484168e8f05a451e43558dda27f433788ba81c709f41aa883f107a2d0c1c5834d01c61bc41cc86ef130619a4336866f107620e43a988370ca22ec4318883103d617dc19287470d951d4e1a6827d11ba1fb43b9873f13ae) (ReplayFast.packedGroup 6 0x1c046c68e31152638cc6f8800c9c8b0ea41d586fb1c222df40068e37059e176a721c3591a422e6e5cd83269c8306a416c4e3f875238f61d580389c7706a416b48df8c0e101c46f4e35860e38d271cc6071b7d38de01c840f1be102261d5808905b136fe3458dbe9c6b0eac04182d69c67104c0064e31811e37d2717cc7d1b2a37d4711ce23001931f61d58c7c9c5b0d841dd4e2b882a38a61cf83a10071389e5fc85d69c4b18042eb4e238826176a710c63b17ee16726c0c4b31b01387e04684d509f5387634286830071386e3ac872e9c3315c404783ab00662a4c2e88df109f613540064e1788ca081a70ac28d06022a62709c26f154538460d980390d162bfa707c0fb027938363f98d6d8c7a35b2705c5f910712de62958b789c13079c0f2822d04e5381e14683011a99381670280ff00cd38160338e03804e03e46fe4e0186fe009c6ffc0fb020237f626185829bf72a040338df9804a06226fbc96b12e937d6345868d007137ce3628185195616ea6f8cb3d09a613ea6f7c01b016936661d187008eab15646cc42138282090410987549bdb0a4c148800c98b7122c0154b9d8a461484069845d0055242e1b08c5b07720a8462881c30eab067c3aa816e8b7f0e442df858f121508761b087911002203461f83bb11f6275410e823f01d22e726f5c6370fae2e0a6f4c4d9001926461dc899105412b961b88ae49bcf183c6f2c3090da9378e17e82e9102d378664c81a50019242e1b082dd04f61bbc406880b10221dd43bf89690e420b0c16289d511f631441518c5d01da11ec4854ddf82720eac041812c9bbb05dc2dc4a538cf2294c4f64b4d8baa2d342eb4daf870a36ba6edc201007130de2c68c369bb3176c2ea85ff082d36e62c68db89baf06cc0d286169bab17fc4e34dd38dce37461b98dcf86e200aa48ac9350c62245411b84830ccd190e2c389e30c861f326e6c68b0e0212bc2ed4be78ac22f9a6e5c1f90681372616d82bb1681371e6e388370bd622c26e3c5e10bea20e26e2cdc5116e1aec45a4dc58d821af446449098bd6065c48486ca9b870d041a181fd1b83034c0154dbf881617626dec5850bc2166a6ddc2f311c136e613e82f3186f30dc47040bd8e5e02f439d4ccf8b0e333a6dbc3491b6b03d406f4db3860e2d6202dc2f100b536c60c186c517fe16e42458caa9b5f0ba45d586ca9b5b08dc11a82b49b57317c6194da9870a2eaa6d3c9010c61350616a85d71a8217524a7c4ad09a214a44a7852101ee353a6d2c04501212ba60958ae89b47175c2e98da184ba06da6cfc299000e251418280450fd127e62f789f8840f18d43178259040d367612b82069b3712a41e884669ae31acc6b84d9988ba00ac29b80cd0a45365e30285d49293181c4a44d95811a0b626c9c1771665364614d800c9b1f00240494d8d8d1a1c026a7c1211a9d362e07c813c9b1317fc2ea4d878d6a361606983469b07049c27a4d8184be35fe09580389afb10242794d7b90aa0ba442147558eba1d526bcc36304da0ee2370c7f50e421fb44b4836519f21b826bbcbf314c92eae3fa87210fd624143f6873f12d20d4c141897518660d6c59f8327064a11ec072863d0e56316c0a48baa9aeb005421f408b811600326b9c12700ad35c629b85229adf01f40064d6d8fbe1a8a6b5c6b5025204ac1694d69947e26d46194d67834e07926b2c2330681358e6198d61936a2caa6afc6bf1091357642282831085356e24084689ab30b744f247f78fee20b26abc2dd05de20b26aac6b31aa714a429080f701b9354632288769a9f013406e4a638b0a298a6a6c1a905a1352e35a82030cc13526184834902aa06e26a3c3a7069a21fa6a2c25f0d25350e2218445090a0fba6a0c12712712fe612e8038970b023c27a47778c8a1dda38dc5e90e35038e0e080e2964318ec5fc491d85ce2472534c5fd1709186e30d8b2085c30b845344b0b85322c2a348c0f300551a3e34780370d21306e1778c1a9987191455149798bd625e25ecc29f17b1114e2298cc299cb1acc6724a5b85ba296a50cc295143130ae17a8c2a970b2e7c5c24d3f863a2c7a65dc58719752cbe2598b2e93e316344f84c1d8bce307269ec6810bb51e6614a8798970709545c14cfb895233ea644c15119112f960268be49a77110c2528446938f271c01c4c83809a320a69cc86d0d7621aa69bc1870b7534d61858b0c9a670e0c3774d318d8a001c0be8a809a5f0d8450fc2dd143d34b614d86b89a570a541d182d09a530a34043830305a9349e1468a8119aa001c65a4d2586a6307a691c30d057534861ac86dc9a3f0e4464d49618322258268ec3531866317c60f4d1b82a2062268cc6c306de1b9a4a3c947087d345e10286309a2b01dc163494f89a2253a689c1a505a127be1c289ee9a23001c0a78a809a1f09ec1634a278b1605042ce4727944e1bba009c7270025343635f89a89a1716142e24d09831e056a683c30b012534161468bec9a0713445304d0189a213ca67fc6430b0e278c2ce834b02ba0ada67ec14f03112f6e17d8bda951b192439545e3872216142f18197151a171257ec66d15fa2a5a3e4c1970f9133ee1e8841899f303a41dd4cf786c209ec1514cf586161b52679c2e9059132561338c9499e3193413686a299df15742c14ced8b6616ec0ec861699d7135c35c439b8cee0e6c377491f89b2))) (q (q (ReplayFast.packedGroup 6 0xcc419d8543134a1b9c35d8bc89ce70bcc16e886a934b3b341ec85dd134a3ad4301860f1d8926962a185531792176c2ee8ed70c2a269437886bf1ce620340ae8e929daf231c59188ab1182223c3de894118393b56174885e9da71b3435c4a9d81c62a741be8eb107660df401c8ecb8ad633066518520953b0df40718ca30a4e33040198ecb0d762a7464586e69d970df40718ca30a421bf4755c54307b22f22716c0f51a9d33060718cc09b3f011c7554cc186fa328c29385210dfa00cc4d084390a86096c1c183d90bba0ebc38486030c1e29c475d855305821bc4406880b0f8225a45e68e2d1da23b2c6af834b19820c144a28d9f0572024c051804d01263aac05c4bcd916e2f344624ed1961e1b72591cb23119926861f683f100122682767c437090a0fc21bfc02700520dfa766c42d07960fb24d2ca710bba3b2c45b88cd118a1bc431d89a49d972c3c76186f1101a202c3e089690b361b74764c361109d3b0e45c8859164623a447e4d8b911e13f44554d09961e3b0c45b40e39b16002c0718d090b5e3a04763803901b204ac2928a6f08ba08141f486310bfe1a5a763c29b04b63b060ff815a9d030e941d380389a13038c14d8d8b00160e0c1ec85dd07de0df41f68029196610b4740812b1b0200e44c981ff074a0e7c5988ec10c1e3b1468c8d089d8b150c5388e6f1d7e1bc440687c10b362c3c761c63b11893b060958039074a3b026f1cde30d953b066598eb58a862f22754c2db056d3a06659829b07061774740852501b20cf401c899304be0e941cf815b16620574384860f1cde29c475f859f1d6a1ef44628ea9117d3afe41b88b11166219475ccc7b1416297275ac3b710723ace59088ba9cdf210446688c1118e21bc59181970f7a250448740e39b163acc21b85dd1d6a16bc2ff860d0c12038c5378eaf1cde00e2757c25f04ae18c2071c3831d5e3ae42a1812b0072264c12b815b04f20a4414b85571d7e1bc4406871d1d1e20f443e80e310a93afe42088cb10b20bd442088c1119624244374eb98a4a033401c899304ae056c35b85209d6b362c759842d00160f641f7837d1d62009c75780070072037412f85250c5e3ad45988eb89d7b0d4c5694ebb9082233445c88c11102231c137866b06a6330a75cc15d0706177453888950a86167c3de89550de2227a75bc63d1ac53ad600380dd0dfa1492759c00b07da0fa42d7802708fe3abe7578eb18256048c2924eaf800e00e44c980dd04ae149c35b815a9d5b0ea401c4eab81e60372754c95518f53a7e07885829d2b09f44d64e2d961e34844178b6d10ed36e6428884b10a630744234d8b9c5a00dc01a800b0bba3a542d585af1d3e115423184a309562efc1f485ff0c1a0ecc2c18703075a0a5c35c84c51d52362c44c88731136225c6dc88489b170adc15e83031b153aa61a58899112e20cc44e826f0cd618f455140f9816a02dc07c806a9d4f16342e24ea59132163444b4ea39192231441f886d117e19ac2c689789d4321d427f88189d3f38b42aa80350016001c74d85249d3b10b42794e9b81ba009c07883e91d3310dc2c14e959c5a00d41be800700160fbc01380dd1d293a5e2b585249d2b15542924e9394e21f04504859f1d2322cc45088b1110a0fe44f84e8f96821b2a73ec6ef116619e44584e73861e0ada3bbc8411172230442c877710dd38b67398e2d0c12155473e4e8b9d1622aa746c88d115213fc4134e8b911e13fc4144e89837a056a716ce731c5a002c1f7837d07da121421686030aaa3a12538ca71116616344584e87876e213a742ccb30d1e12d273ece850b5e38b414d800b07d239f423f8cb30a4a1a3c19e85cd02b53a162d5829b155526964d2859a9ce71554716800b1ce61c22741c5550a4139e615b82bd061a019a5e4c895113e22645e4889a9c5b0a6c01b800b074615ac7398e2d1cf218242d785fd0c1606f40ad83e9067a11fc2924e739d0211546e88e729d03148429286b306621b9a716ce2d1cf139fe425885509fa211a716c5af0b5615ac1d1829b006e0e0c2ee86fb0d7213142688e7d085a10dc2ff860d07ce160c25a81bd025e118c0ad832f03f200ac07c813b057a39fc71688c910da22fc41f82f304f62422716ce2d10d622f4461883d04f61c6a716cb430d961fd43908e2c9cff2054425850110a939f62d7829b00160fa423f84850a4a12d419e841b1cf7173c0ad4e759cea215273cc56b00161bec1be83ef07da121421684b49cef231445b82f3124d39d64218853109e0ba44934e738dce16ac1f74e718d660fbc3048dd30e1139be2ac811f0b0539b624283e89cd7034c07e834692e313444b84d85995e3612734c12702420d22733c121009a0262732c0b90fc2006a731c5e11a16254c3654cdd89ae3372730c6210f9e1f1a72fc1950cf6171262ac6c3051e31526b3c1751acd39762f782f3149a23f272dc6810e0139663628e579bda1ae272ac1a71c49394e2e985db0c0206da728c6011c9f05dc49d4e4d89e613d420a808500712d2630085d4817f02fc5a44e4b85f62d6a724c07f0635391e1d585630e01391631e8c648e8f1d1c31d8bf69be337c4711c5710ade1bf437c80390ae215bc72281b51c8e0a5c7114e47836a0b6471784f11661391614c8039036a36526f8cdf11c3e39141d483ab16f9391670f82990e0217446ca4df19c8a) (ReplayFast.packedGroup 6 0x12d273ece6f1a1229c473e8bcd0f8e3bba5c7ca6106e20ed47a08f371da529ae1c189170056034c0808529171e3b1219ec4d700160e9479e82750a5203dc19e8331067600ac11c86b90d7e062a455c0e309120ce479f85af177d223e460888f10de22ac46388410b1a0fe4335827b14d53cfe4e580e29e6f0a3c79b433986723cfc2d785ab0dfe135c78c8f13079a038c244832d8a6e00ac35c833b065a14a476b8f4184ae094411c4b8f873e0a545c74f3f8dfe0ce479f8f19879a135c31a8eaf11ce0cf4294812b1e313cfe07185350dfe0ce426b8f1301c6122476783cb079a0f642ba853700563cfc3844f11916a230c2c38f109e7f135c294833b06620cf42ee83a5007212d4334868b0d72184c53886c702fe08e41318d09112a166c3df87db0d453cf61d2856b00713cee0fe86349e2704ac7894f3999521ae279bc29b03153cd6461888b117a229c4648a35145e3072799c5671a013c761478f1c8673038c19c8ef29e633abc0fe8f158c6218d423186969d73232c461883d117a3ae44354d7f8c7a21a25e2c969085b2754796433981c6272c4e6860d086e10b42d785ab0dfe0e9413a83a70912155c29b802b06721ae428986fb096a00e2590c1f900192c06461883d117a215438dc63d18cd0ce619c832d04711bfe0718489164216bc38d8eaf16022efc37f4b01801635fc4d246ff81c61bfc77945118a2218bc25986968dff1c6c59085af01c6122437f89a5177e2c0237fc5110dfe18ba580c71b164216ac07184890a5617744d285370a6a00ac4e684390bfe183458084d90a2618d40fd800c960300ac1c18e5716023c54093811f062e02dc5888907178a20044398a3110913c5675783ac96033abc1d58b011e2a1ae24d2c4d7134924261758908934b002423289a48e371c6c2ba80e29e5f14dc0154f019e5e3c0436d471b81c61c6c00484d7079a2692794c8991e52227a797ca311e5b28d44294f2b857a0adc18180669e5331ec44b4f2786023b9a792c8c5111a22a460e88be8e372c842d785ab01c612242ee89cd177e10b421b85ff0c1a1c6c779c5350e113a8e0ad800c9b9321cc44f8bd910911c6e29a871a91b30c0c15b471b89122efc29583830a6e1c6c7928ef30d6e372475188d906a621f246ccea31b920d2c53f88d9178a200451a4ef39e26367c77985289e4b14ac1c18f250d6e1364035806706060adc1a58dc9913a1b7c40287211136392c419471b891214dc015852b07063c9c7518f2b098a1adc38d8dc91e520d2c15e8eb68e3721f4461883d117a21ac141871a9e573c4c75183ad1e260e0c01b825704a229bc11c852906960dec06e80531e520b6c15d4f298dbe2f144004f279e4a144c71f86fb09693c9678d86b89d6f21241ac887296432c840718f250a223adc09589cb00162cbc01c4f259e4a038a580c1fb160200e2664c58519913c961be89cb0012135c4d2490790fe21b445f88c9120e20fa791c97510ed2f163bf871d0d9621f441e88bd178a21aa78dc2971e2b0a640064bcd9a122f324d2c9a50a513c4e01a812314de14a2788c8b519922322590c0e30a6a2c82759c8391d6622c2590c3d901c612241be89cb07e23c4429585dd1e26183c3018b209e273c443844b219e2622dc46288cd164220fa789cd09070639f653886db10021fec3e089551646166c73e4f118012269426b86fd0a512f363df89690db62f324d2c0f702460372071c9a51e2a3abc78980e31e2204ac2558f1b1e430f8c0064f1b9e2204ac4d28eaf19823c6a78fc91f00193c7665782bc905322ac28088289e2f0ba43654f159e262694071837d1d62333478a8f171e3718bc78cc4b300713c5e12f88e700193c56292833d0c693c4e4d28eaf01c63c446bfcb2f1afd3c464d28eaf01c63374787800d1607136458180389e1f048c00684d90a453bde66083e90052081a75bc25f0c5d2eb65058c7a934b038c4d285af175a3adc77b8ed7123e3284786c91f1dd6148275bc03704ae09446518a6f199a149c006833101a60f9475b44ab807212ac666c4d919993c2e62e890a9e13011427b4ee591963b943654eef918a21b445f8a5d107d29ae16f8a6a9c8709f47214cb990f232e44174b8997122162660c47f079a0fa2207c4f5081e34025d6cef7134a16ac0718eef075e0ecc01b8ca314de3304373852701ea2eb406e4f0796861b2a75bc2390055330666085431dde3ada782c87f119a2f6442b4eb7913a22644398eb7113d290e2a1889f10e6290c4194cc19dee3bbc1d9803714de038c6604f039196230c44588a7117a31ec1fc8a0b13e13c0631e887a9dff18f44634eef8dfa3bba77ec8911df7220c77cc4ff1035206643a850110313bde01a8a6f1d613bd613e834d064d3bce5378ef1806e0eb2777c9a50b56038c65186b90a4614840298eea9ddb155c2904eeb879a0032774c8ab111e13f44654ee7851a0aea748c80d0f8228242cd8e908def23144368857115222fc413867905c2283437b4ee590de0b8c42c4ee384fa1e0c4d6440f811a103c0064ee1885a0f2c20b4edf809a024a76ec8c50cf222fa75ac36118352a7618682b8934b269454e80e31d690e76302839c9db7328c2938ed981b6003275ac37d1d623ad476bc55500713ad648f8ca10a413a4e0cb890e934b2a741be80e307060f6412f825b074a0e7c65185270a42)) (q (ReplayFast.packedGroup 6 0x22fc45b883f10da19bc2f14f779f5a23327b9c6d31e6f06d41684ebb9e6e0ce47d583ed0c06183c1f78029004e0df476789cb1ee6038c7bb85dd1f6a3aec7d88eec9eef28ac31782070c6a13647bb4fb58da624941698f8b1a9e1494293855509b23cfa79ec8010ff61f045048955166a23fc65c4f3786723eac1f686030c1e3b3c7b980e313960df41f78029004e0dfc13b86bf1e6e06240a8814f000e18d47ba8f3d0d1e155413080389f573eac38383389f67220446088410f6a21ba547c391151d3ec67d68fb117b20d4c428882b0f6a210a7d8c82f10f22204422887b0cde39127d7c86911761ed441d4a2b9ee231d45154fad910223044208c0910dd3eae19c85af1ee62efc3048cc1139a16bc2d5802706fe3cdc7c8c60b1b913dfe79f8e9b06162c5279bc92514860af426c8f369a3b191468e4f738e0a0ce2521c2bd056e0c4403349258d6e149c5d38a588673249429a89250672290c2ff89cc9ac335844ba4f6792ea26d451f4a4394861c22773c66f147d37de4398df71b1529f60cb8a7c955b3ccc55684b1083139261b088449487249419c85af0b56038c2ee89cd0c1a226c24485370056290c295889d0a6e39247b38eef1dce2b664008b4315b13d9e37f8eef10021c743658ef790660bac42f4eef8dbe1b6c31e8a7e9c933d9c13a823903f6312472b8b430d9639245d586fe9c933c6c7244e57801a136472b4ee7851a295c26c8f2a94870d2c2958a429bc30b6c05b4a4394861fb46c5c6cb187b0bec4194a4392d21b7c44e49258672249461e8ef71efe16ac3738eef01c618041a585af0b56177466083e9004e12145428a4310fa230c465883d0cda09bc1c58a3f10221c8460f83b910d60b6c14682d31dce0b446eb8f5a9487362c52185209b1713645218f3c924b30f477b83391efe16ac3738eef0bba24944658f9119823d62492cc3d1dee0ce47bf85ab0dce3bbc07186170d1e16bc2d585dd19820fa42428a851eb2106c7628d8b124a29ac46a87ef8fde3c5a492c28d1e4e0c0479b84d9124a074c0418de09eb313442a985209def3dcc19c8c3d1efe16ac3738eef15ee33041f48ef71eb2009c24280071ee93dce19c8c3d1efe16ac3738eef1ee53ea643884fd10e93bbe30683e706ea3722776ceef14163bb27d3c2d1014a0b627d2c38b10e13e8e07483c09f3f1bc47cf89069f430c0c7be4f9f8cf22e3a7cec63d0d452ca659489fd10f53c4e43e8f131d713e6e43d89ed10f13e6626c8e9a9f2f21ec5ec88529f2b01340064f938ab214925c0cb8111013e4643e838b1e053e3e1c5887c9f1704a47c54f8d824226327c5c1210a4931d62318c749f130a3418082b69f0f0d5c2984f7399820fa477b862f0c6a3dc401380071ee600d434b4f8581ea2962716c5531c593e0e13787e49c5b13442918e2d09f13dae74185591ed6148a741c4631d053e063188bf91d453dfe61e870882230c9408880c69d3700e47bd800c9d331c047a78524987b3a6c2b68c3d09a2136474c84370b0604e47bec89b154f2a9c44841f386520c9c12181f29d330fa46608027090a3dd261ece9b0ada148c61e811b1d32330259bc35315a62cda74dc3390b5e038c2ab8f7d09b21c047ae8e9b0a4a12b401c4f7d8aae0ce42d585210a46330421b858301e2296435c4bab90e6217c6028baa9ef71adc0d782d89ebb1adc5998ca29eb3330473ecf71007105b670d816c980b0e1442f433993960ce426c8ecf06fa0fbc0138f75180934fe1378836980b0ce41f78029004e0df426c89cb180a18bc31a8f73040d301619c837d139613641f7802701ba14945e1c54307b23d62492c3011e7d20a601c8b3100190ce64e58339174e2f0c21b8559180a148a40cc9250d950ce673e83391396038c2ee83ef07da0df47ae8027087214842938f370c2629646a785430aaa154c7ab85790162226c40c87eb1bc520664aa88191a7e20a27adc045001939f64e583d91eb639f27bcc3190fd13dde7b98f758ab23cf27b9c0dd1bb612cc2924f718c5e096431a4f6f8346056a7b6c17302b53dae01986971e893da601986969ecf1a247b2c1f70c613d8e06b800c999322d44648cc911793d863228d209ebf07dc5c14f5d95ee272c1f7837d005218d45d38ddb040d3d6e2a18f598aae2f227abc0391dbf06a416882d9060e3b7a791c6b51e453d563808f4f0a413d4e1db88649ea339cc73a4f4f895a29ba7a6c39110b53d2e1ac83289e93376c3184f4783f618d27a2c0cd01ae3d140154e4985b20b44724800c9e6f148479b85269e8b2dcc0064d9f9b3e0af26aeca771ab93d0e35b82d905a20c0c58a4f3f85a200340d780389e7b149460280dc9e6f04946cf4f2d85b62b62791c1b505b13c661748e7310853c4e1cb886a964722e446388cd164623a45334eed90fe22fc462886d0cf223fa59ac86510d22cd458e4e7d86fa14825c7c38b10f1241e1c5887a915705a442b46ff90fe232441f886d05d60e14483433993960df4776432d9e461b7c5338a7e81c7038c24486ff1156135c1e68f191e260ce42d585af065929ae337866d1175223e6dc8a2f1e590cf6447885886731bfc4558f1909ae3c4c1e583cd0672038c244852b07b217741f88ecf0c1e180c19e868f14d61aec79b8383073e39f2535c5dd0016135c19e8a6b0a560e0c5308b8f1cf93cde01c8ec58aaa) (ReplayFast.packedGroup 6 0x3dfc28e89e3179e0d240fe8203005603f40068f5509553f4e3378a549fa3155c556851d19520d0a7e6ccc11eff149c19b863493c70a6c4f14f558252015a73bc1dd03aa0ce407185210a462e7423181fd1cee3a1665483409cef07f406c891f125208cc7c0461b9172231c30d88cc83bb3f4473b83391efe0a6c0ea80ab01c63a145b58ba703ba0d045638ac91f99077619c81d501c602ac3e68fd11efe39dc7428b6b0a4e18445d3833708721a3c309829b000e15542a980391eae068c733826103ba03e47be4e8585363a146e04e7783aa038c2ab8f548ffb342473b87fd0d953f4619c85ab03aa34b47bf4fcd8aaa3b026e0c5210a4611fc6e04fb79f6e21aa7e0cf190d961fb43f987eb12d21f2c4aa8fc114d61bbc66c8ea71f870e444344fc190b2231c73888cc9f7f2d0c52a4fb791863edc4644f7f83aa0ce47868ee196d63b6a766c0391d7f03641a44ea3979e1ae2562c9fd0cda2b1274cc4af0966176a742c1f906820dc438447cd8f9a075419c80ab07de0fb41be80290c0e33345d38521031e00342aa8e6185363b040d8803897cf07e40ad47cd8bfe0ce40ea85ab19823334242cd910d7107560ea87070f9a136424281d5086e0fb400683ef005202ac307818f004e3b341be8ecf0672038c7c9838117cd1f3638281d4890b075426c83390c1233047da81d50e0e07542d78bbf090a00a401384d1086e182420d8cc1067202ac0718de90e0a1a3c3e64be78d6e0d0c563851b1d0a3b023e6c6b71f263b147608381158d15ae31e87cd15a510de2fe860307d9075619c843706fa13647da8be7086e184c19c8ecd06fa3b3c26c80ab01c600342b5868f1f263b1459080391592075459ac1cd04c115ae381856a915722ac41f456b97ce10dc1f684391d9a0df476784d901560ce407185dd0c2615ac0068fb50d1e3e4c7628039164207fc0d181d504c115ae1be84d91f6a0fbc014802707b23a646f48a71098a398459080370ad62cd446488b510aa230c1b0861a966b160c09e838104e62b1c0ef82db060e1b2c73a87ed1cee1efc3c4827b1669398635b8ac907020d025f3c43707de00a4766837d1d9e0fb435983390156181c0c78be71cc21b9a73dcc2f007139867c984d9001a3f042aa8e7a97cf1c2421b837d0672038c5f34cd98722219a21bc4d9001a10dc73085ff198216bc19c80e3196633643844e7b9d461adc29284b5066e39ea751c6b70b9a12cc0ad83370a49336635b8e9919b22b1c6e68ec09cc3136400686b306721b9c2ff83e9090a33042d784d90d6e3e4c77085550a4a0cdc0ad85cf0b9a3b1266cc6b71efe0d240ad851b0b9a1c0221bc5af09b210dc66c800d19820ce46598f9301560fa42428029004e134420d86b701c6177430b8b211d8a19a41c08e7f068207ac75188c91116229c45e88c30b1a307431e8e609d473a8c75dc2f30d953a8e3f687f312d21f2c79288991ce30d845694cd9886e0fa424284d1083633042d784d906721c0c7c986171f6a1a3c762800d16431adc7df44378d660ce41f38dd309b200341f3860d086e02ac19c80e30bba2c84738833896431adc2ab85830e0204bc5908cb30a4a034c01581f906820d2c44e8b0116861b2c3f687f512d21c845698cd910752c8635b8f4f0a3e278e102834891d321941c88ebe81570ce414780e3015612244e58caf0b5616bc1a08a29057a036c59040ab8672038c75d83d90bba02ac1f783ed1d9e3b3401488e90c1e180c4f14e9981b215b474c49e3999a346414787051f2600346598a710d1e3b1401c81ff06820d2c7e4827714d63acc1308191035e17147d687c712d23b42474cea3067234640718ebb1f85186e30d88e913c53f2e1c8886a9d470ce40718ebb1f2602ac1f6843907de00a40138ecd1d9e333414783d90bba184c751800d196605d43478ec51f7d3e4e06c8f929f7f3b040d180389d47333468c85570a4214942c180d90e0204f47da8ea302ea328a751ca711a120c343348f5d04e6077c0c888950b361ef44a08d0b112d02ae19c80e31d76333414785ab0b5e02ac2fe860b0c122efc01384851d46290a7bfc33703fe3a6474b8fbe9d470d2c6668d19051e1c147ac8fb51efe298429383371d453dfe7ac841b0e0a1a3c762834b199a0a3c7e685591efe3f2c0c88ec119453f361a587051eb2106c3478ec5199a0a3c29280d9066e1b4c79f8ea39f9606447514fcb8bba3f245358a8f1f963f344dd4fcf900228244874fcd901a202c504896915a63c927e5c86710da243c5178ad2951f222445d88a510d20fe45474fc9919a3f1e4608841118e3bfc7e2c66b1c2502ae19c80e31d7634640558fc397ce1c22770c4d10b5e3b847e04ec19d8200e27e0c8291eba00e27dfc56d00712f9e2ab8be70a4a36347dec0d900713eee44384fd11453ee643583911e0502ae19c8d1901561c227daccb300192ab63178f710d2d02ae19c80e31d7633347da83e9004e12140148aad01c63aec66686170b5e16ac1478e79069634642ee85570a4214942c180d9066e04f43808635061a348c7ae80ab014609cc0e981df0322235444c889d1f6f2b4c4008a090e3a243c78b88bc91ab23544354fb58b5e16ac14783e7195e3c741a08a2916432c843484ebb851e11fc1be8caf0b5616bc1a08a291e3a036c34881f91dd50ce619c87071d753ec67c580929f5b)))) (q (q (q (ReplayFast.packedGroup 6 0x12d401c81f50d1e34245388b23179a29ac75987c70fb617140c8826104c61a8a21cc0ab03aa12241f784d700120fc421c837d07d61f3429583d90bba14a429b87091e661f0c6a780dd02362274664887312ea200438e86cb1bc23df23e1c0e303aa122405583ef09ae1f341f587091e6614dc015837d07e210e429583d90bba3cec3098d0914e200ac44e8f7d0ffa32bc0bf828f061a0d04112870103be225433481910b361ef43e189411006342c53388ba8ffb1b1c530889d1e2239d47a883610ff908f61b088548157075429a823d0e0a02aa107ca8f037102ae0ea84890f9a16bc0558fab09ae0f3411e860b0016002429585dd0a5203dc6a780dd005600d40198aad0372083c13a823906960dec4a28fb31dda3bbc53588010ff628244aa8a3f197108f60ea853504791e0e1c58b80865321ec440887913b2216a11ec0ab1f560f3426b80090f9a075429580e30a5202ec07b80dd006a00cc11e8ad9121a07ac44e887306a625d43fd8f1f0f0609e41944ad98d261c02526c96b1e2d16ae6fb889c847b02ac7d583cd09ae1f34294800903aa03dc06e803507c60f2c2958aad047a3ba444e8a6b1ece21ca11ec0f71a9e13e2055c23d0e0a02aa2a8c6b70a2a302a055c0ab0a6a0752055c1d50912038c2ee85ab07c6183405585510a6e2f3c01545518a5615422d5c23d0b5e16ac3e681d5091214ac2ee8cc107d2185c00484d7079614a407b802b1e763ccc5268caf051e39e2526ce7f1e6a0bcc79a889d085b1b2c1b0896c847b16bc2d587cd03aa1224071823d0c1618245df8cc10012135c1e58a610a5203dc06c802b1e7615f429a80f7005617742798e67085915f6657828f148510b6347800b03760024295806b0afa12d401c81f504c2098c44e888f085a20143908d5706c23f241dc8a6b149a2a8a2bec01b0a5612dc2be80b11d1a223c21688030ff61f7c4aa83611f9229ac37786a1149b0e446bf423d83aa14d43e681d50912038c11e802b01a604041a186b705360a7477585288e831194006423d81c6075411e83e3179e02ac306852b0bba154644e8b0115b210b211ec1d5091214ac2ee8cc107d23cec26b8e77047a226c44e8e7f085a0bcc526423d81c607543e6848919820fa479d84d717f603641e58e770b5614ac28284dd1a06185c2ee889d085a08f44008a6b0e3a3b9211ec68f0bba10b440088030ff61c743ef89551dca0ce411e803903ea09c41308b3503220d2c7e08fb6847b1bbc08c8491096a12dc3538551047a1d0273bc28f1e3d39be419819710bd372e4ea885299173c7414782271b952f3e79d8517041a2f3c6054bfb8a520834605829d1dd52f262fe860307e12c964608841118e21bc4408e930f0229f258ec833113222543a38848951f09545e449a1851a3caa3e6c57503a9186e5fd8800841b0a6c0fc834883ab075400484d7079a1f3430d820d0a41186e73b8527174e3b4c19a8c8a841b1f343828a8f03aa0f340ee87cd01c63a441e684d707b208344d0860f0c06150c2ee8e6f0c360d543668a5f1639268601989a10a4d083674883cd09ae002c00483e30c16154c2ee85fd113e150c1aa880d14121a3c2938b25004a083413b8261032206ec7cd8a5717b236e2748c55516db156401c4a8f83aa0f340ee80e30f9a1c142a9854307b21774547860f0c1618146848a71113e3a441aa4a8f89ae0f345d3855500721c142a9852701a6150c1ec85dd151e3b0c35a86bf163a2db41aa8f7306713b0e2a18a610d720a3c58e833916db3b0c4664b1d9a12203440587c112d22c747bf88b6963b2db458e88529eff22cc738884e9cdf39bc75988e9076e3eb2547c00b0bba16ac1f185fd07ca2984347889f037600ac19c8a6b03ea2034407826114121f7c1318f250d4618f445d883b10d2065c5474f5584a6093c2ed4b6d963a2db441d47cd83aa1f341e684d70a413aae01a8dfc9b3f322c6cf4bc3920e2e3c4f687cb0fe63c1c7c747cd83aa0f3426b80090f9a3aac2938ba703ba322c37385ab1785277642f89dd10353aae2ab87088c37220446683530c3537067cf86ec8f9b155c3e681d5079a077426b852701a637047554ee184aa09642ed4e7d8722210a6e7c84902d220ca6e0c5ab07ca373c37347cd8aae1f325e4c24f04711f360ea83cd03ba135c29380d3174e150c1ec8dc10f9a2f226e5ccaf06811f3626b80e30bba16ac30083e514c200ac6e5828f195e1f326e5c89f0a86372c42a88c9118620f44358c4113f9372e2a18e8f0fd6255419cc9fd067137060ea83cd03ba150c1ec8dc117911f363e683409b8307541e681dd0d1e135c29380d3174e038c1f183e50c2e1554015803904e22cd419a8f1e96d726cc4324b3583ea2cd411c47cd83ea3b5a19cc9b310d1077626b8ba718ea39f20eac1dd03aa0ce43e68dcb16d614842918f0d1b8224a45378337086e08cc01b837d0b56182c7704b6b83ba1c1c19c8dcb03aa1f345b58527066a034c0558f1f160a0fba78fc5ab0d713b865308e889b971f340ee81d50672038c7708f0d1b820a6c6e54ee19dc23b6e14d8ed28f9b1f3419c81d51efe0df419c81dd03aa18247e647cd8672038c55c87cd1e3d39de35d86e68f9b038c19c8ab91db614745e7834283bb07740ea833901c639dc7aa81dd03aa31d43e680e306723f4473b4ab985362ae27aacf7f08fe) (ReplayFast.packedGroup 6 0x2f0c22e863497870a3c6c2802a9673144c79d4b3585362ce256bc29d17c5285e33e83fd0b8527662328cc8922f0a3c6578dc290d712542e148258a66123a31fc7f50e421fb44b4836519f21b7a29cc3930ddd127e22e848e84d309a467140ab8bba0f6450b80aa893b089c68d43c9893a113a1bbc6790d96398c3f687f30fd61f2c4aa89f118f6276424f8393023200c439d87630f3e06741bb814b0f110dde24f84e507920ffa130c48b0155090608d821781e204f2103c66b17dd07b651f826f1ada203a0edc81b0a06220a0a4c0291be5043e17d82fd102502f605e889e81c7038c0a440bd8b4e1c2405e86510d8216ec130810f0c1a05dc0c081db03b2081c48b845d15ba00ac07e80fb1e6a02e47be410f8b4e1c2405e86510d8216ec130810e8293061448b8adc821f194456b8dc901c708cc328817d06ea117410340bd842e230c130887d117a043c1608a6b0bba0e2c51f880d1016203c4088a090e7e1f7c39080e313da02f442a81490c1a3acc78141498e12169c2ee883d04de1a8c3538639096e2b5c1a5837507720ef429c848f05b60be4097845918b220940be82b31f3602ca05ec5dd04fa3bd41a68b55064a20f4120814903da18340ce888b0ec218fc1fb80bc842f043c38486c10b4e21ac10b81831f120ddc4b785ba842f085c406871d11e717746c54217821e21ac14687090d82085c32d85a915563e84655421784c22f744838dc10c2e21ac53587090b4e2b5c1ba85390982123c2248216864728fc4394217971e17746c5858d023214143f687f30f9e1f2c30f862513e227b410b82430292127c51e84e50f120c8c59a81f090d721ac3068261178620344794bc39e6a2b6e38e8a091f7636ec6dc48f390d609845ee860d1f4a3cd456d486b84c2177430b842114d63e5c7838fbf0fe61fac3ef87cb12aa2f7451f811917862e3c123882f0b1a170c1378bfd093e1a8c23b853b8e6e2f4a087ca6b04c21c242d385dd1d7222f443e8f13118621ac1cb860d0b1a23fc4458f03101a202c3bf8a090e7e1f3c07185c507ea0fdc08788f30c7225bc30f853b08923d62479c1830d8216ea087c87d10aa0a0c77a8d59021e00fc4794eb984c217745358329101a39d638e8f3c95af1b0473a49718f9e3ecc2904329947e0ca2130c70904c219444b7865b0b52034c29d837312e20a3c62a8767180201947638a45076a3acc7be4a45806a156453949718e1209844b783730a76034c32886390bba29143068971052a0d1c1a181eb04ae0e8401c85550a4a11245358ad710161f3c311889892e33ae44b88fb89f67112430f4eb99e323ae256bcbdd15ae0d5275ccfb30d952916384826112de0dcc29d80d30ca229ac31c85dd148a22f4461858d1d720a541a3834303d60e0c3108c7b1f6f1f4c4074eb991963ae2522ca6b1f6e0a541a18b43070629127dbcb411d1e3ece3f5895514d629545ee8ad78a860e0c56b85229f57231c77f866b1c252fbe400880314121f7c5f78a209f3f14a407b8c149c270d4c7094f8f8d8a3e3a7cdc07f00193e3e2d4865319553dfe03282b49ee719bc4334f518b1e170a7a7cce1093e1f7450489f09e7b3b543654f1598923b3c0d78f1492471dcc4b48d21128618e44914f358aa63cbe2688d0109ea33ec795c5210a5214dc6a74f1f99f613ca788c52b1eb13ba646886ca9dcb0a0c4844c798f0e203419286ef03d631e2767c15518913b2e1ac827d06492e6617a82ff102906560ca8b989d8704cc3964eb389a2295a2d3c5a7015539de5ce85250d6e18ac1a34c0d8de21bb43378cd897bb29ac37748cb9f96232a5e7c51d14cf0f5c00644ab8956247a13bca671d95098606e87090d8209842dd8de104ee245c56e8373005611746668fb484ef08cc7988bcf15b9098644f889b0e12037436085bb04c205dc0c089170dce0dcc0158277001a0a7426c86b884ef135c60684590aee2f72130c70901ba1b042dd8df714d61a3c2ee86170f7239dc0bd814f122e1b9c1b98b4304ee00ac36584c10fd6123c4aa84551a660982746ce4b107539de36085bb1bee061c1198e758a6a1b9a3c0c19714ba09ec3c08c2c84c30a6c1a482611f79334614e8cd09bef34640c289169bc3135c6b2c46507ae18bc2588aac936f26dc37747fd851e036c3fe891e999310141eb4cb989ae3036291852101a611640154be381b6247c6058ad8979b034c1f544238d6a302c2114bc9981a0d2259ac76b17c523de47b800c88471ad4211834296472b642904b018d6e0d22567ceaf159d2b662998f2e951f35940c34a6788be00324e6c45f00711ff62948481195e1f36514834704ae08223e1c5bb09ae16ae0be800c87d708cc1c041d586c22122071c8bd13e2230a06ec1d5091202ac5e481d50a6a038c05587cd07d6396c3808f4f0d1636340ea84890a5603742d585dd07b23c441f8889d0c0e37da2d5c4391395037607180ab0f9a0fac72d87011e9e1a2c6c681d50a56177430080dd0bfe273421cc4d70072036429443eb9de6075206ec5ab113502ae0ea853508721c141f581d5091202ac1f884390c1e0fbc26b800b00120df43e6852b01c60f642ee85290a6e353c06e803500662ab40dc86d316460b5c7768a6b1e7a0cb21f5c1d5091202ac1f884390c1e0fbc26b8ecf06fa0fac3e6852b01c60f642ee85290a6e03640158f3b0d1e)) (q (ReplayFast.packedGroup 6 0x107c1be87e293d327647568cc693b3047c09380b68f531c043f687a910ee36bc43289719c8e3ab23d4c9690a0a09864a3896904c21ea24a3c645186509864b487bf1aa225fc36e82611b7902f63088613003e17742688e9d13b208bc27a8f33132600e421a843104a20ea442d852b128e1b2c6f182db1e3202f40ba81de928f1fb44b487a890b7148c2c18d4f02762f923d4c6db0dbe0d4c6a8475d801a0dec0b9815b039e3322196c01f0c221ea425f875d0cbe037430985dd113a0cb442d887d897e00d474b8e9f13f5216e25487e39aea3df23dec9690f9e1b745938a7e865b14ac19688011412226444b8f7d1442005450047a989a235f23aec01f08c61a1c01a875d10121e6e013848d13f51d76231801f0d0e18ba24fc3a7089f2b5c00643c5890214a21bbceaf064b18c464485ba84e30d4c4b4873f18660c9431c8b9484c311e410f80ef0a6108ee78f8520845f159c6c14217874a2cd400641dd83fa18c20c6c46503b9038626b87e28103020400640bd8ace316203cc7cb0fbe19cc685823b0d45007e00f889e8047042409a401f817a225444d88970bba02f430882610c26108403c80e114d6212431c81c11b761fb43f987eb00461efc3ef87cb120a007c49f8dbd0d461a843c5899d02c608ec24a84bb07861eb43ae879b0e161cdc0ce83ff05020ba41c78a3681c302f4308870904c201e431c890101c2212421085dd1b76008e33787ed0fe61efc3ef87cb127e36f4350878b02d611cc24a802280f301e413080bd0c26070430885dd0a0a085c5388a6b1de608bc428882111760bdc31d86cb124e301c4fc8a550fda0634239849702c61f3c2628cbb0f12113c1e282810f5108be21088491b761fac4aa822f05ee0ddc44c422f90460bcc1bb421780f23df405e86111de601e406e84d113b2127c2a98f6b0a46085c2c184311a0107de0fe8cd0831b1fb43f587cf12aa32ec4fe844913d101e60fb8079118618ec45e8a6b017a1844309801504c21c242ee8535031a28fc63d887d0706232c5ae8307052a08bc1a08dd109821b9406e848f124a10fa117c1eb049a2b2449981df0fa2064450489ec831b17740c641f78bba02f4308842104c201e45388a6b0a0a07dc42888bb05e618ec13841f7817a18440fb861304c201e453580150e122aac31d88531b761fb43f987eb0f7e1f2c4aa8947147e13046e8887a83ef177405e86110842098403c8a7114d614140fb8639045e214445d82f304e3249c3658c0714aa1fb423984970f9e12ec30f87ad0f4a113a117c639155507de384853500f229ac05e8a7104c2177437386b303ee214445d82f30c761b2c52a87ed0a8625c20fbc0bd0c26184413080790e1214d400a8aab0c76214c6dd87ed0fe61efc3e5878b128e0fcc26084bf0b0215dc53984f3159602e405883071ccd01e603c889a831b203440787c114121f7c516407980f218e4555889680f302f4308818d1de6184c00a82610e12177406e849f1ba2225c337807906f204ec07e80b901620b6c183806f0d961fac4aa8905147e21140fb885a80f32d9c3378585045e08cc3f987eb0f962554482899d0f1606441f981df1c5a0c1c51f884510ea216c50b83fb072201e470b41f78722385a0c6cef304c21c2405e86110c2617740c681f7027609c431c87bd155621445c7887905e60d3413e86cb10321fb402c873f16ee040a555c0bd0c22184c00a826115562d9e6dd8848955719bc2ee87ed0fe61efc3ef87cb145b1a8425b89468f7b04ec0128027002a17740698e770aa615542ac85770f7a0b6c36587ed0fe61efc3e58897128f17742c2866f0156251a3deccc700720a541cf8dc284e307dc09d8027002a177406e86e70d661ad46f08e831ed609c43de82db060e1b2c3f5871d12aa28b44288aab10f128b63378941947e26ec42d47bd816e02e401c805f1eb608047c042719ada00e20fbc90101ba1b9c3598de11d0628ac22e802b1ed609c411c81f70071063605e86130e1209847798611002a17740ae8ac9039a07645b38027004a04ec0c680b90016054c02c8e6b07de316c31c87bd10a221e4179834d19f11ef62c2866f127e1ef43df89410fb6170c51686a098b704ec05c80f3004a1b9c31886350d6635c425686970eaa154c6c08ba3198d2d9e48086e70d661ad463a8da70cd21a5c5678eaf05a23c6436587eb12aa0c8a557c2f310a109c632c824d04e2369c31a84ad0d2d2aae1c5834d04fa31e2130c709155602f4308861304c23df2194c00d0a4a18ac0ad42618bba0c3400a8af5155e29c4194837504c20dd426080150a6a10fc49286e5091d249622a8459083d0ca629a86c30dce18e4194817f18b62d9a194ca6b1f120adc14789250652112440587cf197622625b3c15d02fe167401587bd0982250421f8b67112d2abe29a86c31202037455786e695eb0c34032813b15e92abe29a83750dca127e260849e95571c2405e861109a2154c55786c315550dde1bb8aba9d6705fc0154e1785c6276a6f9c20502b5370617988149b0f3b9c43f4aaf955e37b26c2c3b711392f9e14d8be69ae70a6c1a34d6d8d6a361c0698d5984ae0d0a4fdc52113f61492312c1eb0c49346e00380669a270a5c6894cf984fa2062671c00b1c2d33260b981fb047132ae23287d698b3003404084f497df11746594be3853a2f8c6b9803897a7) (ReplayFast.packedGroup 6 0x1fb43fa89690e423af453f8e8c845f362c3f689691d7a082e53f8fae840f177443c882f10f619ac479826f1c1907362d385dd01ae0d4c5a18f070fda25a449181cc82931c041c183531e0e1fb44b48149039b2b4c42940d790f220bc43d871b108901f644e85dd003e014c044860d00fa1acc2d285ad0d8a073410380d706f639fc10588d51e321b2c3f683850291082e13a86b50d66082c2568d450d263d5c12c82530a4608e456c420b8d6a1acc6aa85210a52013429580bb03a63c041c18ee30ff5081e240869304b2094c1bd823915b208ea06bc0d71089073635987010706212406b81490fda3aea0a4c27d12d21cfc7808b791359035e43c887110f618f41038e7080fb01f444e40bd84a2288203ec053017a09d4044860d0b4e177403e86b709b2035c0c181491b3e3d7429284ad0d25035e2688fa909a2135c6f482a502ee2b5203ec0890b4e014c05e82750c1a177435c80d71f5201f446a822f03060a4414985bb039a107400683d708b219940128a590416148a0e6c4b1095a299a03ec0530112183400f85a71f52295c14b829915b639fc03e82a5100228c41c186390a5616ec67685210a4609dc0e682d7001a11643eb8d4e81af007c02980bd04ea1ae4044860d01ad09d601a80330d2502f605e889c84a30fcc799422f9dd21fb43f987cb1b720b8c49141498a562b6412881491e5a200205ec0890c1a014c2d3801f0e0202f413a8e47024608bc35b84d709a213647d4800d02ee16ec31c82a5059a3ac42418a72859b2b6429b82371cf10a9656d8801186508be091801f0112169c30680530bba08bc291820b11a909d604480bd132609d435b803904ae328c0bb815a84eb0224306801f017a169c1c180530bba1ae401c83a901ae10747d488d500fa060c14882930b7600341eb84590cca009452c8a73041714ac526825081af08ec29b8434817b007c04485a70c1a014c01a8037075a02f435b8ca302ee06942dd815b0456082a05ec035006e0eb41c186b914ae3c6c1668e371f5201f656d8e7f06a61e1c40086df16f23a52029c089003e177403e861701ae014c35986b50b4a16b4362885b017a22720e7c74d026902f634480390c2209d41bd82390c5a3b3c290894f0a52269409082d90179014e44e801f00a61a24044807d0c2e035c2d385dd0072073c26b84d9001a0c942dd817d05490c9660a86270a6e21da152c4d709b2003435b86890cd217742dd815d191205ec0a7863515b2117428f802b026e1bec5a18f0706f61fb43f981030ee61f7c02c80691f4e160c6ae84b7054a2ff441541cf8d72184432a8b6f044e06144868f1b017b3a3c5a08baa80a7007c044807d0c2e035c05e80530e0225c437f40bd8b4e00cc19285a9182a195429b80cd0c22337429286b709b218ac7238e890019014e00f808900fa185c06b85a70bba1c041c18377017a264c31c85a90a6e33740e780530d6e13646cf832880a7337435c852300a62c5c00641cf9e0e03863f687f512d21c84619882f108a0d8472540d78d0e118c0ec8ad910f901f644e801f065a216c34480890b4a1ea436286b50d6618342d380390c2223b420e80e1129e18b403e852301ae1d7203ec32d10b6007c35980890b4a177430686b50d8a1ea434480390c22169c476841d01c2253c31685ad0a5610b42bf837b0a2e08e409681cf1eda003403e8f7c929f14a47a38f62885b21241d58f19085923b63598f3319f63e34294485b803e02242d287a90d8a1ad435985dd0e0218bc757884908ba119442d887f007225c413e8f450c22049c6a38f1916e62064476800c90b7007c2ee80391c8e3c645d586ca8f531a1c57d461195b21d54290432d803e02242d3832d15b2337430887a909b2216c3448039001a05dc2dd8c150c4e21de066852490b7007c04485a7065a183456c86110e020ddc05e86530faf130c0ed813b0b051ea600f80890b4e0cb43068ad90c221484291845d09863a7c01546118b4e00d401b86871d06118c1928b030d6e149438086390b5202ec1c18d9f113a21cc7218848890312c44a7443b809a27cc29484810a4510d652c852919f63cca218c2271219107e2328cdd1f3e338a196c18116dd09862048f3284a31b6c31c85bb03063c020fdc58d164d076623187d6817b30541bb40ab88c62022044c89d065a225c044865f1a1203742ee801f0c26184405e86cb05b629c444b80ab0e0219a43498253006609740ec8f330fc62d9c7be843b0b02381c66341d98bba0fcc21a85c303be1f1c0ae87bf12d225fc768835310ed02ae2ee86cb05b6007c055887311322d9c7be866b1866005457a89e9100627642bf87d31f6627ea055c5dd0d960b6c00f84d1045e3ccc27a80ab132610d421882510752216c0ef8f1902fe2b6205eca71112e14143f689690f7a3bbc224852b1eb2148429282610d6e02f46a2869300663d5a05ece471d5a1c02044c01f065a184c2ee80bd0d121bec04480ab1efa2d9c79e803901060a340e940ab89a213d401c808f010a378a044c5dd0a0a1fb43f987bf0f96098444a86890cd217742c28d0b0156170c0c883f301c200e478d82d103a602240ec800d02b618b40fd8ad91f15098620f82610fd9107e43b8daf10c909864b48260817b007c19686130c22177438080bd0f521b2c7be82db16ce005457a89d913d215fc2c08cdd13f6))) (q (q (ReplayFast.packedGroup 6 0x119431b4a01874a1a246a5498f852a0b4c6a482d890fb19a459a451784f60e4416e887c87fb1194102800c841721cc20f85570aaa150c6af884917da1c1c10588c1117e0e2c6b08d630de214ac31c88110e4228040c68aad08ba2efc0c1883907fa3494433420b931e082c1828b0d1122220c752851719ea3be24c7cc01083e150c595880d1412082c1828b0d1122263c4414c098c162ffa105c89d1736082a600c41f0aae227a5f6cbed18021c1c45f4c019162107c2ab88c10a8619146b14bf59ea621b25f6c707083e155c20e4be383061c8c0f481e5049e06fa5cdc30f0fc12e562ef8a970f8a284a5c6c7b711352dee1838e3a96df15e466345bf8b7e30b23dbc7b710e5263e337898e8f6f1c1c3db498f8bce263a3dbcb6f0aae150c282827d113e22741a68d610716358c595847b101625a439f87b696f3334c2cd481785e2205a5bbc66b11312dce29b8c1496df107c44d4b658c9205ac49f41ed8cda07b257ec63b15f9254617d895090b7134442d4a4189a629025a0c5e91d252cde14c8d94964f036c5f14b259f263dd221ac2dd086925462f9895090b71acc42d41498bbe052203cc5df00f11e0617787808f9b0a3c3e64b1980663b7a521c6bf14852456102891481ff03fc7014b17851e3002192c559064923de65188f6962b00a46454b0982563c3a581c4d71f312bee14d8ec095eb002c7284aed8016368a10bc689042d2b6e13e8f4a934b269466e47838ac6377a237c31d0f050f2623783c895ab0cd47c24ac98236327a276c4ed16290f361e68c8e958308dc5b2467b8ca219ea555c67111dd19ee36085b4833719ec0cd8ea6950300f40f9441f8e0e107a53fc4d7127529ce4608b250bd22102533c213163129663728aed06e92936448881b12e2217a525c4830cc528e656088909463179c2f48830945b21b453e883e9353060c7c4472382fa32b220fc89d12461af400f87231352107c4394a178bd2065c1728a391425107e00f89230e461c1450b841f1eee0e2c516886710720a0c692878f0f1a09c44aa8a4a945b1af46118353146228b426c84d70cde35a431c8a378b5616d2518c38b050620b4337826f196e28fa516c38b0cde0d4c516441f8d7a0c3c4c3841e8e4721cc382801f12461c8c42486bd113e37945ec47238e0a21cc44b85050e4528b651f8f67101614ac39f8b7a8e470d4c44f884910be3014337872305ba08746b4847b0eea19347c34a01918222ec5358a00942f225c44f8899054a280631e8d6893f70b74173881493e705f449d441f830636c45ff893b0d6e195420f49e99ee2322431a49e786222c3203ec07d0e0126b61898b0c92e30a0c17389e6929f1ac440089469247225c44a8d8511e71c1444f47b797261edc19348ed912a2124584883291ab361444a487d8d620872122c245043921de119802a90b70a3426c84d719320ddc5404047808e03cc03347d786261b523e1c84f152e20aa078c3051a4d007e00f870701e11e1e1a6893c8ef7213c5ec88b88ebb231c31d8a9717ea24fa2d2c26f132103c60788896890312dc61040f1803e1c14078442d956210b221ac77b193503c6078801f1f2210d211dc4d10475107644e841d1129103e33788cc870b15fc059431f806a3da216bc48d0ccd03c624080f084170e1443940f1803e10d430585dd0b4a03c446682d71dd903c618f84d10b4a007c21a860b0bba0b5c5928a6b09e60fcc105863d14421f2c504880f0fba28fc078420b841621ea16bc01f063e10d43058609060a0a345c682d71a62061465a808d171a0a3418284d10d7e103c7008e0505710c7e44e85a5003e10d430586090bba0c7c4408fab10810c7e4418a6b1562224443988990b1a30743e387cb12d21f3c4078ad3063e188237fc94512ee06441c18bad121d169600f84350c12169c35f8f2f0dfe1694454888d182a13fc2d688268dff007c21a86090b4e1afc2d28c150b5a3a2c00f86090d7e169c2d28c150cde18e437f8d6910e11bfe30485ad1d4219bc6b4462d852234c22d6c31100ca04ec73245a58b7637840be8e568a2f169c35f8305051a295c7c784d90f850b5e35f830505ad12567ad87e8886b10d444e44818e0a007a21ac895003e1c1420e442d9c2620ca20ec3b7113d0ff61468f15128a2fb40938eaf07650e164198c0910bd0dde0a7800c865b1afc52f43298f7e25a467f42d7971a349a166c8010db90a9644c8679113d094601a80270a6611544fd422f9e56263200fc01f11350736141835318660e145cd414984ce19cc66140f190f221ec33589ff105d035e0c18f2681130ba4434407d806a3bc2029c3fd1441007e0298703003d014e2ee805300fa185c2108089117e21fc41f88c50cd6163417d826f0d961fcc3fa87df0f961c845fe86a31442397c23b8641092a12ec3d687af0e6e1c441c48c348113022403e8053003e17740e686b30d6a1b1406b81490cd209d478387ed0fe625a439f87df1e0230cc29585210a4612b405d8d4517f20a9416c8d4f01e2160c25b863d040f2ff441d41cd811201f40298251039a081c2ee82cd045e136426884d70d6e09d447987ed12d23bbc29582d71a8a3cfc7cc82e38606024a16bc4d90d6e12b4651852502fa367a166c2070bba295c11741cd811201f402981cc854b30cc6ae8b371afd094603e8053003e1c041c1820711e6) (ReplayFast.packedGroup 6 0x18d20eec1dd07f31c1c20e41dd9dfa1c1c05c85590a8607743f0801b0946227c1fc86f50b4e0c445b745a7901625a44068a091b7223ec7388d7f188220ea251c5590aaa0c2c01c8a61073e2e8c65141dd817215640ee84a30d7234b4515829d0e81128e26b84d90a3614640068935188a278a0eec0b90aaa0a545308baf19d6146c0ee445f9b0624442d9444f99ba247c7da8cf90a49106e0c2857c87f322a445f88cd111a23141fc886c86772b645ce40b98e0e02e420e413d852a33ac696800d01b62b5c29484631c5102e605c813d15b2117c25183b50676328c0bd8ec6867704f4227845f09462b6429587070d720a3c19d841b0a52182c6608d82894704f456c8533052a298426b8515194607e40bd834715822efa22fc13d15b214ac22787070aa2298435c828f0836182c0c085b50c72227c2d38cd91f86227436d88011afa28244308c1d10b9106e64c8d6114d61e04447841b1f863914419441b8f02169c6bf8d7d0c7a372a19eccd91f8627c451a413d8e0e113c05c813d098a117c1c18ca308360ed4763817d02ee358419e8a6b0f02169c3778d7f101a18f43bf88bb0b7e214a20dc707123e0e0c65184d708361adc3478e290946034c28f83311d8a12f41f4802b02f6360c4d08bbf0bba182c31c85a71f9223341b088588b4f29ac377880d101628244b48f2511f636e2251c91f0e0e149466084a308aa169c01281f902f60d1c5df857d19fd169e01586650b76160c0a880fb068d117e09e84d708361adc48f844f0d1e02e4383845f001a2ce4069851f0b4e0d040fc81ff005600e425e8ec48b4f135c1a585a707020fac67f8029177d169e35b8c8f02fa358453f85a7194a18e47e485ed184a219c45d8d7d15a530962f68d61184a35f436e4c25984a20b22f6c8bf118a16342f64b398a4a302c1a48cc103fe054401c8ca508aa199222fc4d708361adc48f845f01a6147c650875d1d8a12f401583e903f205ec1a0823719491d7635b8f3f1d360c2c641445f8d6e247c2928349194607fc0aa8039131e308c2518093014e160a09eca611a5a3c3429180d30a42247c05c8099001a117c22c8cb90d72130c6c1828f0c16160c565801b027a1b4c05a43f987f2179c3ae444f9b0a14dc56c8c1516723cec7988d2d08ca113a6c2c91f19ba36146ca80d30a3e30547da4d959b0a1adc2298cdd07d2247c05c852508c6130c0ee8d95076a3abc5d68c151bbf03ec2c14dbd98e20eea6cac9e3122e302c1a4862b1231077671481dc9b0b337448f84849b0716e411a85b281731c1c05c841c9afb1fec4aa8bf594d626ea23ec0d908fa3e4a5f6c86f17ea219a570c0ff01b22b5c0eec9e3001903fe019803517d902e638380b901b200d407f8e8b14d607741c1811f0dde20344058a0912d23c94570847d1d612b8629585330a6e2b644ea86df1466019c6dc834b051e061415e41dd8e0e35d406c8ad7012a04b409b81dd0d6e135c1a48c0b001a2b6401581511f26120c57041dd8afe148a07fc03500661a5c2298d7d026e30540ee802a817300d409c8d7d0fc2006c05c89d9024e0c4405880ff00d6247c2998a32817304e406c8ad7025a02e435b8c0b15b23e2c23ec58308fa291205cc7e10036148c29486b91a5a14dc660828f00d62d7c36980b88fc30c4c3f04d7d806a00cc34b84530986160c29b8ad9182a07726bac0d900660a541d0898f0692302c56b834301062b6465c8fb1001a0ff40aa8a451a0a009c1c04d5990a221647438856945f0a9444b49f1945e27c2246c48d0cc933b6043830b19da2d62516ca2d10fd2eb66ac83468bdb22fc41f888d1dba231443685ed14260e445d64781917e20fc44685ed0f0135c604780388e73003404887389adb206c44e884906c224f2173c81b05ce217a5f1c60b061e2f8a6b4c9db1091358651888390bf6221a3c0c8c510ae22fc41f878110d9356e2948d5b0a45355646288570e8e20fa3aec3911aa103c646088b91082231c15285df0e8e1d7442c815d01e1353614a839f1a9935465d689f09a9320e431d8a968bc722ec2f1883a9a8b0b74172882a9a63210c43487471059276e16e89da9a4f219431d8868957703f403646f58dea336437a8abb1f85063e119818e9a17081478a8cb30c62308c231825f0d2d340611a818e99ff08dc1c042d7846e0b5a4e2c087138933b64c982d4945728ac67c8526941f283c377445399da114a67cc0d31829114e651845299db194c5f74cc98bd23f12143c2870e25326664c88c09987225444f889915fa20ca474c8b1117220dc2f488e88deb29ac37a449f842e127c01c441d883a225a495cfad11990b5e33382d7125532c6675800c965b009c5964cad8d7e16d42dc848b0afa2cb601286648ffb0a3c0be8df2855b0a3c3fe80db165a1f341568056993f32bc01580d30f99326646688c710de210477f82a50bd22d043e289fe8a231afc1888c8a88a7194c22e8f71155a28ac28884530a52036c7da4c8f8c160c3c6d84c8b851e32bc65882b9030a01940154c7b8ca237dc63cc5bb01ba16d263acc0b0411316e1c68267077d308e14a82d087f70fec7a84c0186121f825fbc0d3069116fe13d82dd0b7e145a50ec83305de217c737827b185915b65fb8a1c893f0e9c24f4217842e0a7406d8c42893f03644f180330ada127c5f6c4650871085e3448203042e)) (q (ReplayFast.packedGroup 6 0xed456c84d907fa3e4a051c07f07f2025c14780a3111e0d2c1b78caf06d62fb449580f11da21fec4aa8bf5193103c6299892b17da1174666818d0c7203c446088b9108216145ca8669166a32c2078cbed072203c436e85430ff632e44aa800d10fa1bba0c6c45d199a2fbc0c6800c814701fc04b80b901460ab2227c5b50b6605f40c283e7193d0cc62c68620865317a44ff42ad8c120a3c4f38b0d0576001c26c80db18160ab215dc707051e1ae4651817d19590a9645f88cd107e21b44628bf514162d02051c453122d01fe1fc8097051e02e4383830511ee2c3436a85dd00fe0e0c1cf8e290aaa12fc15d868f1a1215fc19680a3118222e442088c7054a2a5c19487da81470c141478bdd101625a476886db069614ac15b82b90956160c1bb8a1901462512196c8cd116e20fc57e88c485771554182828f065a33ac23184d910b6328c7da820506620adc1a382b9029e14544a280a30b0501fe05c8305161a1c1c14782d105a6223c657836b0a66130467e8cd5057601fc05185830aaa00e479f848507c2116432f882487f3025c4c380b8837f3abc79883b515b215645ce40f187221eda04bc3f901e206fc1c180b90e0e025c0d1856d089e2f74406877f111915b6460886f10b221041b0826f032e10d2227c383089e097c12b8eaf0c6e18e432a8c1508ca2b64069875d06961edc36e854310021fec4028b9d0eea25543908ca30dde2c347638b8b05b605742d3444f88a60e0c1da81bd006a156406c80ff0d2e15b431c865515b218442278e7716121adc315834b161a056c36e82db02ba20043fd88050eea255439086ef1716169e50f8c3f04de20b20d1c8bf119a21b442b883f081e351413d813d832e283a04bc7070172182407881bf070604f444e85a7113e1e0429587c3076a025c12b860f03460a7406d8cd11576015a3e1c559023e11f23c0cbdd178a202a2d3c1bf07061c1c44e85a704be095c75786370c72195460a846515b2034c30785230a861d741a587b7113d1d765d68cd11b21183e0198037194605dc59045a788a606fc1c180f10e0e22741da80350ab2036407f86970ada18e432a8ad90c223e4c5848e770d6e18ac0bb834b02b6064444f86dd10021fec3bf89550dde2e2c64d885e8adb15647988ad90f0104f600a831313b20ed401b85a681e306fc1c180b907420e7c6f3875d0e0e1f0c01c8555027a183c078413d87420e7c01c8295070633ac09e84630ada136465182cb1f6a0814680815a8f8702e43ae87071bce005c0df839f07420e0c3048b0d05961f0c4c78a2b118221644208eff054a2442515c01717ba202c4b48ab10db614ac01c8555097e11142c184a9048214924c7c8bf119a231401c883f097e17a422283f31aa11f0e14a86b919d62ebc3e18c12922317a463247c380720034231820502b616c4659475d8172379c0df839f07420e0c69a8cf506161c1c2ee80390aaa15b4684860f1182233442c8841054a3192307cd0914d61d74307456d827a118c65189351a1619a431c860f0eba230445c88590ada21023aec6ef1016203c4b487df0dba0d843e1460f917e22dc42b856d107d169e30780150626303c2c08cc68aff12fc20189cd1d8906fe0df83f8890b00cc01b8295040633ac1a480db0eba12120dfc0b90c121c1c0df85a7002e15fc01b8c0f0af615dc48f8a7e8aff169c0df87070172182451c898f037a15fc01c855515ae24424c7c70711ee263c76b8ad6931f1c1c47b8a610126263c58182410a2a146c25f858291ef15646ba45a7837e1c1c05c86091bce23dc01980971456068c26c829d01b6015c55d8bac834700cc01b85a7001a068c0bb8afa8b4f14141f185b31b0618e456c8cb90cca150c236889f181a169c40589690dba1b6c07783630a6128ae1018a45194628ac4d3800c945711941f18d6516e628aa522c29b1b262cd247bc0b91bce06fc3838609147215fc01c855515ae23dc5228177165a24942dc8ac707ce2f9c0154a4594f223da492cb2d19fd23de79088f68aff18242ac80d915ae0254096857f0b0229147c983e7124a10f251cc9f10072155458049f18ab22b820dfc707017218240df8a39167200dc5b78a7f00120a7406d8bad18160d241c0802715b211a44f84a7f97ee0a6c0ff8341069229fc0698cff0b692dbe01b820316de09745e68bf7134f0a744d34bcd979a2ae25fbcf2116bd2dbe1018661053a2dba5e6c29b14fe2bea5b7c203166a18dc7758b5e967334d40de86090e0e28e401c855515ae2444580c463089e14dc2518ad892232ce45b7891107c60f9c2d88b01001924462dc8b5f0f7224425b7c5b30b6a0f8c3dc8e8496732ce42dc85b3165a0faa59cc3e307ce32a40068a7f0b6a2c065f3866494ff1ee452dcbf707d5290e3378a0e9473156406c8ae1027211f456c855117f6360a0dfcd350c12005418981bf0066331c2bc8ad7013203e20dfce09037e05dc5638c8d03d127c60ff83371343328c293491185360d02198ccaf06622b042418524911f0a3c514834101a6036c24e8a42911b225c50e88488f6f1bc44da86dc8afb08d42be478181b2247c7c98a4507fa18c237bca3914b517b61058b010a4516fe019803704b22fe41a48341179a078a2d3c86d07221bda105c91f03fe07d465c800c81731b2405c81dd8f6e082a05cc1dd0aea02e2251c1fd182a) (q (ReplayFast.packedGroup 6 0x90c0f8876f072a00c2036c85b08c61a0c0ec8ca3164501ae0c684d100d60a6c005806d00fe075c301841704c60784730803301b21a541a381550bb5078614d814f02a207842ed4263831a1344035800b00fe075c301841700da17f4302829b000e098c73080330d2a0cf414ec3831985098e1a5818d09a201ac005807f03ae180c20b870700da17f432f8d090c0a1774359829b000e053c11985db15b219a430f8453057612dc55080fe83af01ac14d806d00fe075c0fa8e610066036434a834702aa17520fac29b029e05442ea81e18c3e0d020ebc18d0d6601fc268806b001601b422c84170daa001c38381e103ae32bc1b682ab194e14cc2608e61164a29bc22341d79a120d2c16d800b08b2105c14d800703ae063c73080330d2a0dac2ea89df0706064424285a50dba2e2414e8801100a1dfc39087c3086a326c30841d78536069c6cb869504a62ccc30f81d70b7d078600580070e0e01fc11d89250b6a16cc0bd83eb08562b646ef418d80d60a6c036807f1da6002c6ad80d9007207fc14d85a70e0e1e041a0800b10fa11a429085290a6e03642bf406b99461c1c03f806d078a003403586050bfa169c0c5865f1a1217740c68ed3052a03fc0f080d9067e00e40fa852b15b208e413186db0ff6255440187df10121a8a0faccb90a4208e41e88f5483c30f1400686050bfa169c0c587070cbe14a429183d115b20e740fa8f4106890636383807f0b4e01b42fe8d090c0a17741a58ed3052a0cd449485290a56112407f86df10061fec3ef87d312aa20242d286a31a7e24bc7e188c681ff233407f886c80d701b4383807f194611642d383c51c6600342f183cb07a2101c295853715b210e4294806b00661e040c686c90e0e197c03f85d504a619a456c81f50a6e14ac65185a703c20d0411c8279052a05740c58e67070a00640f382db111a075444e488d913e227436f872710021dd41508e7c870b0c4c1c241e180fe175433480330b4e2b541f58b1d04a616fc0f0831300311b2635e8d82831b07d401985a70d92093c0da81ab012e197c0c5823906962b5435c8b1d031a1b7c43bc7fb12aa2026661844f913e1bac19c429d96ea22e20c6c8cd1a7203fe1c8832c812f1af45af406d80fe01b4003800b012e180c76d84d1082e03fc01c8685105103fe03f806d012e17f438380ff040a0a6c06c834706962454334844e812f01fc383806d01fe081414d80970f0203641a3834b053a19a40c6844e8b4b169442c8809109d16962d2880911ee2102404c6ef101625a462b45a59172219443b8836890b21b441f8857116e22ac13d85a4889f0e0c44e889f0dde202c4b486dd083f191444a418d80fe03fc3c0811f09a21acc0058007031a0c9465985b50b66144c0a785830856175a14ec205053603fc3c080d9068e047c26886b3001624d42e985d5122a144c20b814f0b7207de215858281ff2b84227409780da081414d870700fe1b2419d85a70d7200946af86bd012e0e0c3c083a101b2148c1a3852b0696244c119866902b6069c47a409795c2121411a8e6080db328c03f806d0bfa1c1c04b833b01fe0a7448f81f700722b04617429d883e0034232880881ff03fc006829d1da501b6383807f1946025c19d888d13e2049c4c6806c911b1e0456b8485001a195423280390d0a2022036c07f0e0e328c04b85a70676009444681fd0d9200cc07f89f1001a2c245938383024e047c14e81f70a5601b435c834b1226357c35e866911d2175c20b8ac311eb23d43938841117223de3228c1a91eb371469c883f115609ec16e85a491d31af46af8191113a1c9c43788b90c8a326c5e08c86911b0a544468781090a33fc6e1488d874227c21e2c0db078a247a43ec027160921de62086ee90b7118c3418934904b12b425489f6902f07e41a343c5878a28ca3e1cb5b10811e0615689931272175230fc25f0d2918463368d30886b10d4434460f8c3e3edc37745ed84b6176a2f1c5210a46036415683d1001916ae20888f48b4f0a3c498457f87d639822bece3309e515b64fd83f8886b214c7e1883b04de10d2255c84f04f62192242cae11cf511662eb85d304ba1a52229c07f195200341f686b9067a1a542f6820b1eba034c28f8341091e21da227cb35083f1a1401c441b880e2bb21cec69507390ff6336889887f30e44507436b8baa06c40aa8ecc867b176c41481551d7d0aee0d989f715260b4434a830b18d50ab62eb8bf90ba508ee2fe85ab1959063620b818d127508ae25684a90ba507762ea84b10bad06fe1f38dd0831b0ddc2eb407f8e0a01fa078c9fb102d01fe03f86bd0d76107205cc80b12d223ea051c3091a99025e0148533173901fe03f8553083e1344524807f0aa6107c383841d09a2154c2798d2d012e1014751409789a234b42a9870709e60fcc11d8cfb0a5614dc56c84a30a52036c00683cb1a06360c2ee860b054a326419e878080ff1b240ee809707f201fc051838301e202e438382a519322fb44748a6b17ba203c2f187df076e352205cc09700fe028c07880b90e0e063459681bf195e199420d822b19a106fe05c809700fe028c078818d0c1214cc2418ccd05750636304844e81e31c1c0c680f1037e32bc333802503ee15f20dfc53308ba3e4c62283b504ae18da0c6c45301e2195456c8bc3040618ac7c983b481e33abc79881bf17a6) (ReplayFast.packedGroup 6 0x36ba455c6110e0622ac45288a910c2228c2f28f170fda25a41058e71051e212a455c6110e06014a105c557146a2b4c295834b0415014e44e889910be225c46b863d05d21b2c27e866b0fda1fcc60389690f96014c5f946118e0600cc01b855703ae1a346c6826304b618446ec889b113a223e439885f112a17bc6d7479b91da21ca055ce5b0ebe0eac2318af70f3602aa216c42d113922361e884169117386463e42d7806a134416b487789a2366425884f290b735a442f483182aa06da3d5cd9f1d2d1d7e71e8e5a8e1f0e8c6398ae1007111c646285e51d4d0e1e1d5844e86431b1452b85b902fa328a06bc6c501ad001639a828b05120e1c00241ef8d8620c2002c28b05121c3c002875f0f5611c40f783211c960672418c18314b23e22404c227041119060c1830d056d09b613686410d45113e146844e8ebb336c0d687411c6a24da3a0c1ad1691113e041844e8da306b471c433f8c0e0cfc5288ca28d9b17dc2fc883087db2c4c5e5883c878b0fb41e2888a8aa314a42a884f2870b354c1c283d109e5178644b885f112a178478b4385806e0e142d0800c87db17bc1f646c98d8a292221dc28d05c60b6426c843a85c70a3416882e305b10d3e1a787108c2300242ed84d707a2354a2f8c5fd055917b660f82710f1d178e302823a8bb330cc439436b8c0e0daa2e7cdc70d9516fe0d68dbe8b57154429445a584121e622d0c3a9035e0a5c16c457f9ce635ea2bec60d1bb9159e1d48e408aa312a41e88d5a8a3b09d409187008a3705f42dd420b8416314a28ac95d0d9512be1d380d918150fc62ff83f0890b101c1eb445f90a62b4c42b4455917e21e40e6886688a70d6c62f8d78889f0c0c16944378bca10da21cc30d1b6110de2fb888685af159c01b841500fa387c16b4435870a13d21f8c22b14de16cc596845e87db17dc442433f806a0cfa1e2c5f111690e964ff883e873b06ac5a443859e5611a46ad80271a9d0dae0d585d8867f1c040918d5b0a520cf61e885d2866b105c2e9407d8d1601f216bcd53139a209400642bb907e22dc43f885704de05a41a6827d13210a7664182d884c70ea4380425385de204a127c293126108ee3428c9c81571a0c05541878d7a24ec04b818700520fa211cc1ad0612350454c4231915225c441342119bf61fa20fac6850c6d078618887e683af0e946c6418f9a7e0ee20c5c705013103763bf89da81b70e4443640a3895e12cc2e940998e0e0264035807f01461adc26b84d10a36036c06e803302560d244f181550d2a306206ec03903fe0d243c0825f0c06105c59840db9946028e04c806b0a8601fc2d380a305361ae435e80db0c0a1b4406e80d9025635ac4f1818a81bb01fc03580990b4e028c14d86b90d7a036c3028d5f0a8600e473081ff03ae063c1a08e2901b9036e14d80db0066036409589e30d2a0daa06dc29b0f0200e473081ff03ae296c0fa40a380fe028c2fe809900d6036c5b681d7985e1a1410186370a3a119416b875c81b701ac2ac807f014617f430285a70132150c01c80db0b9e062c53086d1073e308a0c5c0ff03ae3b4476480dd10b2214c421882b07222bf206ec0ff03ae342447d40db814601fc2fe865f01ba181404c806b0a863b840c589a7179e036a0c5c61f0bd9036e684834506920d2c14a80ff03ae1b72056cc750691028e03f85a7013201ac2ac82ad0f022db406d818d0146269c35e8a61001a0f2c2d986390159036e34282030c6e269c3a040a380fe026403585590f020ab42a985a7007206344d3800d07960f440f080a30316036c14a8a611e6e341c79140db8cbe3424035854303ae03fc36d8ed10a560d2c293823901a600ac2bb848e814701ac2ac80990072028c06d41e184a6093c2ea41d78ff6255419c889e831b095412c85d481b701ac68485a7015b150c44e889f0672202c4b488fb109102662aa806a80db154456c406b81b61acc04c829b001601fc035806d006e00d438380ad0c0a17f421b865f03ae06340f08caf111e0ed441283050a4a0adc15c81790d21078622a89ae831b01fc0358099015a17f4302806d031a0a740f041e99aaa22da0f0c1b30da6308a0c6c07f00d600d401b809901b6075c383806d015a17f432f800b086e181414d83b5031a07840c7815b066e149425484ad0bb5078614d8341068607e4069851f135e00aa0c6c18d158d075e14d8ad90a2a07e42a88347076a08cc0d98be6815b036c35980990536002c003807f00d601b401b80350e0e077411581a70366053c0aa83b506922b1c28a80ad047624942da40ad8cbe02b41f6818d135e32ba0c6c34b1a1203fc66186dd0ff625542278b1c815b102c25f86d51a86160c056801681b7026414d86b90d9a01fc035809905361ae435e85a700da1c1c0ee822b034e06cc290852b1a122c7407f88770db5026603f806b194601b438380990bfa197c06e85ab001a01fc2fe8605053a2b5a04cc70700fe01ac65185a700da124401b8035063a077411585210a5214cc56c80db159600342be841107ae174c33484a7013206dc53086bd163902662e98669042214ac0c881ad0132063435c838504f222740eb801907e206042da863904621b6c0f4880105b61dfc4ee889083af11140e886d4831b0f646af86bd031a0d8444e418d9a12227436f88010f82226444a85870c8616840b1889f0e4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4a2dfc3a9075616fc01c47c9861a1834362818308721c8c2dc82931e411f1e0e585b88f7b1bb412586f08f57157c04847a990de3244430478390de0fdc1d68cb712811d7e53b894112ce0a823aec69d07811c9601b83b48bd72d341e985d685d72b3444a41958cd60ca208ac7eb120a065c17587f30f9617ac2e286ad058e0b0c08a858f0b92064c4b984fd00ea01dc608870b0e4a065238dc2f30439089611281e28e1f240437346e1832e1bbc507880d0d5a1f222d5c5ab161902f613d80bc848b0e4416e827b04891b462a28a108b571b4c2bb84448b2700940fe8da6899313242c9878881bb01bc2a180dc8aaf04042a041df849a077a2a8c40d1a860f3c2e985298bae23e412e8bd089af129c22242bf857e21fc141886c895f13c409482ac893f028c156812909ed0cee146829113a638cc19d4491881a28545d984a708b111f66d58b3a88f32d2c6d085d688df060c2d88017088d115666d8413035a18040ee8741166e003414b8a931b2635c221dc96d0d950b365f882cc869f191475a433d86a20d3a19ac33d04560cd2108c7e9008a0842218c03f00f5108e44f800507850fde65f886c87eb0d1c1a0812318890fc61c1834107590f0e5528890875b2e042378f4c870f0e4443141cd839a22a21c2c46f167d0cfe4a0880d0efe278206ec9b307220374406433b825213ca190c29b102d0b8e3238a8c81f3021c07c42d7830a00aa162c1ad129109de0b485f30c8a2fc2138c3f507ee23c210cc3c307fd070e49f86a3144e08640e1816c84d316543c4424586c20912132c6b50473181411c41cd90c2073443a426387720eec1328ec284c315bc2794251917a243c461422f898210fc4e5858283b317fc2d940e18bfa07746ec40bd85e20e4448e80ab8efe0872044c1570d6e07742ea86850c4e2e9c01c407d8862338a029c10b02120b12002c705000a226a00fc1850b690016002805308c6022400f855709a208ba00fc0050e06014c171807d0156038400f87ed12d230cc31c87a8803f17940448557003e00dc01a8c73075a26941288b671b162a9c05e83ef15f212fc55f40e1800a014c044887281570014029870305c6225c03ec037011200d42ab868718e60eb41c180ab15ee1d040ec8dd50c721b3456c8d8b00fa038205ec0890aae1a1c63989a51e36118c01a8a570d8a1ea40ec832109b216c456c87aa8113118c3438557126a328c19d852919563b62029c557000a014c04480bd003e21cc17182630aae085c01c83ab04c20bcc17e8849089e206a130c50511c21fb44b4877312ea30cc1ad847b0c721914298889506ae098442442638aae02f444b426194ae1b1426b84d9146d085e3448262817b396c1d4875e8113155c10b870e80a700140298703093e184444e4053800a217c24f805305d20b8c2ab8e5b07061a0443982710efa1fb453d8f17032217742ea406d8c022ffa029c28310e5001644d8899000a022402980bd0aae01b428e80390aae0984797406d817a0b5c7c6803880a7001404480bd01b200e4036838500a60b8a036c55710ed014e79984a91eb214ac51a88010e3a217c46b8f16800b2264448805305c60224036826905d20bec248863d0a0a21cc42f88331866200440187fb100a28243e9872104ee3a9444b88d70cd6243c51083fb09be001213bc6d1155109a604482e300a609a4036407d8d8a00d42ab807d14ae0a345d78ca302fa20943d542698c7a21cc619880109fa1c7444188e10ffe225c41986d104d101b603682f305fa0ba401c884910360e1c42f406d8c7a155c55384fd10e600e44418c33027220043bf871d11c21ffc46e88971066225419f875d0df6217c14181cd13ca02ec037812c80a722641f8806d05c6224424886d709fa225c46b80530cd618f41d1842305b634ac0c88fcf04ed108e60388e112d62fca13bc55715ae28d4569852b06962b1c13b43f180da0b8c04485570d16366444c826991221a2c2ab8701070600d428284fd10be220c31e82e9081612fc6ea8ec5112a0df446e89270e1a1f8c3fa86e108f220cc39082690a6101b6044855700da1a4c01c83a70e0101b617180890aae00e41d380d908462a9c3c1813908fa14ac56c806d095e14a414788d111221b5c27e88830e1a0fc444a443582fa31e21c2c4151e650b8e381889c841726e416140898112226a05ec4d10aae1542044c2e309a200cc2ab80890752098c12e8b37070a1c0c17180890aae0ea46c6826304ba34ac16d8295113a2cdc5ae8899041620040ed871d1e66101447086cb0ffe00344678d931071022617187030876227421a80bd10f621a404488bb1b52238205ec63d08aa16342f285ab0f8e02f22d5c9690f7a3bbc2248f1088ab13442ab8455017616ac799461190e6217c46b8dae886b134401b8557148210d221dc8990e06155c0eb82e31e660fcc21d86110bca28843e387cb12d21fcc10588e1051e2342308c55703ae225a21dc8c510da22fc2f28f1712a62882171c7030c2222ac171843b0e362e3442a471b913a226431e889716ce1fb44b48c331c922b4a21dc55704c609741d48033006e10ea171c5571156098c12e82590cd20ea4308870300660a5456b834905c62c6438d88c3117a232442a883d0c7a244238dc89d1132225c46b88490e3620ca455c89b0c221c0c455805310ea22a443088a30bca) (ReplayFast.packedGroup 6 0xaea0f4c7070e0a227c12985dd1a1220cc44a885f01fe0b341c881e8859b2e241b081690599223630287050bfa227c26a874711021adc27c809117ca00cc093888d0bb605541a48483075a20cc0f48b7515fa3e5a446c2530d2a278c1d682bb04a61e6a3a3c0350e8d08e63828881111a06cc11c89490bfa268c1c1892d1c52105449789f70cd21c1c0f4c89f1a1220cc4f289a703d127964298afd109d269e2ee8c64934722040d986b718c524b644081b30d6e198c36982d509de023c49689f69293223411c888103661c1426884d30d661c1c4fa81dd0baa13bc54987811c56097c30f811f04a63c143cd8f051276269c0ae865313ca14ac42489a310e508e635b8238911b1c14383888d18021072446c7051b92223444e488589a2135426988810d6e2212446cd6109a2220426a84d30d6e212444f8897106619bc63286390c7a2264442c205196618c449b8cfb08ce1a5c12f848709f1094e44282531029221617882f91055177e2ee85e71462177c7278884909b22046ed8482908b1a1c34480388fb738fc20a89f68e8f105404884f88e73134c0058009182e101418484f309ee04a439c465f8c161f5c5f1830f0cbd14a60d3894882cf095c5d2888d03e9015e02b800c82b303dc649834302b208220b0c603081a14a204cc5f30c7627fc3ee871d17b61d1c42a884502c20264426416195fa0e4c1ca85f30c7627fc3ed87cf126632ec22588ef0ed627ec0b3816103e10266374809893f7161c710482f97b220ba4f9c841105e337c41d49f191123e945e349e595063aac1d949138cd2244a4f0cb3511012766188860b0bfa0a340438d2910f63e3c65a815513b224dc4c949df882639624eec00b13e5274e0c1806d12de1b947bf49cd910229824e5c06506060ae2031c0630019007e32e801e885710ac73645638ac2158a4c0c31117690b5e16b82b68e3f17ec17c826f06a60e2c38f89809373220436449af8c0a1f5a2b1c5630071269e2d985b513d21ee41e684ad0c6126961b08639182a23ec40287210f860e0c4c7cab9131b03d44f149718016001c1bb85cd0b6925b63608b9692cf047c08e82d890d7177c338886b0d4125762c2858b033d1c9601a872492a70a3c1a349378c6212b431a492f8d062bfa48ec91d0d7e0a3c01b82030682097c524848389a6134431886370906119a48ec6bf051e24bc48e82b6925f1afc1478305123e24ae102892991021ae248fc341068e0ed40918be5007215bc34384f9095218da48ec49d0572011c1a349158d7a1ae2440c4d509a60032333c39f189d071613785f30389198e01a80370765070e2ef8b650c92070a32fcc1700310ed61a3834102460ed2257c66f19210a6e14d849589b61ae2243c02710fa32041a143ef918221bc4208a7d11010cee1468305196a00cc09381b91a090bb61028d72844b163c5b0417382e608947b6429383622ccc2ea422f8826019a108c4f7095e13ca026c11d0b0501167be891511ee011435984d309aa003444d804d0bfe05f43168e55173e16d416d80170cd218e422284b7180e081e2fc8832809b3df448a88f7008a226c26a84d3001a1adc19d85dd0c0e121c10384f91386150c2af803910522fe412f866905b20bb402642079efa245447b804509a61354006833b0c0e081c0d98292840f01142768f7d122a23dc44d84d309aa003419d84870c0e177426886b70d66176c11780911c3a19a400b8211096e129c10380390c3e0b6c79b4211887e084438442078d961fcc3ef8207180e1a9c31d8d3e845f19a400b800d11ee3df401a8033011e047409381210d2a08bc4f183ef08ce10fc25b82ed06321b2c66a87f313d21f7c31c86a0890f23dc48a8f7d008a134c26a800d0676181c00b85dd113615744c484871a7a176c3348df51c620474176822f0e060fbc684843f096e301a243c1b30b9a024409387008677350c2eb81a7002d0a4e0a78319122d08461f789cb091608bc373811d1c1d01167be891509ee13cc2a181290ab61574022803901220cec1568ba50bba19a4342861f1e6e0b6c44d804d8d961fac4aa86ed113d011644d88f70422181c7be891509ee023417685dd09e604a40048045009a0a4c00385430d961fb43f5896912aa121c32f8ee1175a125470e86308cbf00e40db8e98892b1fac4aa8b29113d121e27984f7025206ac1a58129092a1b0c2438caf08ae3b4407f44579c3a18bc61784570071121e0948543090e387459786310bb63d7c01c449586321252243cb291da22332108c9151efa019e24f84f2808b3df448a84f7008a023400388f709e604a40d58067055a181c00b8319123a0ad448f8cae835717fc1564067800e23dc48a8067046a24740d586070cc6122c243843c80cf3df448a84f7008a0a4c03381ab0cbe1b0c37282bc80cf01140468293000e0c640338211056a1b0c1bf8666923f122c55b491d846a0622156c0a3055923b63008db083573df448a84f709e604a470e85db03562f42033c025046a36b448b8f0900cd0cee19d88ec922f1acc35b8c96922b3df420688f783b6226a468c4831b36234247ac9d9132523a671985db11d2264a478c5d503ba1a52476c6b7052238cc27b48e9825629d2468c6270ba50e161c28bc11865231e23a8a64915717bc44a487b86062d6243bc6690bae205e0c88a0e89cf25544828b1b09ce)) (q (ReplayFast.packedGroup 6 0xacc35e860b0fae07040658c150ca218e42cb8705156a300416d889f04e61adc440813f02ee0d1c42480f1040a0fc405c82ba81e321246ae83ad1d6e1b7407888010ff620143ba89550e4231441dd83b902de1d5c11f434790ae22fc436840f104e036c13d856d0dde064449e815b069a081443f42738d7a0acc30587051802194444f87d701960d1c39c8f39075a0e9443f827310ae21b43c38826874b032c1598c010d7a182c3eb83470e723ce4382889f0c720eb475b87b70dba150c40084f50efe01bc42d43478566182c35e865118021f5c06586530c720d1c2dc815d113a212448a8c0104f203c21a3c3e900120f2c27987ab09ed0ace47982b30ca2033438280cb0d7a305431c8347117e22bc41f840f1e0a17a453083a50fb2255464886ef11520e0c4c78880868f032c42488f30c72225c419866f12210b7e6b0889f10be252c6a2889705be1292159c7050ca2032c31c83470566036e06d88cc85670acc44f852719b10ace1598842807700ec68745278cde0e44488882c868f1c1431c834687e30e0c4c683f0812b061c1e78096809f013c04a40cb8e0a032a19ac17d0ffa2cd476381bc81a305f40ad40cb81a20a3c06583051f1e3432065c0d1051e323c3298511002e32bc35e80cd0caa305431c824f13720d1c1c183f11452080c34880cb00723c742d885a91a763a2c1c3833509b315141c88860866b225c337833518190d1e44f88970cde1bbc19ac80f0fbe0ca4419424f851e08140be8ab91d8e0ed2068cc15066a0a3412786090c16225c2d682e701a1093e35e8b9b049e1b5219ac6bd191e093c7c786d4849f0b6c182889701a339bc06841f7917e28b4506827283bb2ebc5d4800c81c308ec30f40d190e6227c1d6885f112e0a0c52140cd80d600143288708811305dc7b7406b8caa2b640358c150ca21af404484d901a2148c12786b9009215e41bd81028113195456c8089001a33742328e9100fe17f40c681f48113038435e865515b201ac60a80cd00fe17f404486b90a3e149c3418deb03b9038635e865515b230541a384d100fe17f4315852508c6189c19a8a47169603840a780390b7204dc0fb462b8ab2155428c85278072376c0fa43478caa2b6429385231d061d543138553007201fc070c00b03620382035c005113e01ac60a80d30caa2b6431586510a860d1c44e462b9342278c6c08934868f18e4232862b19520d241a3838306961eda035c0050ca201ac384461f80721a0c4e340ab8156326a278c603081a21dc4ca42998616021c14c86b7137e220214cc30b16c6238c14c8b0b09e10a66471841516c604ac6768939052e0a6447444f19c6613c454945df82561e021bcc603061310344fa888102c10ace1c8885882c305844ca40f191f60d84078877884670c241328bbc81fb03f411982b306f113ae12d81bc88bf02142af84f8847300e404284f881f305cc44086b7061603e44e2801a83d3117c2de8173047207a400d80f910bd07a626988810d6e1acc0f48313138a1c1c3828bec84731c1c11c845e894b16f44158859171613aa11cc6b31102134c25285df0b7a1c1411c882b10b22e2c6a284eb87221b8211cc7050d66220426984a50b7a08e433782df84f60b046ab83911cde283a11cc2c1110221044668c991eee0b7c13b82051172269444289370abe08e2252c5bd03d2248a22fc1730d66117c4d7889688bf1c1c22f8848890f0e443fd880512aa1c844d989830dde0efc61a854b0cee1cc222fc83302e6006c07c885f11e6225c37482df02e6006c07c84d509a6220435b86b304de0e442438f05094a117c1a584eb065a2ae4102872507ea120a275c5fd12760ddc0a883f5148d12960ae8169116e17f449d4487872209bc16f836104ee310422f86ef02ba19a4534889481f3135418580f888bf09ec1c8899088331c9424142cd840a0ed213bc2ef11fa0d8413b880083d3182c72741d597b221e20b9c70509aa134c359817309d613b42af855b03aa1c1c15686d503d20b346e441e989a622043598e4f124507560ea86050c3d07560b9855b0abe07a438381d483d305cc2ad855f007213b427584d509a622042f888291b021a1454981e883ab1c1401c84ed0a86135426988810d6e18546e4823903aa0b3618a8e291d3508e626884d5110221346c089e31b6a2ae20eacdc903fe07540ad87471d8e2b1a0eac37705aa326415286f5101a202c3bf896903aa326422f8a1d112d05ce38284d109aa134c44086b7047205cc16686950e0e18546e4848709f233ec20c84a5006a00dc2588725037a24d43af815b17920ed23afc7b903f21d1c1a18ac901be05642c1474790fa1d1a243c09117ca049c734834313c6121c3dc8747924a2efa34ac2cd02e6187e30583eb8e0e248a166c705047205cc26988810d661c1c36a83151c9e107215dc8810d6e2f7437782050cd2120c392866084e7361c45f417384721c1426a88810d6e1acc3a382bb0e0e1b5416d8315034e365c44f866902e6187c34a818d052605741f58341059905ce44082390d660aec36a8315034e365c3348705113e1adc00c817305b61c1c26a87470bc609cc0f1815d02a20fac48f82cd87e20b34413885710fe21b43c388fe87d721f46ff83ea859b21241b0875e8577135411c87470e0a22042fe860504a61c1c44685cb03d2120c10283ad0f36) (ReplayFast.packedGroup 6 0x7a47bb81f71362177407f80cb059a0c4415d82b70b7637b466088e707963dc4279855b0d2d0b361a58833112e1ed442f42bb8d6e134c440817d056e0dfc5df41e98622021c4bb8d290cc623d20cac98100fe1f844d885dd0e0e0c44382828f032a021c4bb83a11a52288c4ec8cb50706001c0aa812f12a60d2c0f488cd117e1bfc46241e99f8e2f7440888330e4209bc1de419580fe065407f82a4832b0a3c48a888102fa081419a8b3305761a5a07fcc9914d603fc419889704de0654752885f1cde22641c88a530c7a141c307419590c622b47ce87c514b903fe07f882d10ce21a46bf8ccb032903fe1c88a6b17ba26dc406863d0efe282445d8a171075037606d89b10e0e1c1406e83eb0c0a0a640f480ff059a227a0f4c29913621c140f486850d06172c22f8038859b0fac14c80db1362181438280dd03160a3c04d88950c8a20cc42f889304de0e441728cc3090e07a436e85a70d0a0d2c166888083d3169c440820508322cd206ec7070e0a037420e4187852e154206ec87301b61c1c4d887050c0a0a6406e88cd117221bc68e884081bb036c4d883110532181400d80dd02a7217c172883281bb0a6430288730e0e1c1406e8d3f116e219459d847d0f222c3c3bf815281bb0374137883f105a251c40087fb0efe25540a989f281bb0eb404d84dd01ba0d4c1fb8351065a054c3bf8791101a0efc4c1839918e21cc20a9c283185a2d4c0c8806f125e13d405b8579027213e42e5884c81bb0ee43c8878f0f1a1dfc4b4873f12aa251c436828316a62a5408b80dd11fd036e38380da81bb260c21840db82a6036c06e86051245037606d81530c2a0a6438280dd10e60eb47828187117221641a78840830f2f643ca40dd8e0a036c0a98615053207a400d85dd01ba0edc16f84f5010a186c6a28391030e342409e84ab109d061e79c8e1d1da6104c52085db04f2150c0c3461b90ca20b442186450c350b7e38281e902a6036c30a829901ba0edc2ee82df10ca19143c043b78e0a07a40a980db0c2a0a6406e88b910b209dc42042df85b61c140f4815301b6185414c80dd01360edc68482df072204f4255c77b10550ede16d8f390d72104c13c84f30a86157c70e85db030f064450840dd919a215c4368f39082613cc06e84f681b7054c0f487050e0e1b543eb8cf5030e036c46681a31f59036e382809b03d2054c38386d519ea1f5c0c380db05be272416d84ab076e1e02255c1a30eed0ede1db84ab034621423bdcafd10a512ae06d813d84f604f216fc2db11721fc442788b7095604f61c88bbb11f5036e0d18d5917da036c3228777106e04f445841a3845e3ce20c3c2db10e635741d68f051d6e061c61986450ef5061e400880512d21dd439087f712c61f0a0a9c1a30fc233d416f822f03d2061c49d81530d710b7e38282de83471f8400d81e90da613d404381a2894b21444218d450949068e38285fd05bd036e06d81a289eb26f427a442d8c7a10b2339c67315551f6602a86b88f571afc49887e9122e012c6fc8ba08f531afc14884948f3718f40ca4795909e191461988010e3a213c41585f30f2a3c1c42a4795900a1c8441587951a4a210a3cac8050e420c743748d5910560a6475b825315151e1e4038c908f03026c1898311105a186c3fc477980a2012c05a475f8abe2e123abc3951b790da629783688e4f0d943778727102203a43ca4269850a09a23aac74709ed0ab63a384f709e60214156474791ca220239cc7390242001a39ccf950242002233ec9ab0cfa312a38dc67d12991bde1c8871a8deb152c1ca86f083bb1034359806680fb03340ee807d0b691b86182828d03660b444a2812701251a562fd8a648d0f15344be46678bd2246c3568a128c930574673413d8cde04f2315c9e918f1170635685c1058d04f6177827b072204f230dc61b11f516c633789ba8aa322046948b6303522f42221c987002e180c2068551088506060c0853c8b53157c042898886bb19241ae816b17d6240a2b8c395152114e633b85388adb1d8c0cf426383f6141c36d41c385f2098a010c021038502ae16e80aa867f0b0419f45278b0a21aa28ec58513351356092851c885b17a4633440f8016393a14bc2971389034614880d087e30a344e5422f89a608ba1d2c2950ccd0dde146887a81bf1a0431740cf91be3c6a006c0cf00190326064800c81ab0354006408d811a003202fc05f00190186030800c80930124006405580aa0032025c04b00190146028800c8013002406f4007800e037a048c0070121024e0038092868f225c4398b77085902860508a5681f30d4c43940a18d661adc26a888109a6028416a82d30b420ddc71f8b3d13821c1407c42bb982a24da07ccdd71275028644084d50d6e001404780a1074634ac0aa8db7158d028607c8881010e18b4439808f09aa021c276888109a61adc26280a10e02344c79f8df50d0e212415d889705ee09f461b8898857720544108813104609f45cc8c36814322041c183a91c22206c424889711ae0bcc13e88e1069a20643fa80a10f2903e644080870c5a226c58680f884e713e427b85710ade213211fc17d110103c6328889c81970334328863901960acc0788705113a182c35e823f19ea212444f88970cde23ec3fd89550dde0e443d48386847f3004424889f0dee217a0bbc54510c504fe4aa84ae81e3))) (q (q (ReplayFast.packedGroup 6 0xd5c11087170e661d2c3a2875b0ede2b4c0bb803d02f6031c28580c30f12055c06d88910ffe2e445d5858f1be2225a0bdc02d07122f5c765417786b209f41938adb04862f5a0abc501026d051e07f8788826f03e444d41038a1613340a18ada81ff088470d80da81f3017447940698146177a02ec96913aa1cfc1c58e9501ca23ec23d8ecb04fa2e4c3b9835900d200f4399872f0e561d6c3b787430e9223f407c8a6d05e2017207cc14302de2754072838b1ce22d545eb878d005a19dc4aa80c70a121bca034c2a3054e0bbc0a1873311fa01a206dc599028d03261468d2918d22d62062c2b9056a1b140c4409f8d6e33a4440407d8b160a2439a40698eb605ba031c08705b22a4c0da803911021d7a027c0630d7e003416f8443002e180c686841b113e01a433483fd0baa01f40c58549075e24c402781b11bd6187c1be851f0a32111c2c0812c80fb227c031800d05be110c3018d0d0842227441988911126225442f80c5072231da034c063001a0b7c22186031a1a108444f889d00d201d44198891018a225203ac6ed01921bba034c89f113a2c440c58873075a2504405881112d21c844a38353031d018e20e800d8c12025c031800d161a0c5403483090b5901a6383800d00c6025c00b80f91092227406d8896801b025c03182530e0e227c006806903162274424889106c22264449863d01fe31fa034c89f07fa10ba006c07500c6025c38386090d7a003403f818b019a01f41bd8c7903b201a465187b902f627a41f386310056147c2898685020604dc30f400d80c637243838075012e018c30486bd14c20a5426d857916be18e40658c1507c6003402883a50c3e0e841a483430c520d2c07d8b4b025a0fcc2a183c304a622744198891103609bc36e8801100a1ecc39084e9013e0f0207fc80b12d21b7444e407580c6025c18a8b0c80c7025c00b87070c12227c6868b1100c60ff403a807f031603e443983ad147e203440588110efe25a439080ff046221b207fc35315a60ee4137883a80eb018c30487071a1a025c00b807501f20a9441988970bd203fa07cc609092101d6383889d113e07dc03a40c989b20e1a03ac063113e025c3048d0d0672202c4b48075113220cc29588110e42203c3ef801707fa2c44137863d15a60ca442f86a5069603e444b8391096e0efc222812f0816160c2b985df024a00cc1a2883111e101d651a889880d71af406684350a91018e3048d0d03c2106c04b8b11002e227c03a806302fa0a4c30f803500d6175c5a581570b5613e40c8866900de0cfc42f406b8c121af40be85b500d610343d440638c121c1c6868075075a21cc04b801705660784586841b16221af444f854908f2101c206840b1b360c9403182bd049e061405d802b019200e4342818d148e18c40c88639039a05dc457886d05061b420bbcb11070a05dc6b140638562018c60a85b4849f005c159841b049d0c9635e889f06960aac2ab85b90b6a10ac31c8c1501f6160c2a187b71139093e15e818513d200ac237857b0b02040a03ac609012e005c1598d0d03c2227c0c585a7098a32bc127847913720fcc203805500e90ace26083e7088d01d620d8caf175a0d0c0db83831b1219a4377880d0f6601d40fbcaf1112101d6448881b10be01d427441e18566182435e85b50b6606140be81f707ce00ac1f1872503c232bc0068a2883c3025c38382b30c121af42da85b3030a05f40fb801703c218c4115c4b109ad07de03f83cd15590786439889f03d62e0c6ce8d05162207dc1a9883304de1f947b98782812f1c1c30486bd0862025c0f082b300fe16d42d983e707c6144425589e9191200dc1e640978e0e10c430485af012e12fc051822b08161a0c25a40978d7a16bc69a87070b9610c43048325148e025c44f849510e63c146ae83ad17b20d4c41585ed1085125635e818b05360f3462381b6864b16bc3048d350e0e10c42e586bd02ae101c3f382db0cd21a1401c8139092a062c1928f38892b227c217c8731e0a0d4c252432589b6012c5af8d6f085e02c20abc6bd08f2175c5a585f102ae25c419284948b9710c43048bb3081a16a43418e268b5f1c1c21885ad8c121af4159807f0af316d42d987b907ce0f8c25545518cf619444f485b3079a0f9c1f18037191212aa2a4cca31261106e146841b1bd9141e79d891889eb0c1414686e10f5502160428964895718c431a84ad08cd12961c58a3f17b22044415872116b5127e3c386a6890f175c0aa8da288fb0d041fa83b504b6175222fce29068110c644e8431113d116e1c88e71136a1bba218c4191a6a217c44c863d07221bbc405896911f6279c424441987fa23ca1fbc5bf1c29025e2dc814f012d065644085d3032a17521dec8870cd622221dbc8bf0cd623121ccc5fd0b650dfe3368cba86a3181c4e8434f80ba000454043358c0e2662196c6750a92295216fc6bf03c10aee20682ba859b00a432d8d36857723e42ff849e83d32dfc04281ab09e506560d88b7c81bb214441586e90bd2129206dc899085a20ca040c0db1362177438383110e0a03743f089810b5a006c03f819510e607a47bb81f701fe032c15d84f5059a05f40c285af010200ac22d83d707e60b7c334866f0c6620e4433835303d63e0a16fc941101a282444b8e6f0b910b3606d870701ba1f844c085ad00fe006c0ca88730e0a) (ReplayFast.packedGroup 6 0x4d611e8308809b04a4026412f8dae0caa085c69d0ce604261dc810b0781014e67885c50e5e0504626402d85f617e43ff826f0fe61fac3fa87df12aa1c84083810900a60ee46bc83bf005a0d2c36c836106a61c4442f89ff14ca1d343d78669093212ec1248c710262227c40d884910e60a341818d990f320e8c16882550ac504362ae8d9880a70bec13787ff0fea1c8408485f90fe61f7c083897300a62ee45fe89ff0e221b643a683c1021604d408687af17c2125c12381930975043617d826f0ffe1fd439087f30fbe17e4084805313fe1b641e0810b020e2ee4388874d026a026c0978bfd14aa227c55384b70a5633ba084c3651f45014e1c185f905f61ffc3f987df020e09bc3fa87210fda25a4029802f02160e541e0889f0db235dc33484fd041a2242083c64b118d014e125838311260bec3ff87f50e421fcc3ef87ed12d217e40e7838701362994326863d0e561c4444c87370ce60cb444b889f1cb61574553402d85f61ffc3fa87210fd624144aa87f30fbe1fb43c2896904de17e41dc8d79186a0efc36c89ff14ca11d424c88931aee1cac388872f0faa1d34124802d18e20424086810700a60b243578147032e143c226867e84930bec3ff87f312e61fb44b4826f0bf204d41c382490325073e449852d0a5e0bfc1c38a650db219343ae8711039d0e1e34d84990dba1cdc1b1872a85ff09bc5dc89ff0e221b643a681f3826a0f020c9c2ff16e102fe297852d095e19bc406880b101e28244b4873f0f0a1f7c1fd819306b61cac05f87690f4a1c2c287828b16a207cc22886d909261a821c2c35706550db613d8bde86b3374456e81810cf50d560ab888084c71f2c504880f04c60d521abc705113e01fc44b835906ae0db442f8e6f06f70e44055436d86ae20cc35e8705113e0a7c1bd85dd0c12372400d866f085a31941b68295113218e4040830b0d720a6c3bc83cf07aa141a1bdc6bd19ea0db640d86bd0e0a0a7c0068dc911060a5427f86b902e622421abc6bd0e0a227c305866f06ae0a7c36b83910dde1f5c6b643598dae248a1abcc0110bd0cfe1c8885e82870a340a185490366341212ec0cb067d01d609c8083016d006644f82330032106403a41bd914209dc41a41bb837606f4275825d16690d3e3828160867f26e410287fd0c6209740de427384e61be427c40cd80fe062c35e80cc86230c4413e42df84aa06e2066c0cd05be33041cc432b8e0e2272194c0d506850c9e37a87bd11dd04ae0958992864b0954418431787462cd2184c8c9118622f42c6866b0ad50bde77b818685eb00cc1d380ac85df134c36442918d8a0a4467442df819a18aa159c76b11dd098e31e87d11002098a158c0f50e710a9e38a856c854b151452a41e785ea079a14ec307045b3e6c16a41e78bea05a428a41e583ca08b40f342978cde199a149c64504de3182143c34b06da244c551427d851e0ae415b849d12a6021402380f3000e002403042658cea23ba129c62d1371093e3dc8a8e8463014479c420d8aba1c0208ece3f0df61bf425a40fb823a0dec07d8381000e2f9c167820c84430e8c14e8996842b16343378f4f0dda20344058a090f9e170c24d81fa83d3207c28088a0816702cc05881d1062d078675b8d46839b2b4444b40bd903602f442441b193c22922070c60701c1063e6f6818e818b1ce427b404180560194062403f8e7e0a0c47f8b1b072e2d4c6188117094201ec0188041007e1dbc3c48a950656085430e418f80c203120c6c5f91069061e10386ca82f71b14645417792e2175a0b7c40d0c0e1d1c47c41678c0e10341564161930e013a0afc2fd11c1055e1838296829f17fc206899503ba175c21e85b9029e129c4408210828f0a1414341438cc60ecc12f8166826f0a340d68e150602350207cc6791aa20f1c3074085806600d422f83b480331acc30280190ba61a0c10886050032174c33485d703220994382889f00ea202c4b4815e80331aec38282651abe1af430280850032227c0a186690baa064407c818b02de055a07cc873113a03e43be8a4c8117202c4b481368033021435985e30c0a104c20a8161007200644b2808b034e1b3c704408584ca1c142f18605028e17540c88d5f113e02140af816f90021dfc68f885e82bf1aec6af86bd02ae062c43983ad113a03e47b0877d193621920abc137115e21b4454827b05ba1b42042c08516f9051e35d8d5f0d7a227c3348683007202140a1c075101625a444e813791fa225203ac07503162502042c6b3010904462dc83cb1275040e59e8e4c81db220420681e881cb1acc440814f0b69038e037898881b70c040c340c78e0a0032061c67b01861b0432885b313d2154466040c38d8231ec0714043830a1b142da403d81f2226c0618969007a3484322836706b22b4c36f873f018e227c0af804301ca2b6c0bb8143189a1db2021c9691a4219141ac86df08f60d9c569873f04fa1c5c39980ff0e961d6c3b7878902de05dc02181430221031e4b483590dbe348423d836715a61cfc3b9827d14da0a9c17b80ed0e2e1ccc3a2876f069d030e4b4835901f200f436f8d2108f60d9c569873f0ee609f4297889b113e1c5c399872f0e8a1dbc0af80c314da0a9c17b834e818725a41ac86df0a5e348423d873f04fa040c0a3403d8e7e1dcc4b4835904fa0c7469086df08f604dc17989430546)) (q (ReplayFast.packedGroup 6 0x1b5c14f801b069e220c027881b05f2003c149826f08a617ec38f889507721e443c787930eca25a43ef8a0512ea2b4c0838141113205c4066875b112614bc399404f8d7e020200dc6bf065620cc00688730dae1c1444f889100d60b6c17282f910be206c67a85dd009e07b400d889900ea025c03f8897112607dc1e180bc812f0cac382800d10e60d4c44f838b1302050c44a81f70c8a1eda035c32b112220cc38286d7012e217c035804f1df501ae146832b11221c1435f800d10e60d4c44f838b19ea1774149826f03da22541dc8899130201ac3c68897027e224a04bc32b0e0a00344398353113e0e2c04b82930f6a22544c08896812f0a0c160889106a60e2c526881b0efa1dfc4b4873f0f22203461989751726260c2b88096817b19bc05f8f66812f11ec0e1409582a22022045c2b303e10036479832b01160034558408b812a217c1c88097011600345ee4097901625a404a885f07221ba40458097001a1b6c36e80ef06c6062c517889311322244752860f0a5a11345a281470e5d025e04b808b07d5025e0c588930116003404a885f012e02f4382832b113e226444b8ea5106628bc6b08263142502f635e808b012a02f204bc6bd0116025404b80bd8e0e197c1184097961a025c04a83150e0e0d3a04bc7e10d7a1c1404b8080815712041df408b86561c1444f809510be0e44045800d11321064377863d08b6203c42487df12b627fc419408b812a217c0458849001a226420c845b11e5022e045895b1065022e0e085fb0be6220c0638894801b022c055832b0e0a227c383809510be0e445da82db019600340b089ad109202f413d84f11121032e04580ab0bfa1af40658081045e068c49d823f02e5032e04580ab012a217c0c58893176a0b6c382889f07220cac2fe81f50b7a1af42cb8891053631dc40688110eea1c840e5884914920c3c0db40ab8116025442f8705113e062c44b80ab1066032c12e81f707220b944d9880d0efe282414b40cb876a0caa055c08b01960cac60483b481171c1c382841d012a217c382889f065609dc1c8895b109202ac0c88d970cd2022c377427786562254382889f03161c1c04a885f10660a6444b839104ee0b9414988491abe0d2c524804f04fa0a1c369829b03ea06de0db85ea85331c1444f870711a907d61018c2f11a207d2143c18b06222472140c077170d094e25984a70b0503160fe8341068a32a479d890d07a203120f3c845188904be01280f50b4904060808380825309d40948d98817305540e78ac6812b02540f386bb17aa357c44e8277106502560978095017208c614388488173025405c818b04a60ebc0f3830506760a046c78230850f0d5c44e409581721c14097818b04a60ebc0f382950d7222744198287060a212404a8277001a2252143c89d0daa180c2fe84f5012902e6382889f025e22740c580b904a60ebc44881f70786079c419829506160a6435c87e7110609bc2fd809519ea17f444a827d0c8a0d2c14386dd065e200440189770f661f7c03784e9084a1a5204ac833109209dc44a85fd01290a661858705113e04bc0c58253075e22440fb83c303ce224c14a8cb500de225c44f8833083a09bc257866f0bd20034406849f11061ecc21284e884a71c14097829505320c141a7808106f2094c20e4379825e227414a80b905320d3c04081e710660c145db826f0d720a8c5da8917112a12743228286853321241c2829906f205cc35c40b98e0a079c097889d10660a5444f80b9076600341bc841c876b0d5c42443b3910622641fe80810c7a17ec137881b13fe319455187dd10920d2c3b283050c920ada05cc18b03ce04bc44e889f03ee226441980b91092013c13788830c7a17ec56240b98316224c097889d113e224444c863d017231fa14dc18b05350ebe26d8ba883cf04bc6008705046610720b4cacf0c6a18c41da84ad08bd03ae0b48c2b03ce0a8407582e285030a3416a8d111969064e608828103250e660438b6311022a4c71589f685af0a34361837507e23acc15b403f86060a34361837507e20b5a000c983050600fc000807a872f0ddc71f80870ade27021c7c6c50c8107262fc81c887130a3c18183a307e2265c39c82d2870f1b0435c435585021c4a184c5c50b92163c1ff42ff9102081449b42f58f3236641018b3c8593081465e42bf81ea001a092c12505e908b61168e3f0822176a138c66f0d5a09fc140853904e2170a158c1b312510a8e1468a49110206cc102892f08bd0a160ae817f120614f431c8d1884970d545b140e381c6276a124c3030ece08360238c5483c30a5422f81cf85620d220e5c361015609ec785419389961e22093c383178d048e1238a3c823f0e3c47740b78d02396c33082030ac502ce5138285058502be158834080d3164438940578df6015a02fc88109f5015e2ff89951692174c1ce8dd5034e101c093811f00ae1adc025805f032626b4059405f8f92323c02240578bfe174c2038e59073a375408f81270bfe174c2038b49034e26540348005032626b40e7805707ce10ac059805f0a82160a02bcb490bfe174c1ce8dd5024e047c4ca8193039e26b42bf80150246101c0c8805700b202bc0e580b6815f0e9c6ae85b7109218e40f082a308521dc448282be80af069c02b80af0d6a1f1a0e7c9ad080e069c36086b9009202ca0c9c7051ef9) (ReplayFast.packedGroup 6 0x17942e2400d801a15fa06ac00d07d903360068f78817f00341e240bd801a23da022c00d008902ee0068250817300343f140af801a232a056c00d063102a6006831a8147003441e409d801a230a04bc00d114d024e00688548107003430b406b801a22f202ac00d116900de0068618805b00344674029967a22046378700802f003401480170d8e0a5400283a3005a00dc03580b91a56005c3598303055e013c4cb8221024200e42588260806f00b400b83a3052a001401b81e104aa34ac02a808306060abc1104083801a00a4363801680ab001401683a3006e078412c810c805b00b414a83a305b2031c0d680291a1201546cc8669010322544a8883280ab00b414a83a305b206d42b1402d852a0e8c16c800500aa0034016802914e20a541d182d305b60b640c880ad03720c0468484d5009e233c33480bd01021f444008ed1069608f476487991cc607ac31088ba81030034504871d0d960942016c00d00520a541d182d305b2005c12a8341055e1b1a00bc3a3052a001400b8033005a0b642d0825506820d243ec80f5001100b600b8037074600140f082591b32157400b82950d7200340148005006e0e8c0f082591b3215dc12a8d2b03fe07ac02883cf07a613b47a18ba501520c1c21f8b1d1cfe0ef41db81bd09fa04d200bc295074602bc1a1834b005a0014035809303d600a400b809d0cd202fa00bc295000a0e8c016806b017234ac35c80810052020c18184ed1b32005c0518038802f003400b8dcd0962129c309844503b5020e0068295000a0e8c016806b017234ac16d80930d7202040f581510636020c57d8dcd012e013a057c295000a0e8c016806b017234ac16d80930d7202040f5815102421ce457d802701e6373478e80bf012f003401486691a12025c09a88c8812f29c42e787ed0f9e188441d88b31856214a040c0050102265c04b873881030e8c689830709da36641808295000a02e4049815103f203ec08080810147023c26d409d801a232446186431169025e1d18d13060e13b46cc8295000a02e404981510242090407b808184a62bea035c0ad012e02ba016c3a3052a001416c802d035a069405684d50fb204bc004402d852a1ae414a83a305b2001401681b900ab055404e84d5069100b6006829507460b4c54980ad00aa00b4104834101ea0e041818044809b1304220402d87462a4c14a82d3005200140128009024a36643348b1d004a0c0c5d08b1480530e8c14a804d05b200b45638799132e0954571809500521ae42dd83cf00a900a60168799052a0e8c02682d9158e0954104802500520254571899705a6001403584d5041e002401c81d303a216dc027822b07d101ae01682950746013416c879904aa01ac01c868b017d01ae14a83a3009a0b640168799158e09541048029000a00942a086b3132e00d40358125023611ac6cc85d107ae0f8c6fe402d852a0e8c02682d9005a055412a8337015900b614a83a3009a0b4c16c8081046e1994245802d152606b405180bb0b721b14492402d801a001414a83a3069203d404086390696013416982db113a33fc36e8301100600b43ef88c3117a1e6c41e40a3852a0e8c16c85cd036a013a040c04d052a0e8c04081d306960b4c16d80cd1139020614a83a3069203d402682d305b200140408567035a0c1c0d284d5009e002401c84b30962015427d80ca8103003414a83a30696013416982db113a0014040802d118620f445e863d1991020614a83a3009a0b640518349000a2a4c0da80810072049408d80d507c60f9426185570b05028e1d18295000a00d401b809d03721a2c0518d9881770aac127404d87460a54002804d039e0d02026c00d052a00141d1804d012e096412a80bb06860d2c6958d99113a157408383071ef9041e16d80cd800a031c016c1870fda25a401686de819700347be40bb809a001405d82950746025c12a8d2b05b609646cc8543113a224c374855d1632108c06381870fda1e14286802d805a20ca063c00d1135029e35983cf0b75025e0568209004a1ce2026c3a3052a001404981ff0099024e734809c809b003414a8005074602e4695804d0606024c022812881270a5400283a3017234ac02683030d8a158c6cc815103f200e40498e0f195e094c244848d0b75024e4cb8047052101362b18d9903f20a5400283a3017234ac0268083014e025c01c404d801a07ac2b1824d1b3205440fc8295000a0e8c05c8d2b113a0c6c049800d052a00141d180b91a560c6c0058df50d16222c71286010442105c0f1810108660132049c00d04ea1a4c09a80930962076c3d8860d15e615f205fc5631b3102f6006866911920e8c14a82d905a606445fc82db0d1622fc61d8470813b0d0415f8348812f094c0808159000e265a040c5b70b661b14127407f852a002c1d386c505de295c22783cf0b76060c6248d2b05560882035cca9065101765be8e52809f158c380401b8ac6396a00cc00d0e11003e0028892801b003c006884912b60cac36b870517361072006c00f065600344398705113e0e1402e880b0036206c18987e104662ef444a885f0d66006432282dd0279006e195800d10e61c1444f805d0f1e1df41a9838b05e20eec00d823310bd006e1788b53013a0912007c00d10e61c1444f832b1066003c39e8848801f0cac419800d10e60d4c382889f0716)))) (q (q (q (ReplayFast.packedGroup 6 0x19d433782410e761ca43cf81310972191c13283dd14ca1624200801082630cf4725813101f720cc07d881a836722545ed80bd028f03ec41940e78cd219bc44b885f0de2150c1cc80bc80f7240411f4001910602fc1748f170fda1fac3fa8955120a1c8457c84dd00f621cc14181170a06000203dc66f112e13743df8895110619dc33a8669017e164c0d9853d0e761cdc3b081b7028e080435584cf099a099403d80b302621a7417180e7077d051e356827b028e21241ed86c316f108061618789041625740e08036836f070c0d7c1b9036e06340d18dd1005606bc06982ec836f24d410040258ca21b0401281b902d606dc0c68dd08367041437a81c3037205cc0b181e103520634069803912023d94015405f9132017c44f416b83721b9a02fc28700be05ac0d980c683bb18043a0845504be07720d9c6c10366177436684370bee21c44f8880d0eea08bc49d815d0306275c42341b38cda1fbc191885f101a1c7436580bd05f60bcc0d9883282d7017c063816b113e2be405e80bf0cda078e365889517b61fbc179883310be06ce06d884882d7227c3f589550cda0c8a02fc05f018d058e0e181b902e6078a02fc89900be227a042c6e70a7a14fc042405f82c61b040d982870cda017c2ee86cd086e17dc2078847110224a453082f304f232a442e84130722205c712405f82c61b040d982870cda220c42487ef05e6217c3658a550fda1fcc3f587cb12aa2f1c02f8119112e3a940108789098a29820b1c89f017e06cc18e808b85d62254424858705e61b2c4fc87ed0fe61fac0b581630f9e1f7c4aa808a83670a1c0d9820d04ae227a0fbc7ff04de0cb452a87f30fd6152c3ef895503ee2ff429c853a84af19b41b786c30fde217c122883305f61ffc13787f30fd61f7c4aa86a3178e18e41c18d1906ee28a429e8047162906ce44f80bf03660a1a124c377034906ce33682eb112a1fbc42f812705f60bf441980db1035049e2c3828f06de1b0c36589f90fd605744aa82b7024e092202fc29514c224a457a81b304ae176c33486ef14aa0e0c2a1805f05270b4404380a884af1054277825685231b04530818b052a06e44b786e501a60d0c71481cf104a041a106c36f0bba1b3421b812b027e060c036820d162d097612e822c850f2be4063408b93fa2f1c3368ce10232022a13fcd1b008e2c5a0d7c18b035d09f62548e5284ef3c6c1c3427584fe0d52138c35f05c5099632389ea83270f7c0c9426385fa3702130c30702010976069896e8253378c2f781288117022c499413381aa04f4016413187720eec098813283f3079431b408583f20c84042800684b7094412742579c522a4a066c2bd02f20af40bf80cc84ab09544528cdf10e9095663b8c7f120d09462a28338849f22944308391178d093638a8762826704cc64a411f871a047a0d4c1a903c5091636289a88487080c3448630836f3dc46598039031607440f140258352009465981b6848319dc13242378d0608da11fc62f031a00aa0d3c55b082a24bc27981a7110108f62c2866f169d08ee346839c846f06a431742338c961c420dbc1b7031606a40e781e2840306e4100405f9526017a118cf371ae20b4a0ffc60d14f2220427b8ab3011906be0ed81e081131adc44081ff1ef606bc5d18087011106f6181817a8113034404480a8836f06dc0de802a845b06e468c422b87ce0dd2056c2b9057a060c056422986061c8c06442018316078a0eec1ad11e1022e121808a82ef17fc0768b9f081a07740bb41b58d8a146a04ac953175a0252019c033012a02120d2c6c306de32f43b3804705720af4180849c823b05cc5b180871e4603f60e981a500710106452863b114100a63818201002e18e442481b50df600a40228d0906060eac37d83a91c7e0a340078a5700da37540f4822d059e37bc02583d50822029c08e818501fa12f4020422195a62262014c3a91c7e10543ed80290bb506d6424828d036a388c5f487011b1a222c01c41b5909208840da856304421c043458bf9089e032a110c28d05a20c0c02242018c72212414686810c6208840da83a91e6e080471783030195088631c86810c62037c7238563003600e46cc84a908c220946ce8c890bb608a416582b500c20112107c23b003508262d985bb0c1a1ee20fbc6a308ee1a9a0facd2904b60dda0f6cbd1049500862f38270803b00740104025804a128a003c505000d0026282800883d3141426d41e58a0a119a0f1c52111250786291889283b73b6444940d381a6224a06cc0d91125074e2b4889283a3156444941cf8aaa224a0e1c553112506f629b8892837314d444941b78a66224a0d4c463112506962b2889283471194449418d88ba224a0c5cca3112505ce268889282e3046c1a340998cda02620b0c2950441056636082cc82ab0bcc1ae41438bc2031a002c0050711050678d829c81930c0c064413f861a274a097c30305ad015e0978056827b181c1fb409f8d66027a09ac2dd19ed04be30385be82571b144ee401f8d86007a094c1e900a9025e0c680968087195402141259156031a090caaf00d5046e46b80c68127236c049410d82ae22044714101802a040207bcdb3025603da083c5251125040630381ad019e0d440f28c6d153103ee043815711022d8c4718bd103522dec07b825704be3c6c1e8863681ef021c18382d481e7) (ReplayFast.packedGroup 6 0x23644a894b00822244000808d0147203438e8bdb024a140478b80a4811b04940468545165621ca046c5710cd2000412080a3053e0bcc46e87ed0fd621cc6e4808d066a217a051c0010ae2090443988491656150c05182fb05fa0ba4052c8331036098442f40a38d860e2c0dc866911ba1fb43f987eb0fea1f7c3908cd3011a217c19a883304de02ac532408d920a0a0c27389ef05021e22020c041018d02060c6848e80f7052c0ce4041811a00ac09288951122010442482f311ba1fb43f987eb0f962554648854f00f6073444b80810b85027646e87ed0ee61efc39b80eb198a289c1388c5c81031bb429c84e5032501064488895024a023401586c3051e0dbc0208081192215142c2880d14aa1f0416d82fb056e0a14419408d80560004334866f0cea19dc04688951122212444b82f300f623742a284c70fda1fcc3f583df12e6255437a89b30062217c3b181a1066a02664198dcf038902363378081805601040008125112a224444b81130dc60204406871d11ba14045ed8f1705b6206c419810110bd02062a28c7713660e0c0a3885e80830dbc36181b9045a0104387862901a6254a020c36f051e1b0c0dc822d0e1e196406981af175a2ba40e78038805700ac0208081018d02160b988f88103227c44a85ef07fa0c8c406871d11ba078c026c2fd103501060158001009a227c06388ab112a2264210863b008201561798848809b227c0158001009a031c44a8899005a108431d804105f60bf431d8a6b005a0c8c439889702a220cc40d880d0716005409787c11aa213045018a62809b031c175802b000222ac44c88950842010417d82fd10660544130881a808319b43658a55124e301c3f687eb092e11cc25d87cf12aa1eb41bf82550f4a0f22015c89f00020104015804d063a0334063404d863a01ac06a804d013a015404c80a280d710340b785290c0e157c5e8822f0eaa0dac6548f95011a096462283488057000402086c3051e0dbc015802d14d601ac31c80c7045a02144e687ef1a4d01ae0008041005629ac347802d14e2137418e8421010202740358215014a2f1c6a880f9101a202c40783ff14121f3c3ef879d01761884136876b180502961c18127015d02065388899010222c43f7812910c902061b7828f0d8602045e3880d0f821c7448186cb02ba3aa2040c36f051e1b0c1c18cbd024e07ac66c83310fa21f0438e893f11c20574469402b86de0a3c3618081076200ac62a82b704fe02942d489c316fe3984440402b81020ec41b7828f012a08d4019802b14961304245816315de001c30381888253049c1c1839f0742183c6a88bd1007211241f984bf0969049e147824881030dbc14786c31a3208b42ba8085110223e2020c04101010336016804c81030c7404080c6811709840654081913e22542f7804d81162262020c0c7009a020468c822d0a7a227c0168a6b06de0a3c36180cd114a010445087ef10c2049c16d82fb056e05fc41a40cd8a8a295416d82b702fe04a2040c89f009a29ac31c8a71026e0e0c65e81eb06de1b0c44c889502a202044998f89019a1f4209bca7106de1b0c44a815101023ca47c4880d019b1f04142404d809a346429e80c7113e0334094c2eb010103361b7828f0d8605fc15b830d019501361b7828f0d860004066889f00aa01341c180af197a38540d2849d11b1013604e836f0d862bf4051804d0195033644f863900020334040c3fd010103361d8836f051e1b0c3038137009a04a413f87eb18aa03344aa809502ea00ac525824f04a2076c245818b09090136303828f061a2a7400a82b71ace025411a80610d22101c1f0804c82a30ff409287ef10bd000600080c682270a3c1b78112826306e40b981630042070c0f081a903460dc40fe80d90072076c654834104be3d22089cd190a7a07f40b440e791021b0c373853d0a7e05e467240118d860a3c1b780111492039c440820507e901ee0dc8131022607440e7859300f600e41b980d304062eb431b81a319510006000889e811337b40da892880231b0c1b782a2800300041c5801110e5017e0b98163034609da008caf900be004432886c100020e0c19f829514c20bfc440808900722cd41648063063d0046000838b00be05444398af907220e4c1ca83830021008629e81c302e6058c0f0818d01a600aa008c85f03660a543f687f30fd62b943df87730f96255429e814710920bcc01080630cc22cd410188810021008644a8155110602fc44b81cd0e361474010826511de1cdc0758711198a0d7c62e40638d0a1a0c118803900c602a404788ea82a3017c000838307160e4457c866910e6217c59a829511021984101801197a200420a3c2950d860dbc0d283f10e1d044e34286830226074401c400180be00040a886ef101a1c7405e8af9110617dc3658f1705f6051c42f41518ca21b04334866f0c5e18c4660896d044e14f456e8af902a2225c4948a3b05520ccc6e4400180be000405f8af90dde203438e8f170366217a098c1b90226164c0d741138d0a1a0c01c80d9020e07840c686270d66374a000c00100bd039e3618a49036222043928205090500465b180bc800302fc44188950002217c57c81b30fda1fcc3f587f50f7e1cfc3ef87a312aa1c8407388730226004417d82fd01f5044e59586f5022605cc77a88490d86297a008c4dd0cee)) (q (ReplayFast.packedGroup 6 0x91c1f98719147a13cc3d0888107fe03442268624804b2e3c41c8bdd05f6255c3ff4003803e001c00e80110d82000430680650006194402f867b03fe01544f4840508122a140f2400383ba227c019842100060092019c2db04c6021c0ab8015021a092c05a89c3080a012407b40038bca29ac26e898b11c2295448381190fe61fac2a1858d0f96255412580f30cfa000c0914025971e0484012401f800e00740088001075a007c01980351aba0104031886f118224244204063801a03744c581d4808300d400680070002004400e801f0066194430680550cf60d2c0ae887310be225c47085e50fd62a1c4aa8b6910b100d60008011003a001c00f80330186177430681530d961fac4aa890507de252c4a040338ca22e7c2ff840d029e1a0c33d822f00420f9c0f289e8803f001c1d6801d0022165c000801f0066070401a889f001a357453586ef101a202c3ba871d0e7e1b2c049898b10ce21e450789d7069a299a019c3ad14e6054c53586ef101a1c744708032806b0004008801d003e001c1d687c905ce227c012ca6b0dde203438e811b0d95007e5cf85ff081a175c03384591102039401a89c3012219744b7853d0276094a003c01d00221b04000801f0ca201040898063063e001c0f38eaf14c20bfc34b400781020094328800715ba2ae429e853f11020312003cdd106e60f9c0ac800713c500ce41c8cd912b21ffa00fc011003e01dc0358033168501ae03b80110d820074000801f00d60a54015808d113e0a5426e842114d6022c47085e513161fcc52a832d070604643e5809503220a4c16c409586121e841c98718811b01dc00886c1003a000400f806b052a00ac210889f06de29ac045898b07060ddc3b38047013e295a045c8390bf207da03bc0110d820074000801f00d60a54015842100ee022c001c263113e070416084dd14d6225c47085e513161fcc196839507261f2c38c87a106123314001814d07fe170a045c2951b660e7c0f6406b82e62982015c5ff081a27d4494401f913e007c01540558d821b9c0c085b4803f000400e80110bfe053c11783e7195237442ff840d00d6121c23e401d8002004400e801f018e015461e80658c1a07ba019c29505b61b041b7807705720adc0878065012a06140be8033031e002412e401f818e007c44f40818ca21b043068a9f06b1007e00e80010102007c44888730a8a0e2c595898b0a02203444b881b0e3a008e1308186803f020400880230ca200743608001037205ac00f83750ca21b044398dc90716183453c898b0316225c06786b881030044011865100020094020811300c619a4448811b0549008e00e802300020ff44398323071620344c5871d112e022c0c34023803a0044011800080ef0dbc122402391320ff4448807710920204011854514aa17e40458832810322641fe8ea5112e046c470898b14aa1fcc1ca83930a9a1f2c39d85c307f609d42728c3680470a44011407791220dbc122818710661fcc3f585f904de1f7c4aa86a318fe18e4116401d8022000400e800d05ce1f240a9401d803a031a00fc4c107ce020200ec89f003e0eb400e8011000221cc42f898b0506225c2ff80c30cf621240ae834d13ae2a1c4c887710d3e257a00fc01f113d018e32886c10b2618c429e8209037e2b7200fc01d0022007c00040418022194408986c1000217fc0ec867b07ce0f8c6e8835919521ee40b4401f804a1944360889110be15141c886f11316203444b871d0bfe07640c383e706b100760088001003a227c1d6889907fa21cc42f8bc713161fbc406801f0bf21dfc41987c91499007644f801d005729ac42f811b0fdd007600885bd003a096c406871d030e032c09f802a803b000400885ff003a16f4015c3fd003d008e360816b037e076200fc8991122212442f827b07221fbc50786ef0bf2203440588110efe132439082e11c2e01dc2708269054e1c4c3a78022803b06e4147836f003e097411687670f9a2eb432d89850e4a002c23481068023031c008801d00560bec17e80fb1daa0046008889e804305cc0e184f280230044000802b003a008402086cb0fd6255419186690146252a010c0410d961fac4aa83ad163e25042a180410d961fac482894b0cd210344c485db00de0644679885e8023227c015801d00420004020801100c6225416086cb0fd6255429c832d0dea1374210894b0dde0e0c09386cb0fda1efc39d879f0ec21fcc3e581cd112e2124079878b013a086450d807a80c71b2c3f5895512960262008c02b003a000402086cb0fd62554008808d052a028c3348d3300c5028e20689f7174a22045e888f8811b00ac00e80110002010436587eb120a25540468b6b109e21942a1839101c50236000802b003a01ac008840d00821b2c3f589550fe625cc046866901330cfc377408d8bb6064404c40418bba00b406a840d034e1d1c108402180421964098401d913e0074063402384ce316c61a8022803b01040158001011a2254051802d003a21d4451838b147e262c40682db05e60bec17e82e91412212c41a881d10c2267c4ce8015025e0fcc0c884c10cae02e41be89e903be18d200ec323101a203c3e08a090e3a1f7c5ed88dd05e621cc0e68897028620cc065884901e6170c1fd812f003a0fcc27184df098208f405c828905160f643858c290b3d028e44880a30645) (ReplayFast.packedGroup 6 0xd4c35c8e4b0c7207a41c18c4905a1008e00180490f920064011801b90e6006c44b40138e22004a024c02d00831b2c3f6896910e600f64a3889480771b2c4b58ed0806325ec0014023872e000a00dc83310be301477240179386264a006c17314ae000a003c29f0007031c424804b05e601542cb800d0b7a0d840118003000e108c00d85dd0bf217dc44f800f002e1df43f681870196217c57c823b00ae005413d820f113218f456984291002200c02c87750d621f4c6978595009e19a43458039020a04e4058806f1a1e0db40184017801a25a400b8e71113220cc04288828037008c1798055001a1b2c3f6896911f639c431c8019002e226434080df185e006a003c02305e6001c01d878f1016217c1c886ef0d3e30fa01dc0070006008c17980550b2e00342de896913aa23ec1b3864b0d32012442f83910e4e14c2003c053011d000e01d80070006003401182f300aa1b2c3f6896911f639c431c889f002e22643408c2f1a2e248402e403b801a0bcc02a85ff081a00ec3ff80670e8e20ca01dc00d0bfe10342eb87ed12d223ec31c80e50575000e01d8003000f17dc4414003800e008c1b082f300aa165c00685bd0d9610ec02987ed0fea14ac0b989690ee61c8447d80650c72000c6bf403b801a008c17980550bfe2e7c20686690bae064401d85f9007a029c416403d84f60fe201dc00d00a60102003c6e900460154006803b075a17742fc85f7105e029c42e8871007a001a01dc0230dd20eb417986cb0e3a0872011c00d0076008c14a889f074602dc000402380d20bcc006801701962be43f68022807700ec034836105e6014c2ee806b012a061c03b8096812b0154006809d154d01ae01d806900a617e4035800c80d301a40068df1113d01a601d8055001a1ba402985f90bee01a4419874119b62a2422a405386c20bcc365843b0fda1fac3fa852f12d2255439083670eae14e4051403b80a600ec2fc80950bba01540068833013a032a04ac0530076003c006889f0bf201ae41780cb04c22be2029c00f06c20bcc00686cb08761fb4295896911f618e4029808f1dfe01ac00180d907420252047c05305e61b2c3f689691ce20d8421d88fb0c7214ac38e800d043a0e0c44c806b0006036404a405385e60284365403b801e003402a803b0bee014c034c00d1b920b14441405380a60104366403b82e6003417980550d961fb44b4803d11f618e47388873052a014c530803b0152026403588988037006c68b827d1d01014e0b9800f001a01a40ee403b82e62d8c08e839f01f900be0078018801b031c0258897003221241b0802f001a01542cb800f0bca36ec040843b0fda1fcc3f587f50a5e25a43b987df0f962414390885f06ce23ec697813504f602ac029822502ca065c01d405381fe014a02dc66b0c7a0cc40cd8abd03e100d62c2894e805f031c025808f112e006400788490dd2108c1b082f30bca36ec040843b0fda1fcc3fa852f12d21dcc3c287cb0e4222441b388fb1ce21c44395872f01561d343d283fb04ea1e24150803501fe016c017826f03e5023e44b801910920d84179800f0bca36ec040843b0fda1fcc3fa8969002e1f2c390836711f60e8c00082950aba02ac380884518fa023c0c885c907e609ca055c75d021603a438840a782de10342af81aa814b17fc0768b9f081a273c3458b3d0471028e19680810e5900be263802f0a8e0304228850e8143005c3f6409f8ffe238441c407383322af416380730ce5012657388491122217c024827b0a8a0dec28b83910eea26cc0a68b57121502764cc8cdb060e2a245834017802e212204cc3a1190902564f1818a802f012c01e88728003000400b4093800205c2048c001083900660008018811b04240f9408b87462c6462140898c9e1b7410f859c8063084c0cf86230ec6112c01840858c0e03841d3820e80d306b45308069125e387401c839f1a950206325852d144901de2a287ed0fd625a44aa836906ce1b743438233064d000e001806b846e39ea034c29501b2023c0e983a112ce04b2032c3910395017e386864511ba1fb44b486dd01de1fac4aa839b0fe61f7c2f7832d0a5a019438886f500bd0196386852d11ba1fac4aa839b120a1fcc3ef87ed0f0a1efc32285ef043e086c66789f90d461aac3568589022e017c39d8797170e1d84228895d05860b1c3758b4680c71c3432288dd0fda25a436e80ef0fd625542f7832d0a5a018c39585390dea1cda031c8dd0fe625cc3ef87ed0f7e17bc10f826b0b461aa40e484271535015602a80c680bf23bc12087bb176101560008849112a397444e404b80022272024c6f710bd01060e18084805700ac42f403f88fe079201ac22500d21e22019c5610ac638fc703402b912e20cc7528b7712f1009606b8183014e012a00fc30101410076146830111d9004634080df00da18c41928d3d1b120f4466080890ea500063818000800f3574006877d10160b0c4b08940800703640e881e08003031c00e801100021b5c003801f000600940788dc90d8200ac01a8a571102039c11581b4804b000c00380251b9100ae2ff822f1e3600aa012c003003a007c003800100221b04210828d005600d4087889f14d600cc0124035807e032432d83e7036900ce2f284dd11c2262c52a87ed0fe61fac48381190a861f3c3e589550b1a19f44f68a210322))) (q (q (ReplayFast.packedGroup 6 0x142ee8009024a0012004c069040d001600a80430022001400d885f1e2e1fb43f989690fbe1b741a58009112a02144198cd714ca126427e8bf2801300bc008801b000a217c1748a250a5e020478b87ed12d21b741b1872f0ec21d6439587f30fbe1efc00b8ae70012335c532849909fa2a6a004cf170fda25a436e83630fd624143f987df0f7e0ba43d38c3915be309c4ae8d14800b00bc00a8005113e00540048025005e004c00e8093004e006c2a28c3d14aa0ff460a8456802700bc44a8013187a018c4194013806a002400b80128037005c448401382022be2008c0090c7218f400d8013083e227c00888988027006c31c8009002e1ba420f806d1dee004c17b401b802a0024012863d0c72107c04984571131004e326864b0fd62554448889f10be0e4429c86870ae218fc3964009802e00540118013003600bc61e88911066225c01b8187000a1fb43f9885f12d21f7c08a84fd0ce235da002c043006a00041d182d300d6211418b804f1f3628041d2800501ea002200dc02300260704010802b00360264022401b8042006a015c017002a010c01580010746022c0358845009d00ae0108090804700ac0164013804600e477b803d006610ec00b82f70fe625cc04d889109fa004a01ec02300720bdc0078833113e005c42f8891112e252c08a40398046107c00f8639002e005401a802f006e00046958a6103d2312201bc017187a224444b889f0a8a3f4a011c41f0043005c03e8af88037003c0484017802a010c00d80170042177403486cd014a0062010c0150086006c00b80370042008c01c8ef7144a1b2c295852d0a5e1fb43f987eb0fea217c41989690fbe2554390826f19ae299436e84b709320d8c388803d023e157461083be802f006c00b802b886e01f40204017802a006c00b8039005606ec03a8067110100e601180150036010c042834b0dba39d44004023802a006c0218639004600dc02a8023003618e40bb801500da010c01b8ef700a61fd439086cd003e00e421d834b156224ac0b4403d90be023c44f40398db220cc44f833f1c9500de00f82b100b1008e01180410046005400d8037010601bc440803900f6157462c4039802a006c00b80231dee1b2c3f5895510be225c2d8889e806f108400a801b002e00bc04d80231dee00cc21d86cb0fe625cc009c22310be20cc44b83650c96004c50340339dee026c296852f0db2217c419811b1e2e193413787f50e2e1c843a8808c8047005400d8639003e010c019803d00fa01dc03285bb07ca33040308cb31561005e00b80488037005401780870046107c01c80d51dee1b2c3f687f30036225441989690fbe29942ae8a9709322fcc0eb86690842040c49080370329011676a8a24807300bc0118167017e00cc0e0841f010e0054021885f112a0ba478b805f0fda227c4b4855d0dba075c1a581030d66220401c80448047021c017802d083e027c77b80230d9602643f687f3112a073444b826f0f7e25a43ef89730f9629942cd8e6f0a4e071c2138bf2813f107c043802f0382026436d88010e3a050a04cc02d0a5a14bc42f88950286073444b82e90fda1fcc3f589f90f7e25a43ef87cb120a02242938711000e047c059408f8dea0d941cd80a2810f0054021803500b22d64043808f01320e8c4c98bd109f2105404840239dee008a012c3a100d5000e0128002803b0074001409d836a000a04bc9a9000502560568002812706f4001408f83ea000a03fc07f000502161c78002800b0014001407d8f92000a03dc2ef000501de0bd800280eb1b24001406180c2000a037c12b000501b60368002800f001c0b6406b889e000a034c4390005019e3fe800280cb348c001405d8c5a000a02ccd290005015e6578002809b28a40014045856e000a021c28f000500f60c18002807305d400140358606000a019c30d0005007e3628002802f000c181828f1a522d640438099002d006e419889f112a3bdc03140158036013400d8c3d0066000c00a87c90032007c57c40339daa006a00ac01b187a006c76a800301b62be40258003003204f40168873007a200440187fb0f8228243e988950006036c4398353003204f444b800f15ce0b040e0801b05b601f401a86450b0a25fc5318149051605741ec80151132243c0fd807b089a093200ac003002a01d406d8033051a085c01c84bf01720fcc20185c7032205040ef815a808317947054029808a000a00dc04b000e0104021801b0032014c3f689690bb218e4014805580222ac2029c0030d8a1b2c2ee86cd017a2be4156818302210086001817313be0082008c0030d8a0042020c043017e0102021c01b00a600640218055030e1fb44b488991d7a21ca02ac0030036014c3e480448087000c00785ff0d8a1a040218aeb1b12174c5c1840b080e07e2029c88f000e000c00d8019005204cc36587ed12d21762011c0d51449006e025801b017a006c0118af88093000c06d80830451008e00180190aba006c21b86cb0fea1c843f987df0fda25a4308802301b620ca00dc01b0196000c00c804900a6007c308405380321574419809f0fda1fcc3fa89690fbe1c84011c019001e17e4040889710e630cc1a9826f149e0d6c05583c10a5612045fe401b8006012400c87c90046061c3f687f512d21c8400d8003060621cc001828d0d8a003c04988331866) (ReplayFast.packedGroup 3 0x24143f987cb1cde25e455e85c90b1e1c4c03885c08013007c00280150086002435c86531102015c02e806705962ae2004c01f001a298444082ff0016027401f8cb2800f012c0028029000e001408785cf0fda1fcc4b487df0f96107c40d8895112e20cc29385031aed001e0028015063a02440078007161e0004173803b1bc6289407787ed0fe614b43e787cb112e226442f83630e661dbc02d40078122003c0e08005002a206c20f8895039a225c0af82fd01021c344fc87ed0fe61fac29787bf12d21f7c3e58079120a1b74044852706961cac38880070e6e0514082873500e6211457382f510bd001602580150086)) (q (ReplayFast.packedGroup 2 0x2600c80050006378c3fa87210fda25a41738007001e00541a580570dbe1b742368653112e14bc326872f0156002c01880bc800700640078007003e001400a8a61001207a4001865300ae025c0b082df0f31000e00f8a610746010c12180031892013c16c884500fe0142005c83310be001440d86cb0fd6) (q (ReplayFast.packedGroup 1 0x1402180030002378c3f6896904420d2c04a8047009a0e9c7408da50196270c05e4003802a001c00f80050086000c0048095008e0bb4065888100e9) (ReplayFast.packedGroup 0 0x18e000400280288003235c00280290096005400c8007003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462810 : (runProg 6 (evenMask 217) (s2462810,get4 s2462810 0) p2462810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h42 h44 h56 h58 h59 h61 h106 h112 h113 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2462810 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1043,(R Z1772 u3 3),Z2677⟩,⟨⟨Z504,Z4089,Z504,Z504⟩,(R u57 Z1226 57),(R u70 Z1940 70),Z2843⟩,⟨(R u70 Z679 70),Z1403,(R u44 Z2233 44),(R (R Z3263 u123 123) u125 125)⟩,⟨Z884,(R Z1533 u96 96),(R u128 (R u112 Z2481 112) 128),Z3577⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4026,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),Z1799,(R Z2722 u61 61)⟩,⟨⟨(R u44 Z540 44),Z4125,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1291 u58 58),(R u7 Z1978 7),(R (R u56 Z2880 56) u64 64)⟩,⟨(R u71 Z723 71),Z1433,(R Z2323 u125 125),Z3339⟩,⟨(R Z924 u3 3),Z1572,(R Z2566 u58 58),Z3651⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4047,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1122 7),Z1848,(R u56 Z2757 56)⟩,⟨⟨Z593,Z4157,Z593,Z593⟩,Z1322,(R u112 Z2048 112),(R u121 Z2977 121)⟩,⟨(R u1 Z795 1),(R Z1476 u125 125),(R Z2380 u106 106),Z3390⟩,⟨Z951,(R (R u32 Z1613 32) u64 64),Z2610,Z3778⟩⟩,⟨⟨⟨Z450,Z4067,Z450,Z450⟩,Z1158,Z1890,(R Z2801 u120 120)⟩,⟨Z633,Z1378,(R u44 Z2174 44),(R (R Z3184 u58 58) u64 64)⟩,⟨Z849,(R u32 Z1494 32),(R u112 Z2416 112),Z3501⟩,⟨Z999,Z1720,Z2649,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),Z1777,Z2687⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,(R u57 Z1234 57),(R u70 Z1949 70),Z2847⟩,⟨(R u7 Z691 7),Z1410,Z2280,(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨(R Z894 u66 66),(R u32 Z1537 32),(R u57 Z2496 57),Z3596⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4031,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),Z1822,Z2730⟩,⟨⟨Z561,Z4130,Z561,Z561⟩,Z1300,(R u71 Z1997 71),(R (R u56 Z2885 56) u64 64)⟩,⟨(R u71 Z730 71),(R Z1453 u61 61),(R Z2328 u125 125),Z3353⟩,⟨Z929,Z1578,Z2580,Z3665⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4052 u42 42) u106 106),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),Z1852,(R u56 Z2766 56)⟩,⟨⟨Z607,Z4165,Z607,Z607⟩,(R Z1347 u59 59),(R u57 Z2078 57),Z3052⟩,⟨(R u1 Z804 1),(R Z1480 u125 125),Z2396,Z3441⟩,⟨Z977,(R u1 Z1655 1),(R Z2619 u59 59),Z3787⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z4072,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,(R u32 Z1174 32),(R Z1901 u69 69),Z2806⟩,⟨(R u6 Z648 6),(R u32 Z1382 32),(R Z2196 u59 59),Z3211⟩,⟨Z860,Z1500,Z2421,Z3517⟩,⟨Z1003,(R (R Z1741 u66 66) u106 106),(R u56 Z2654 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3886,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1057,Z1784,(R Z2694 u120 120)⟩,⟨⟨(R Z521 u67 67),(R (R Z4113 u42 42) u106 106),(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1251 121),Z1958,(R Z2854 u120 120)⟩,⟨(R u7 Z700 7),Z1417,Z2304,Z3320⟩,⟨Z898,(R u32 Z1541 32),(R u57 Z2503 57),Z3616⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4036,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1099 70),Z1831,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z575 u108 108),Z4147,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1309,(R u71 Z2003 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u32 Z745 32),Z1457,(R (R Z2351 u42 42) u48 48),Z3376⟩,⟨Z937,(R Z1583 u96 96),Z2586,Z3696⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4057,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1144 71),(R Z1875 u5 5),Z2784⟩,⟨Z613,(R Z1370 u123 123),(R u121 Z2102 121),Z3093⟩,⟨(R u65 Z824 65),(R u32 Z1484 32),(R Z2404 u48 48),Z3472⟩,⟨Z985,(R u65 Z1679 65),Z2639,Z3805⟩⟩,⟨⟨⟨Z477,Z4078,Z477,Z477⟩,Z1190,(R u6 Z1915 6),(R u56 Z2812 56)⟩,⟨(R u70 Z661 70),(R u32 Z1387 32),Z2214,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z870 u2 2),Z1516,Z2427,Z3563⟩,⟨(R Z1025 u5 5),(R (R Z1745 u66 66) u106 106),(R u56 Z2659 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4018,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),(R Z1795 u67 67),(R Z2699 u120 120)⟩,⟨⟨(R Z526 u67 67),(R (R Z4118 u42 42) u106 106),(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 Z1258 121),(R u7 Z1968 7),(R u56 Z2860 56)⟩,⟨(R u7 Z706 7),(R Z1426 u96 96),Z2313,Z3328⟩,⟨Z913,Z1549,Z2548,Z3633⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4042,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1105,Z1841,Z2753⟩,⟨⟨(R Z579 u108 108),Z4152,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1318,(R u56 Z2023 56),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125)⟩,⟨(R u112 Z772 112),Z1465,Z2363,Z3384⟩,⟨(R Z947 u67 67),(R (R u32 Z1609 32) u64 64),(R Z2591 u113 113),Z3756⟩⟩,⟨⟨⟨Z421,Z4062,Z421,Z421⟩,(R u71 Z1152 71),Z1883,Z2788⟩,⟨Z622,(R Z1374 u123 123),(R u121 Z2109 121),Z3178⟩,⟨(R u65 Z835 65),Z1488,(R u112 Z2412 112),Z3491⟩,⟨Z992,Z1693,(R Z2645 u123 123),Z3826⟩⟩,⟨⟨⟨Z493,Z4084,Z493,Z493⟩,Z1216,(R u6 Z1923 6),Z2817⟩,⟨(R u70 Z670 70),(R u32 Z1392 32),(R (R Z2221 u108 108) u123 123),(R u128 Z3245 128)⟩,⟨Z876,(R Z1528 u96 96),(R u128 (R u112 Z2471 112) 128),Z3570⟩,⟨Z1035,Z1754,(R u56 Z2665 56),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1045,Z1773,Z2681⟩,⟨⟨Z506,(R (R Z4102 u42 42) u106 106),Z506,Z506⟩,(R u57 Z1229 57),(R u70 Z1941 70),Z2844⟩,⟨Z682,Z1404,(R u44 Z2243 44),(R u128 (R u112 Z3293 112) 128)⟩,⟨Z886,Z1534,(R u112 (R Z2483 u108 108) 112),Z3589⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4027,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1077 6),Z1800,(R Z2724 u61 61)⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,(R Z1292 u58 58),(R u71 Z1988 71),(R (R u56 Z2881 56) u64 64)⟩,⟨(R u71 Z726 71),Z1439,(R Z2325 u125 125),Z3341⟩,⟨Z925,Z1573,(R Z2567 u58 58),Z3656⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4048,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1124 7),(R Z1849 u108 108),Z2758⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,(R Z1344 u59 59),(R (R Z2060 u72 72) u120 120),(R u121 Z2979 121)⟩,⟨(R u1 Z798 1),(R Z1477 u125 125),Z2382,Z3415⟩,⟨Z952,(R u1 Z1644 1),(R Z2615 u59 59),Z3780⟩⟩,⟨⟨⟨Z453,Z4068,Z453,Z453⟩,Z1163,Z1892,(R Z2802 u120 120)⟩,⟨(R u6 Z638 6),Z1379,(R u44 Z2175 44),(R u128 Z3198 128)⟩,⟨Z854,(R u32 Z1496 32),(R u112 Z2418 112),Z3505⟩,⟨Z1000,Z1722,Z2651,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1054 u69 69),Z1778,Z2688⟩,⟨⟨Z513,Z4110,Z513,Z513⟩,(R u57 Z1235 57),(R u70 Z1950 70),Z2849⟩,⟨(R u7 Z694 7),Z1411,Z2283,Z3317⟩,⟨(R Z895 u66 66),(R u32 Z1538 32),(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4032,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1093 70),Z1826,Z2736⟩,⟨⟨Z564,Z4131,Z564,Z564⟩,Z1306,(R u71 Z1999 71),(R u57 Z2926 57)⟩,⟨(R u71 Z732 71),(R Z1454 u61 61),Z2329,Z3372⟩,⟨Z931,Z1579,Z2581,Z3670⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4053,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1130 7),Z1866,(R u56 Z2767 56)⟩,⟨⟨Z609,Z4166,Z609,Z609⟩,Z1353,(R u57 Z2080 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u1 Z806 1),Z1481,Z2398,Z3446⟩,⟨Z979,(R u65 Z1670 65),Z2626,Z3789⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z4074,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u56 Z1176 56),(R Z1902 u69 69),(R u56 Z2807 56)⟩,⟨(R u6 Z650 6),Z1384,Z2207,Z3231⟩,⟨Z863,Z1512,Z2422,Z3519⟩,⟨Z1004,(R Z1742 u66 66),Z2656,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4015,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),Z1786,(R Z2695 u120 120)⟩,⟨⟨(R Z522 u67 67),(R (R Z4114 u42 42) u106 106),(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1252 121),(R u7 Z1962 7),(R Z2855 u120 120)⟩,⟨(R u7 Z701 7),Z1421,Z2307,Z3321⟩,⟨Z902,(R u32 Z1543 32),(R u57 Z2505 57),Z3617⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4037 u42 42) u106 106),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),Z1832,(R Z2750 u125 125)⟩,⟨⟨(R Z576 u108 108),Z4148,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1312,(R u71 Z2004 71),(R u121 Z2933 121)⟩,⟨(R u32 Z751 32),Z1459,(R u112 Z2357 112),Z3378⟩,⟨Z939,(R Z1584 u96 96),(R Z2588 u113 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4058,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1146 71),Z1879,Z2785⟩,⟨Z616,(R Z1371 u123 123),(R u121 Z2104 121),(R u128 Z3096 128)⟩,⟨(R u65 Z826 65),(R u32 Z1485 32),(R u112 Z2409 112),Z3473⟩,⟨Z986,(R u65 Z1681 65),(R (R Z2641 u113 113) u123 123),Z3806⟩⟩,⟨⟨⟨Z480,(R (R Z4079 u42 42) u106 106),Z480,Z480⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u6 Z1918 6),(R u56 Z2813 56)⟩,⟨(R u70 Z664 70),(R u32 Z1388 32),(R (R Z2217 u108 108) u123 123),(R (R Z3235 u61 61) u64 64)⟩,⟨Z872,Z1517,Z2434,Z3564⟩,⟨(R Z1027 u5 5),Z1746,(R u56 Z2660 56),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4021 u42 42) u106 106),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),(R Z1796 u67 67),Z2700⟩,⟨⟨Z527,(R (R Z4120 u42 42) u106 106),Z527,Z527⟩,(R u121 Z1260 121),(R u7 Z1971 7),(R u56 Z2862 56)⟩,⟨(R u71 Z714 71),(R Z1427 u96 96),Z2315,Z3331⟩,⟨Z916,Z1552,(R Z2562 u58 58),Z3642⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4043,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1844,(R u56 Z2754 56)⟩,⟨⟨Z580,Z4153,Z580,Z580⟩,Z1319,(R (R Z2033 u8 8) u48 48),(R u121 Z2973 121)⟩,⟨(R u112 Z778 112),Z1466,Z2365,Z3385⟩,⟨(R Z948 u67 67),(R (R u32 Z1610 32) u64 64),(R Z2592 u113 113),Z3757⟩⟩,⟨⟨⟨Z424,Z4063,Z424,Z424⟩,(R u71 Z1153 71),Z1884,Z2796⟩,⟨Z625,Z1375,(R Z2112 u106 106),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z840 u113 113),Z1490,(R u112 Z2413 112),Z3495⟩,⟨Z993,Z1696,(R (R Z2646 u113 113) u123 123),Z3827⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4085,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1220 57),(R u6 Z1925 6),Z2819⟩,⟨(R u70 Z673 70),(R u32 Z1393 32),(R Z2222 u123 123),(R u128 Z3246 128)⟩,⟨Z878,(R Z1529 u96 96),(R u128 (R u112 Z2475 112) 128),Z3572⟩,⟨Z1037,Z1760,(R u56 Z2666 56),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3879,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1048,Z1774,Z2682⟩,⟨⟨Z507,Z4106,Z507,Z507⟩,(R u57 Z1231 57),(R u70 Z1944 70),Z2845⟩,⟨Z686,Z1405,Z2276,(R u128 (R u112 Z3296 112) 128)⟩,⟨Z889,(R u32 Z1535 32),(R u57 Z2490 57),Z3591⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4029,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R u44 Z1804 44),(R Z2726 u61 61)⟩,⟨⟨Z556,Z4127,Z556,Z556⟩,(R Z1293 u58 58),(R u71 Z1991 71),(R (R u56 Z2883 56) u64 64)⟩,⟨(R u71 Z727 71),(R Z1450 u61 61),(R Z2326 u125 125),Z3351⟩,⟨Z926,Z1575,Z2578,Z3661⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4049,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),(R Z1850 u108 108),(R u56 Z2764 56)⟩,⟨⟨(R Z601 u5 5),Z4160,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1345 u59 59),Z2064,(R u121 Z2981 121)⟩,⟨(R u1 Z800 1),(R Z1478 u125 125),Z2394,Z3417⟩,⟨Z973,(R u1 Z1647 1),(R Z2616 u59 59),Z3784⟩⟩,⟨⟨⟨Z459,Z4070,Z459,Z459⟩,(R u32 Z1168 32),Z1895,(R Z2803 u120 120)⟩,⟨(R u6 Z642 6),(R u32 Z1380 32),Z2181,(R u128 Z3199 128)⟩,⟨Z856,(R u32 Z1497 32),Z2419,Z3510⟩,⟨Z1001,Z1725,(R u56 Z2652 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3883,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1055 u69 69),Z1780,Z2689⟩,⟨⟨Z516,Z4111,Z516,Z516⟩,(R u121 Z1246 121),(R u70 Z1951 70),Z2850⟩,⟨(R u7 Z695 7),Z1415,(R Z2299 u61 61),Z3318⟩,⟨(R Z896 u66 66),(R u32 Z1539 32),(R u57 Z2499 57),Z3614⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4033,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),Z1828,Z2742⟩,⟨⟨Z570,Z4135,Z570,Z570⟩,Z1307,(R u71 Z2000 71),(R u57 Z2927 57)⟩,⟨Z735,Z1455,Z2337,Z3373⟩,⟨Z933,(R Z1581 u96 96),Z2582,Z3689⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4054,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),Z1869,(R u56 Z2768 56)⟩,⟨⟨Z610,Z4167,Z610,Z610⟩,Z1360,(R u57 Z2081 57),(R u128 Z3089 128)⟩,⟨(R u1 Z808 1),(R u32 Z1482 32),Z2399,Z3470⟩,⟨Z981,(R u65 Z1673 65),Z2627,Z3801⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z4075,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u56 (R u32 Z1178 32) 56),Z1905,(R u56 Z2808 56)⟩,⟨(R u6 Z651 6),Z1385,Z2209,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z866 u2 2),Z1513,Z2424,Z3521⟩,⟨Z1013,(R (R Z1743 u66 66) u106 106),Z2657,Z3859⟩⟩⟩,⟨⟨⟨⟨Z187,Z4016,Z187,Z187⟩,(R u6 Z1065 6),Z1789,(R Z2696 u120 120)⟩,⟨⟨(R Z524 u67 67),(R (R Z4116 u42 42) u106 106),(R Z524 u67 67),(R Z524 u67 67)⟩,(R u121 Z1255 121),(R u7 Z1965 7),(R Z2856 u120 120)⟩,⟨(R u7 Z703 7),(R Z1422 u96 96),Z2309,Z3325⟩,⟨Z905,(R u32 Z1544 32),(R u57 Z2506 57),Z3619⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4038,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),Z1835,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z577 u108 108),Z4150,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1316,Z2005,(R u121 Z2934 121)⟩,⟨(R (R Z761 u8 8) u48 48),Z1460,(R u112 Z2358 112),Z3380⟩,⟨Z942,(R Z1585 u96 96),(R Z2589 u113 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4060,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1148 71),Z1880,Z2786⟩,⟨Z618,(R Z1372 u123 123),(R u121 Z2106 121),(R (R Z3102 u108 108) u123 123)⟩,⟨(R u65 Z830 65),Z1486,(R u112 Z2410 112),Z3488⟩,⟨Z990,(R u65 Z1684 65),(R (R Z2642 u113 113) u123 123),Z3818⟩⟩,⟨⟨⟨Z484,Z4080,Z484,Z484⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),(R u6 Z1920 6),(R u56 Z2814 56)⟩,⟨(R u70 Z667 70),Z1390,(R (R Z2219 u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨Z873,Z1525,(R u128 (R u112 Z2464 112) 128),Z3566⟩,⟨Z1032,Z1749,Z2662,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4022,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),(R Z1797 u67 67),Z2713⟩,⟨⟨Z528,(R (R Z4121 u42 42) u106 106),Z528,Z528⟩,(R u121 Z1261 121),(R u7 Z1973 7),(R u56 Z2863 56)⟩,⟨(R u71 Z717 71),Z1428,Z2317,Z3333⟩,⟨(R Z919 u3 3),Z1553,(R Z2563 u58 58),Z3644⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4045,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R Z1846 u108 108),(R u56 Z2755 56)⟩,⟨⟨Z583,Z4155,Z583,Z583⟩,Z1320,(R u112 Z2039 112),(R u121 Z2974 121)⟩,⟨(R (R Z786 u72 72) u96 96),Z1468,(R u112 Z2369 112),Z3386⟩,⟨(R Z949 u67 67),(R (R u32 Z1611 32) u64 64),Z2594,Z3775⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z4065,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u71 Z1155 71),Z1886,Z2797⟩,⟨(R Z627 u69 69),(R u32 Z1376 32),Z2170,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z845,(R u32 Z1492 32),(R u112 Z2414 112),Z3498⟩,⟨Z995,Z1705,Z2647,Z3828⟩⟩,⟨⟨⟨Z501,Z4087,Z501,Z501⟩,(R u57 Z1223 57),(R u70 Z1935 70),Z2823⟩,⟨(R u70 Z676 70),(R u32 Z1394 32),(R u44 Z2231 44),(R u128 Z3247 128)⟩,⟨Z880,(R Z1530 u96 96),(R u112 Z2476 112),Z3574⟩,⟨Z1039,Z1763,Z2675,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1775,Z2683⟩,⟨⟨Z510,Z4107,Z510,Z510⟩,(R u57 Z1232 57),(R u70 Z1947 70),Z2846⟩,⟨(R u7 Z688 7),Z1409,Z2278,(R u128 (R u112 Z3302 112) 128)⟩,⟨(R Z892 u66 66),(R u32 Z1536 32),(R u57 Z2493 57),Z3593⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4030,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1812,Z2729⟩,⟨⟨Z559,Z4129,Z559,Z559⟩,(R Z1294 u58 58),(R u71 Z1994 71),(R (R u56 Z2884 56) u64 64)⟩,⟨(R u71 Z729 71),(R Z1451 u61 61),(R Z2327 u125 125),Z3352⟩,⟨Z928,Z1576,Z2579,Z3663⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4051,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),(R Z1851 u108 108),(R u56 Z2765 56)⟩,⟨⟨(R Z602 u5 5),Z4161,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1346 u59 59),(R u57 Z2076 57),(R Z2998 u106 106)⟩,⟨(R u1 Z802 1),(R Z1479 u125 125),Z2395,Z3425⟩,⟨Z976,(R u1 Z1653 1),(R Z2618 u59 59),Z3786⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z4071,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u56 (R u32 Z1172 32) 56),(R Z1900 u69 69),(R Z2805 u120 120)⟩,⟨(R u6 Z647 6),(R u32 Z1381 32),Z2183,(R Z3209 u125 125)⟩,⟨Z858,Z1499,Z2420,Z3512⟩,⟨Z1002,Z1731,(R u56 Z2653 56),Z3837⟩⟩⟩,⟨⟨⟨⟨Z161,Z3884,Z161,Z161⟩,(R Z1056 u69 69),Z1783,Z2693⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,(R u121 Z1249 121),Z1952,(R Z2853 u120 120)⟩,⟨(R u7 Z697 7),Z1416,(R Z2302 u61 61),Z3319⟩,⟨(R Z897 u66 66),(R u32 Z1540 32),(R u57 Z2502 57),Z3615⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4034,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),Z1829,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z574,Z4138,Z574,Z574⟩,Z1308,(R u71 Z2002 71),(R u57 Z2928 57)⟩,⟨Z739,Z1456,Z2339,Z3375⟩,⟨Z935,(R Z1582 u96 96),Z2583,Z3690⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4056,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1142 71),(R Z1874 u5 5),Z2771⟩,⟨Z612,Z1365,(R u57 Z2083 57),(R u128 Z3091 128)⟩,⟨(R u65 Z821 65),(R u32 Z1483 32),Z2401,Z3471⟩,⟨Z984,(R u65 Z1675 65),Z2630,Z3803⟩⟩,⟨⟨⟨Z474,Z4076,Z474,Z474⟩,(R u56 (R u32 Z1181 32) 56),(R u6 Z1912 6),(R u56 Z2811 56)⟩,⟨(R u6 Z653 6),(R u32 Z1386 32),Z2211,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z868 u2 2),Z1514,Z2425,Z3524⟩,⟨Z1019,(R (R Z1744 u66 66) u106 106),(R u56 Z2658 56),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4017,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),(R Z1794 u67 67),(R Z2698 u120 120)⟩,⟨⟨(R Z525 u67 67),(R (R Z4117 u42 42) u106 106),(R Z525 u67 67),(R Z525 u67 67)⟩,(R u121 Z1257 121),(R u7 Z1967 7),(R Z2857 u120 120)⟩,⟨(R u7 Z704 7),(R Z1423 u96 96),Z2311,Z3327⟩,⟨Z907,Z1547,Z2541,Z3620⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4041,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),Z1837,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z578 u108 108),Z4151,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1317,Z2011,(R u121 Z2944 121)⟩,⟨(R u112 Z769 112),Z1462,(R u112 Z2359 112),Z3382⟩,⟨(R Z945 u67 67),(R u32 Z1589 32),(R Z2590 u113 113),Z3746⟩⟩,⟨⟨⟨Z417,Z4061,Z417,Z417⟩,(R u71 Z1150 71),Z1881,Z2787⟩,⟨Z619,(R Z1373 u123 123),(R u121 Z2107 121),Z3158⟩,⟨(R u65 Z832 65),Z1487,(R u112 Z2411 112),Z3489⟩,⟨Z991,(R Z1687 u113 113),(R (R Z2644 u113 113) u123 123),Z3823⟩⟩,⟨⟨⟨Z490,Z4083,Z490,Z490⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),(R u6 Z1921 6),(R u56 Z2815 56)⟩,⟨(R u70 Z668 70),Z1391,(R (R Z2220 u108 108) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨Z875,Z1526,(R u128 (R u112 Z2469 112) 128),Z3568⟩,⟨Z1034,Z1752,(R u56 Z2664 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4025,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),(R Z1798 u67 67),(R Z2721 u61 61)⟩,⟨⟨(R u44 Z534 44),(R (R Z4122 u42 42) u106 106),(R u44 Z534 44),(R u44 Z534 44)⟩,Z1269,(R u7 Z1976 7),(R u56 Z2866 56)⟩,⟨(R u71 Z720 71),Z1430,Z2320,Z3335⟩,⟨(R Z921 u3 3),Z1571,(R Z2565 u58 58),Z3645⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4046,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),(R Z1847 u108 108),(R u56 Z2756 56)⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,Z1321,(R u112 Z2042 112),(R u121 Z2976 121)⟩,⟨Z792,Z1471,(R u112 Z2371 112),Z3388⟩,⟨(R Z950 u67 67),(R (R u32 Z1612 32) u64 64),Z2607,Z3776⟩⟩,⟨⟨⟨Z448,(R (R Z4066 u42 42) u106 106),Z448,Z448⟩,(R u71 Z1156 71),Z1889,(R Z2800 u120 120)⟩,⟨(R Z628 u69 69),Z1377,(R u44 Z2172 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z847,(R u32 Z1493 32),(R u112 Z2415 112),Z3500⟩,⟨Z998,(R (R Z1715 u2 2) u42 42),(R u56 Z2648 56),Z3829⟩⟩,⟨⟨⟨Z503,Z4088,Z503,Z503⟩,(R u57 Z1225 57),(R u70 Z1938 70),Z2832⟩,⟨(R u70 Z677 70),Z1395,(R u44 Z2232 44),Z3257⟩,⟨Z882,(R Z1531 u96 96),(R u128 (R u112 Z2477 112) 128),Z3575⟩,⟨Z1041,(R Z1768 u3 3),Z2676,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462810 ok2462810)
