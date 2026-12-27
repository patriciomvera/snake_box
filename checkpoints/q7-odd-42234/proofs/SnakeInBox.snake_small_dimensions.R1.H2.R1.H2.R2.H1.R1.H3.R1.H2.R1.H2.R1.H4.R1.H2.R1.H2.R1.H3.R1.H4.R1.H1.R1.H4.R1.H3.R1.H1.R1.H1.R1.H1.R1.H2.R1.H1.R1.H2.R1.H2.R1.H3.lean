import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 119858847760436) (lf 286739) (lf 286739)) (lf 15906218155) (lf 122060220711062) (lf 17114816747)) (node (lf 1543675923) (lf 11437260579666835947558) (lf 6913024067) (lf 3227943)) (node (lf 10478164982626875818004) (lf 11732696719620923834398) (lf 7584161833) (lf 3449251)) (node (lf 8412490009117514285188) (lf 663621) (lf 69826438324303) (lf 15704580202))) (node (node (node (lf 1220741) (lf 139650191573046) (lf 1220741) (lf 1220741)) (lf 16040468655) (lf 121510733373595) (lf 1720444884026638398)) (node (lf 99516071190675) (lf 31339772813353) (lf 13134568226422340206660) (lf 3359031)) (node (lf 12819112095) (lf 140200551833759) (lf 13355938164705535475786) (lf 1187973)) (node (lf 127005338427555) (lf 5436465223) (lf 131407411994799) (lf 12886089792))) (node (node (node (lf 630801) (lf 2031828) (lf 630801) (lf 630801)) (lf 106114751783081) (lf 1826911) (lf 3162371)) (node (lf 118208171532435) (lf 136902151184537) (lf 1892455) (lf 3359067)) (node (lf 2617548835) (lf 5570601027) (lf 1941613) (lf 15435874309)) (node (lf 89464347826474012186542088) (lf 8781650092566125297862) (lf 111225344864161882050265136) (lf 2031761))) (node (node (node (lf 1302663) (lf 128658162139236) (lf 1302663) (lf 1302663)) (lf 1499315) (lf 1004422578034032798) (lf 3293453)) (node (lf 50029725442067) (lf 1581237) (lf 131407143297191) (lf 3359083)) (node (lf 55528894275619) (lf 125908377182403) (lf 130307900350637) (lf 12080701492)) (node (lf 129204361732267) (lf 14430134467) (lf 679987) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 131953475846196) (lf 1597573) (lf 1597573)) (lf 1417381) (lf 51133398278219) (lf 2056427)) (node (lf 5570224147) (lf 11437260579116744491030) (lf 15504023779) (lf 3457321)) (node (lf 10805813397) (lf 17114341567) (lf 136905372803303) (lf 3391869)) (node (lf 56628003282983) (lf 12175256455500821782594) (lf 110621361574202983892762670) (lf 2031751))) (node (node (node (lf 188423) (lf 125357211287616) (lf 188423) (lf 188423)) (lf 12819226791) (lf 9224371956933029675210) (lf 1153061709118554334)) (node (lf 117108525703317) (lf 136901614297269) (lf 13134568226422339960868) (lf 3522871)) (node (lf 14966579355) (lf 11806208975238511067168) (lf 131407546245323) (lf 12214255621)) (node (lf 8486285992611741450374) (lf 6375989319) (lf 140203773452463) (lf 1753233))) (node (node (node (lf 1417361) (lf 15436791910) (lf 1417361) (lf 1417361)) (lf 132504104607913) (lf 8523604047) (lf 3227907)) (node (lf 7895918115861830975622) (lf 9150449853405299277976) (lf 13208364209916567371846) (lf 3473761)) (node (lf 3422871587) (lf 14161584323) (lf 59930565189677) (lf 16107044869)) (node (lf 101716168335525) (lf 925777) (lf 132507192107241) (lf 12080840756))) (node (node (node (lf 1695903) (lf 128658296356966) (lf 1695903) (lf 1695903)) (lf 1466515) (lf 778333) (lf 3293455)) (node (lf 120407194837147) (lf 1482909) (lf 1071984270166769830) (lf 3162479)) (node (lf 88253503491431971867082756) (lf 125358554259588) (lf 130307833233580) (lf 12886007872)) (node (lf 11745452195) (lf 8043744303020015894674) (lf 2056371) (lf 14362673192)))) (node (node (node (node (lf 1335443) (lf 14228570166) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 12765570287955624935450) (lf 3113052)) (node (lf 14161191059) (lf 105015642742935) (lf 15772475619) (lf 3178801)) (node (lf 14832345237) (lf 140200686117039) (lf 132506789388457) (lf 3506557)) (node (lf 88858040197222780681601030) (lf 129207314800843) (lf 132507192090799) (lf 1245329))) (node (node (node (lf 1237127) (lf 16644571200) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 9224371956382669815962) (lf 1148555359906676926)) (node (lf 7822230220957683957892) (lf 101717107875993) (lf 125909316706469) (lf 3408193)) (node (lf 8191210140627843104918) (lf 11806208975238511067168) (lf 131407411962027) (lf 1736709)) (node (lf 26940786663461) (lf 14966989007) (lf 9372026984762365821102) (lf 15302008932))) (node (node (node (lf 253969) (lf 17047404670) (lf 253969) (lf 253969)) (lf 3557187619) (lf 122610245099727) (lf 3449251)) (node (lf 720660063086346376) (lf 1466539) (lf 13208364209916567142438) (lf 3391845)) (node (lf 15235063971) (lf 15235342531) (lf 62129722662989) (lf 17046683653)) (node (lf 128104984289417) (lf 6107586627) (lf 9445818464107210014928) (lf 1753240))) (node (node (node (lf 270353) (lf 131957099724906) (lf 270353) (lf 270353)) (lf 1387139475112869908) (lf 663585) (lf 3277077)) (node (lf 120407194820755) (lf 1564735) (lf 7047274597) (lf 3441009)) (node (lf 125905424130211) (lf 127008023109831) (lf 69826572574827) (lf 1753223)) (node (lf 1053937981860438178) (lf 117112082825364) (lf 137454121795762) (lf 128654135607336)))) (node (node (node (node (lf 172037) (lf 126456051843126) (lf 172037) (lf 172037)) (lf 7449468967) (lf 122610379350219) (lf 69826438225983)) (node (lf 14161240211) (lf 855785096552431766) (lf 15772442787) (lf 3391797)) (node (lf 6375612447) (lf 17114325175) (lf 1080992019110461608) (lf 3408255)) (node (lf 100617059377319) (lf 128657491869899) (lf 140203907735759) (lf 12080783412))) (node (node (node (lf 684626317392527492) (lf 15302557796) (lf 684626317392527492) (lf 684626317392527492)) (lf 62126769446953) (lf 761885) (lf 141303956250817)) (node (lf 118207768879251) (lf 101716973658265) (lf 1062977070778040484) (lf 3547567)) (node (lf 4362346525) (lf 17248559289) (lf 8781713157805590528170) (lf 14630469637)) (node (lf 57727649128485) (lf 16040714443) (lf 62129856716849) (lf 15704662122))) (node (node (node (lf 9961593105864873607174) (lf 131956025983066) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282405043) (lf 140202699612319) (lf 3178765)) (node (lf 828750302635262088) (lf 12819259547) (lf 131407277777095) (lf 3408231)) (node (lf 15235113123) (lf 1613893) (lf 7315693645) (lf 1245319)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 9445818464106941382832) (lf 15704719466))) (node (node (node (lf 1319057) (lf 139654083887216) (lf 1319057) (lf 1319057)) (lf 12416622741) (lf 7181475939) (lf 3490077)) (node (lf 1286173) (lf 69823350956079) (lf 7047274537) (lf 3359091)) (node (lf 125905692598437) (lf 1035945575865442438) (lf 62129856897071) (lf 15301927012)) (node (lf 7315267629) (lf 122609976533143) (lf 17181909176) (lf 100067638165556))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 999917328870719638) (lf 17114816731)) (node (lf 1812111379) (lf 11437260579666835947542) (lf 6913024035) (lf 3375401)) (node (lf 10537361557) (lf 12953575607) (lf 132506789404901) (lf 3187075)) (node (lf 8412526040113556504708) (lf 1663051) (lf 69826438324271) (lf 16107044871))) (node (node (node (lf 1351813) (lf 14228652096) (lf 1351813) (lf 1351813)) (lf 11745452199) (lf 122610245066955) (lf 141304358985951)) (node (lf 117108257235091) (lf 35737953558569) (lf 13134568226422340206628) (lf 3408183)) (node (lf 14966595743) (lf 9371810785588483047582) (lf 13355938164705535475754) (lf 1245317)) (node (lf 127005875298467) (lf 6376005711) (lf 140203773485263) (lf 1736721))) (node (node (node (lf 368669) (lf 17047388286) (lf 368669) (lf 368669)) (lf 132503030849705) (lf 6376087631) (lf 3187075)) (node (lf 118209782145171) (lf 136901614182553) (lf 57731273482279) (lf 3391835)) (node (lf 2885984291) (lf 6644392003) (lf 62129722712165) (lf 15436128358)) (node (lf 89464347826477860678582280) (lf 1712209) (lf 13577312605488510795824) (lf 17046683665))) (node (node (node (lf 1433735) (lf 131956697071716) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 1144036915530088606) (lf 3162383)) (node (lf 1270031589472165906) (lf 1581229) (lf 1071984270166999238) (lf 3391851)) (node (lf 29140078370853) (lf 116561454579844) (lf 132507057823917) (lf 12214255623)) (node (lf 11611234467) (lf 14430134419) (lf 203416228479026) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 16644472884) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 52232909905995) (lf 2056411)) (node (lf 10134659219) (lf 101717107957911) (lf 15772459235) (lf 3522857)) (node (lf 1319069) (lf 106115691372719) (lf 132506789404841) (lf 3416479)) (node (lf 56628540153895) (lf 12175328513094859710530) (lf 132507192090855) (lf 17046683655))) (node (node (node (lf 319495) (lf 126456722931776) (lf 319495) (lf 319495)) (lf 16040452263) (lf 9224371956933029675162) (lf 1153061709118554302)) (node (lf 117110136316053) (lf 106115288719529) (lf 130307766132963) (lf 3162431)) (node (lf 12819095703) (lf 1441187619047669808) (lf 131407546245291) (lf 12214902838)) (node (lf 8486322024707362447494) (lf 7449862223) (lf 9372026984762366017742) (lf 14630469649))) (node (node (node (lf 1286277) (lf 15705227370) (lf 1286277) (lf 1286277)) (lf 7084346957107568115856) (lf 8523603999) (lf 3260675)) (node (lf 7896026205551489900678) (lf 1564851) (lf 13208364209916567371814) (lf 3490145)) (node (lf 11208532131) (lf 15235326147) (lf 7315742797) (lf 16107217008)) (node (lf 101716705222823) (lf 14027440272) (lf 141303419363565) (lf 12215058486))) (node (node (node (lf 1695919) (lf 131956831289446) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 6376005665) (lf 3178773)) (node (lf 10537361555) (lf 12953493677) (lf 1071983720075411622) (lf 3285391)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 131957302001836) (lf 1736711)) (node (lf 129204361715875) (lf 121510330671253) (lf 1859795) (lf 119858042454056)))) (node (node (node (node (lf 1597587) (lf 14362787894) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 12765561280206010400794) (lf 25502253148)) (node (lf 10403111059) (lf 855785096552530086) (lf 15504007363) (lf 3211569)) (node (lf 1810589) (lf 140200686117023) (lf 136904835899561) (lf 3539325)) (node (lf 88859811084653856798556166) (lf 129207314768067) (lf 140203907735783) (lf 11274616849))) (node (node (node (lf 1368199) (lf 139650862661696) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 1810525) (lf 141304358969585)) (node (lf 1237015) (lf 136901614297257) (lf 130307766132933) (lf 3440961)) (node (lf 1318945) (lf 1441187618644951072) (lf 129207851638955) (lf 1736837)) (node (lf 57727112241189) (lf 16040730831) (lf 9372026984762097385646) (lf 15435874321))) (node (node (node (lf 385041) (lf 125358956118106) (lf 385041) (lf 385041)) (lf 3557187603) (lf 140202699612375) (lf 3482023)) (node (lf 828750302635278484) (lf 1466523) (lf 13208364209366475784230) (lf 3424613)) (node (lf 11476983971) (lf 14161633475) (lf 62129722662957) (lf 17046741118)) (node (lf 6789194545579406164104) (lf 6107586579) (lf 9445818464107210014896) (lf 14630977626))) (node (node (node (lf 401425) (lf 16644915306) (lf 401425) (lf 401425)) (lf 11363446580124630417428) (lf 1585318752055590944) (lf 3211543)) (node (lf 14698143899) (lf 35738356211759) (lf 57731273498665) (lf 3457393)) (node (lf 125905692565667) (lf 963883583311200390) (lf 62129856929839) (lf 14630469639)) (node (lf 1417261) (lf 990909030104334484) (lf 141303956185273) (lf 131952670539816)))) (node (node (node (node (lf 303109) (lf 128655075131446) (lf 303109) (lf 303109)) (lf 7449600047) (lf 138003676373211) (lf 210015244632158)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 8634112179769926238370) (lf 3424565)) (node (lf 6375596055) (lf 17114325167) (lf 1117020816129425576) (lf 3441023)) (node (lf 127005338443943) (lf 5167996997) (lf 140203907735727) (lf 12214255633))) (node (node (node (lf 756683911430455428) (lf 15436775526) (lf 756683911430455428) (lf 756683911430455428)) (lf 91880723694654925561987088) (lf 121510733455517) (lf 141304291852480)) (node (lf 100615985504407) (lf 136901614280873) (lf 1044961022799544484) (lf 3162443)) (node (lf 725166411895472272) (lf 9445602264933327044768) (lf 9224444023324234301610) (lf 14630821978)) (node (lf 89462576903014139050622984) (lf 14966972615) (lf 62129454063665) (lf 16107044881))) (node (node (node (lf 1302673) (lf 16644784218) (lf 1302673) (lf 1302673)) (lf 1482931) (lf 140202699579599) (lf 3195149)) (node (lf 1269787) (lf 12819194011) (lf 131407277777063) (lf 3424615)) (node (lf 8338730055520019054755) (lf 6778560579) (lf 7315693613) (lf 11274616839)) (node (lf 8560118009301034107016) (lf 14295916739) (lf 9445818463007429755056) (lf 16107372656))) (node (node (node (lf 1450129) (lf 17047683198) (lf 1450129) (lf 1450129)) (lf 828761849185206420) (lf 6778806339) (lf 3178789)) (node (lf 1946378261) (lf 69823350956063) (lf 7584161893) (lf 3391859)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 69826572574799) (lf 15435874311)) (node (lf 11879686315) (lf 122060220809414) (lf 16712007864) (lf 105565196386356))))) (node (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 1450157) (lf 1794139) (lf 2089211)) (node (lf 3422724115) (lf 11437233557518980268054) (lf 7181459523) (lf 3408169)) (node (lf 1286299) (lf 12953575599) (lf 136904835916005) (lf 3219847)) (node (lf 1368103) (lf 58829979639883) (lf 69826438291535) (lf 16107233392))) (node (node (node (lf 1613957) (lf 14362869824) (lf 1613957) (lf 1613957)) (lf 12819226795) (lf 122610245066907) (lf 141304358887647)) (node (lf 117108525670547) (lf 35737953542185) (lf 13134550210374361710628) (lf 3424567)) (node (lf 10671579287) (lf 1581121) (lf 13355938164705535279146) (lf 11275378728)) (node (lf 127005875364007) (lf 6375989323) (lf 140203773485231) (lf 1736849))) (node (node (node (lf 9887797121271134814212) (lf 14631485530) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751766697) (lf 8523604059) (lf 3195139)) (node (lf 118209782210711) (lf 7084382990303170461848) (lf 61029808365639) (lf 3318163)) (node (lf 6644080675) (lf 13356277955) (lf 7584194667) (lf 15704342533)) (node (lf 89464347826477860678565896) (lf 7583965263) (lf 13577312605488242360368) (lf 17046839422))) (node (node (node (lf 1695879) (lf 16644866148) (lf 1695879) (lf 1695879)) (lf 12282388627) (lf 1144036915530023070) (lf 3211535)) (node (lf 87421711769747) (lf 1581213) (lf 1071984270166999206) (lf 3441003)) (node (lf 55528894308389) (lf 125357547602052) (lf 131957302051044) (lf 12214919222)) (node (lf 129204227498147) (lf 14698569923) (lf 2056419) (lf 105564391079976)))) (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 1941677) (lf 12765570287955625001034) (lf 25502253148)) (node (lf 10403094675) (lf 105015777091751) (lf 15369789635) (lf 3244331)) (node (lf 14832378013) (lf 106115691372703) (lf 136904835915945) (lf 3441021)) (node (lf 56628540137507) (lf 120410416439491) (lf 140203907735787) (lf 17046757502))) (node (node (node (lf 581639) (lf 128655746220096) (lf 581639) (lf 581639)) (lf 16040583343) (lf 9224371956933029609626) (lf 1153061709118423230)) (node (lf 117110136348821) (lf 106115288719513) (lf 128108474425541) (lf 3350935)) (node (lf 14966579351) (lf 1441187619047669792) (lf 130307900334251) (lf 12885426181)) (node (lf 8486322024707295297670) (lf 14027448523) (lf 9372026984762366017710) (lf 14630920282))) (node (node (node (lf 1417373) (lf 16107880560) (lf 1417373) (lf 1417373)) (lf 1466419) (lf 69825364451407) (lf 3326211)) (node (lf 7896026205551422750854) (lf 1564843) (lf 108202919607636519910162470) (lf 3514795)) (node (lf 11476967587) (lf 13624729795) (lf 7315742765) (lf 2031621)) (node (lf 128105521160359) (lf 16107839632) (lf 141303419363561) (lf 12886147136))) (node (node (node (lf 927837191354318982) (lf 16644882534) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638464533) (lf 761889) (lf 3195157)) (node (lf 14698127515) (lf 12953493661) (lf 1908841) (lf 3375473)) (node (lf 88255274414891845003001860) (lf 127007486173379) (lf 1957999) (lf 1736839)) (node (lf 15772016811) (lf 120960574963908) (lf 1859763) (lf 125355600674856)))) (node (node (node (node (lf 1597603) (lf 119858981978166) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 12765570287405265141786) (lf 25502253148)) (node (lf 12013723795) (lf 855785096552530070) (lf 15504007331) (lf 3244337)) (node (lf 2214846487) (lf 12819292335) (lf 136905372803241) (lf 3359103)) (node (lf 100616656707747) (lf 119860593516738) (lf 132507192058063) (lf 11275477032))) (node (node (node (lf 1630343) (lf 1753300) (lf 1630343) (lf 1630343)) (lf 62125695672361) (lf 761947) (lf 141304358969537)) (node (lf 1252017190627065862) (lf 136901614297241) (lf 128108474179749) (lf 3473729)) (node (lf 2214846493) (lf 141300197744825) (lf 9224444023324234498250) (lf 1753093)) (node (lf 57727649128487) (lf 13893198023) (lf 1974385) (lf 15436226662))) (node (node (node (lf 647185) (lf 126458467762266) (lf 647185) (lf 647185)) (lf 3691405347) (lf 122610245099679) (lf 3547567)) (node (lf 828746454143238280) (lf 1400987) (lf 131407277777123) (lf 3457381)) (node (lf 15235080355) (lf 15235375299) (lf 7584194637) (lf 1187975)) (node (lf 8560081976655523119240) (lf 1522266157645053970) (lf 8892402629997261095088) (lf 15302066276))) (node (node (node (lf 663569) (lf 139653681234026) (lf 663569) (lf 663569)) (lf 1387137825643986964) (lf 1859683) (lf 3227927)) (node (lf 14698111123) (lf 35738356211743) (lf 7584161895) (lf 3482023)) (node (lf 125906229436579) (lf 1035941177349128326) (lf 69826572574823) (lf 14630838362)) (node (lf 3020251173) (lf 120960574849172) (lf 17181909224) (lf 16644374568)))) (node (node (node (node (lf 565253) (lf 131953610063926) (lf 565253) (lf 565253)) (lf 11879702695) (lf 122610379350171) (lf 210015244632126)) (node (lf 1220629) (lf 1515577) (lf 1876069) (lf 3473717)) (node (lf 6375858207) (lf 17114325151) (lf 1117024664621465768) (lf 3473791)) (node (lf 127005875314855) (lf 7315628109) (lf 140203773485287) (lf 12215001142))) (node (node (node (lf 237585) (lf 15705210986) (lf 237585) (lf 237585)) (lf 91882494582086001678942224) (lf 14832844956) (lf 141304291786944)) (node (lf 118208171548823) (lf 136901614280857) (lf 1062975421309026468) (lf 3293515)) (node (lf 864779649745649808) (lf 4765294659) (lf 9224435015574619766954) (lf 15301640197)) (node (lf 89464347826477860678582308) (lf 16040714439) (lf 13577312605488510992464) (lf 16107315312))) (node (node (node (lf 1433745) (lf 139652607492186) (lf 1433745) (lf 1433745)) (lf 12148170915) (lf 140202699579551) (lf 3244301)) (node (lf 17044376608787) (lf 12013887643) (lf 131407143526567) (lf 3457383)) (node (lf 1351717) (lf 55530505150531) (lf 132507057873125) (lf 11275395112)) (node (lf 1400875) (lf 14295916691) (lf 811091) (lf 2031768))) (node (node (lf 1712273) (lf 1499191) (lf 6778806307) (lf 3227941)) (node (lf 6241394717) (lf 69823216672815) (lf 62129454227497) (lf 3424627)) (node (lf 125906229502117) (lf 5436399685) (lf 69826572574767) (lf 15436144742)) (node (lf 11611234469) (lf 122060220809366) (lf 140754200363192) (lf 14228553780))))) (node (node (node (node (node (lf 1335429) (lf 128654940913716) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 52233044189259) (lf 16846250203)) (node (lf 5570207763) (lf 11437260579666835849238) (lf 7181459491) (lf 3424553)) (node (lf 14832345243) (lf 12953575583) (lf 128108608659625) (lf 3375485)) (node (lf 56627600613411) (lf 58829979607107) (lf 69826438291503) (lf 2031623))) (node (node (node (lf 73735) (lf 119859653066816) (lf 73735) (lf 73735)) (lf 16040452267) (lf 122610245001371) (lf 141304358756543)) (node (lf 117110136283283) (lf 101717107974297) (lf 13134568224772871192612) (lf 3473719)) (node (lf 12819095707) (lf 35738356162593) (lf 13355929156955920744490) (lf 12080685108)) (node (lf 6715398561535624495238) (lf 7449731147) (lf 140203773452495) (lf 1753105))) (node (node (node (lf 1286289) (lf 15302574180) (lf 1286289) (lf 1286289)) (lf 132503030833321) (lf 6376087583) (lf 3219847)) (node (lf 6715326495144419672198) (lf 9150449853405433594024) (lf 61029808365607) (lf 3408225)) (node (lf 2886000675) (lf 13624713411) (lf 7315742821) (lf 15704563818)) (node (lf 97318121824421) (lf 7583965261) (lf 13577312604388730732592) (lf 11275534376))) (node (node (node (lf 1433759) (lf 139653278580836) (lf 1433759) (lf 1433759)) (lf 1466531) (lf 1144036915261587614) (lf 3244303)) (node (lf 10671595675) (lf 1482925) (lf 1044962122311188646) (lf 3457387)) (node (lf 55528894341157) (lf 1026937276495052932) (lf 131957302050988) (lf 12885426183)) (node (lf 15772000427) (lf 14698569875) (lf 2056403) (lf 14228455464)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 12765570287955625000986) (lf 3113068)) (node (lf 12013707411) (lf 101717107859607) (lf 15369789603) (lf 3309867)) (node (lf 1286293) (lf 140200686117047) (lf 136905372803301) (lf 3473789)) (node (lf 56628540203047) (lf 129206509461699) (lf 132507192090831) (lf 1245201))) (node (node (node (lf 1122439) (lf 131954281152576) (lf 1122439) (lf 1122439)) (lf 8781505959783715651750) (lf 9224362949183415074970) (lf 1153061708313116862)) (node (lf 6641530511650192507012) (lf 136902151184567) (lf 130307497681093) (lf 3375425)) (node (lf 14966841503) (lf 1441187619047604256) (lf 131407411962059) (lf 12885991488)) (node (lf 1384489) (lf 14027448519) (lf 8855513644349823500462) (lf 15301640209))) (node (node (node (lf 94568470151300) (lf 2031830) (lf 94568470151300) (lf 94568470151300)) (lf 3691421747) (lf 69825364451359) (lf 3416479)) (node (lf 101715094462613) (lf 1564827) (lf 13208337187768711561254) (lf 3375461)) (node (lf 12013838499) (lf 14161600707) (lf 7584194661) (lf 2031749)) (node (lf 128104447402121) (lf 1728595) (lf 141303419347177) (lf 1736856))) (node (node (node (lf 139273) (lf 139653412798566) (lf 139273) (lf 139273)) (lf 1387139475112869924) (lf 6241787937) (lf 3227925)) (node (lf 10671579283) (lf 105565197271196) (lf 62129454243941) (lf 3408241)) (node (lf 99517145063587) (lf 127008023044291) (lf 62129856929895) (lf 1753095)) (node (lf 15771984035) (lf 120960574963860) (lf 1728691) (lf 126455112319016)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 122610379350227) (lf 2089087)) (node (lf 14161207443) (lf 828762948696850582) (lf 15772442819) (lf 3375413)) (node (lf 4228128799) (lf 12819292319) (lf 1117024664621465828) (lf 3383707)) (node (lf 127004935774371) (lf 128656686538946) (lf 132507192058031) (lf 12080021521))) (node (node (node (lf 6198790635083801870468) (lf 14631469146) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62126769446957) (lf 761933) (lf 141304358904001)) (node (lf 100615582834835) (lf 136902151184565) (lf 1062977070778040516) (lf 3522881)) (node (lf 4362346527) (lf 12953526449) (lf 9224444023324234498218) (lf 1753221)) (node (lf 57728185999399) (lf 14966972619) (lf 62129856946225) (lf 15704342545))) (node (node (node (lf 647199) (lf 128657491050586) (lf 647199) (lf 647199)) (lf 3691405331) (lf 140202699612367) (lf 3383707)) (node (lf 828750302635278472) (lf 12819259563) (lf 128108608643271) (lf 3359079)) (node (lf 12013887651) (lf 8338874188302428700867) (lf 7584194605) (lf 1245191)) (node (lf 8560118005452542083208) (lf 14430150867) (lf 9445818464107209818288) (lf 15436284006))) (node (node (node (lf 1187977) (lf 16644964464) (lf 1187977) (lf 1187977)) (lf 1387139475112755220) (lf 6913040483) (lf 3195163)) (node (lf 981871590655615122) (lf 69823350956087) (lf 62129454243881) (lf 3539313)) (node (lf 99517413531813) (lf 1035945575395639430) (lf 62129856897103) (lf 15301640199)) (node (lf 3288703013) (lf 122609976631447) (lf 140754200363192) (lf 139649252048936)))) (node (node (node (node (lf 1122437) (lf 16644489270) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 121510733439131) (lf 210015244501054)) (node (lf 1243008891726479364) (lf 35737953558581) (lf 59930162274341) (lf 3522869)) (node (lf 10805829783) (lf 140200551833775) (lf 1925227) (lf 3539327)) (node (lf 100617059360931) (lf 1695823) (lf 131407411994831) (lf 12885426193))) (node (node (node (lf 368657) (lf 16107864176) (lf 368657) (lf 368657)) (lf 91882494649641645491191824) (lf 14832795804) (lf 141303889133760)) (node (lf 118209782161559) (lf 136902151184553) (lf 1062977070777794724) (lf 3342675)) (node (lf 1335331) (lf 5033730115) (lf 9224444022773874507946) (lf 15301910628)) (node (lf 89464347790445215167578120) (lf 16040845519) (lf 13577312605488510992432) (lf 2031633))) (node (node (node (lf 1695889) (lf 126459138850916) (lf 1695889) (lf 1695889)) (lf 12148170899) (lf 1144036915530088654) (lf 3260685)) (node (lf 50029859676187) (lf 1126004372394033306) (lf 127008828350631) (lf 3539303)) (node (lf 29139809902627) (lf 6778626117) (lf 132507057873069) (lf 12080021511)) (node (lf 1342097980676988962) (lf 14698602707) (lf 811059) (lf 17046896766))) (node (node (lf 1204243) (lf 34638307680295) (lf 7181492323) (lf 3162407)) (node (lf 6241361941) (lf 69823216672799) (lf 7047258153) (lf 3252619)) (node (lf 6641602578041397330052) (lf 4765294601) (lf 69826438324327) (lf 15704342535)) (node (lf 1417387) (lf 118211594469526) (lf 140754200363192) (lf 14362771508))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c344d282828d531ae435445338a660b7a470c7210eaa2382501c59d0c51266e2b6899a9403268c30d49ff80fa01ec2a085470baa162c3dc49fd832e13924fdc6090f7127e624589f78c1217c24fac50509c927ce37a86f293e3143c2ed49ef87ae0fea4f6c54313d50fa6008801507d127ae23c84a28ccf199c02c49e981f6038a4f3c3190c592796184862c8d971b3436549e380b61d5405580a7018d27862a2860c93bf09c404e83f093b326e43c849d1802603d44be49c78dde25ca45bc8b70a45270e2f78393112e0b7421849b980f201dc15e89cc936b248c137499785a214f238ac0470879194632887a88d4b062c14246578f7216342eb4651938619442fc87c08ca3270c4e389b50f8a265c22084330f821e741eb85f509da1a941ff836b0ca21ec428785050a261ef43da87950aea062c30d89a309a11946328893713b21e8415b87988ca313b438a871b0cae194438386db0c1a153c3de85150a121e543da896988ee25a2352c5f5053a1e741eb80b30d4a26e416089d093bb234c38346a589da143c28285130f7a1ed43ca85750316186c38d86510d4a1b6c14285df0995276e02d8755019e022c06349d9849e0a7449b87a1057e1e544ebc61102ca1a7e389869f04dd270e4e389b5132e0f5c220843300be016c23284190836270c3e049d58e2a274e38b86ec9387274c31c83390f7a1f142fd89d50c1a1c1c32b8715138527563de805f00ba15042a785450f621ee4282848b0b6614d24e9c79d0f8a27463d089cf938a24da4e6c0ab01b1271e4e387c0939718344e4c93f0c35271e4e08790938b1c5432b898e9387186c4c1856d0aea1ee43da84910a7e0b442f846c791fe1b1a4e0c07900ee26fe05f82b501ad26f62b7847f099126ee12782709373016c3aa8721018e004c045836507e126161b58984936302744d849b7849e09ba4dac04708a610f24d9c0bf11e926c61ac83f0935f059446745318a620b7a4d6c5090bb126ae24888809353150425049a78316132a4d2c7010d49268e38d89a18e021b6a4cfc1ef0a79267605f82ad01ad266e2ba85710f6a1ee44ccc4910a69265e023843e932b0044009849a93270c2431548af8eaa1c8424988ae932312242f8498f8e0e18424c6c2390385262e1aa83949313096c2f84987847216fa4c2c56d0991260e2b8861a93030b4c2f8497f834613aa4bec39708611ade24d85f08cab195435b497b8afe13224bcc23912e125de302862a92eb193c444c8890da525ce1e485bc92e30f242e3496f8afe132a4b6c1b1065525ae1af84a092d3062c267496784ba097c00b496585c21e824b1c28111b21a92322c7050c891996332805892c302ac138879892bf093c1414709826e0bd419846598cb20112327c5470c1d190e32787090c1d1906321864092bb193c384861292b71284445c88b0da5241630383df12091aee38186ba86cf0d1c1b3495987b210aa0ecc19d03b1255e2cb81a109c9252e1b8894a92ab00541b784e309ce165c0d3495192a2140427d87ec92a325444314953891212ea4a8c4ff0fe51b8627884ff0fdd102e30987070cae1b8437c85210816178a4a7c3110b3618ba4a6c195052d252e2ca84e29293068c14b4947886618424a2c2f70c39250e15e85f69283183449fc8e90e0d24f62c688b092771c34306493985ee0caa49bc2f70c3d24d615e85f8926313b4284850f12621d02499c5150c7924c6472873c925f03d4218492d868a0dd2495c70d0c2124a615485fa924f03d416f468b8caa1a2a492c5850c351a1e38086869247248430848e5803a006c472492191121a6a48fc477099d241e1818906923b0674272491b8da21a1248cc45b122f169c3144915845201b2489c5090be9244617282e3009d243e15b85f88d331c2c34c46d18e161b42486c8930d05236646c861c921715fc26946a18d421c5c35749098c3e0eac30e46778e0a19da483c26105291a2612c82a90529194e3298688920b1144481c391086124062c9862a91ff1c2c38448fd886a23ee32787090c2123e628285fa91ef0adc2fb48f587ae0ffa479c44107f923c62b684e491c70acc471469f8caa1a7a477c36b07fd23b615d85fa91d71b5434e48e98e2e1c52473c4350c21239623b84a491c7098414b48e184ca098c00b46818dfe1a0246fc2af0bed237615785f891b714142fa48d98e021c6a46bc25905520a5a46ac24f0542062c13984cf0d2e234e38b86d691a30fbc089804e919f11dc25148cd822610f2465c3d707f9232625c88c78ac6013a462c363097522ce1de88b2918716a41de806c918307bc29f48bf88f2150c29148bd8b1614fa45dc4790a8e148245cc4790a8e183c29088b78e0e22d638b86e0916708b403648b18c6618a2457c495002d22b636b87170d0522ae2f782d3085522a614084cb0d4e1b7637a86dc914f06340c7888f911e000a452c31d08ba18c2451c0f508551b5632986d49143062c140489f892217c244ec26704d2005a44dc537041a013a332c6650cb70114323c6470cb522662b784ca8c8319040014897892e0e4c29e48958006011432087030cb1224e38b86a09123153c307438d871a0d5a447c0590c8a1c14332488d8cca0162445c60d11131944386488786960d1c29a4885817e0ffa441c19d09cd220613085f090ff029c1f8416f82de09ea43ec0ab07e1) (q (ReplayFast.packedGroup 6 0xebc1e5464b813e192c3384a978a1217da54ac5f9055e0ad43e647ad856a17e2036c7ad001e002c006806c95270b042fc4a91856a17da547c6750ccd2a3613181a895172144222884483c3078429d4a8987e20d141ff4a87886a216a542c45b08ba003a541c96f06a20ffa540c1ef14950f1e1e383c50cc929fe40d8547102d29f621a885c8277048c09d4a7b844e08ac0ad4a79834213aa53ac1ef14d214da512ca690a6927461dd83b706ad25be01a803107fd25a63ed8a390fad255623f896e8f1b10d442b47818f021e2643a854710cd1e162b785208f0321d43bc88668efb289c2a384a08ef311e425047598eb221c42a388628eeb219c3fb886f12d2208222fc45f077e1194033812d0b6613641ff477180ce119a231c49904ba17c222fc46300d2117a3b6c06500c2119a3b4c3db092e17c23b2c12d01911d8624984e2807701dc01d475d8f8e0a8c3e547598a8a153c4304755802a055c3a9c3950a7d1d3e3a5843d07d91d2e1f8811107d91d1e1ee85f08e87030c14a473f868e1bd239dc035006613aa391c14d0e451cde3e482b50ff11cce27787ee8e5f205c15a87d4830309ec10481808e570d941f6472782ca09ba392c39306ad080629a82010a7d1c8e0fe817e8d431a841954721910e122c1ca85348d9311cc36485c68e2f093c53a470b89e62892382c49312a91c0e30589d0802f1d2c00b47018e6e1c1237fc7330e051bf639787008df71cac37f46f98e9e1bf2375c7530df51b363a386f88d8b1c9c37546c38e461b32360c7430d891afe39f86c28d5b1c94360406d8e761afa017c7210d59007e00f802e8077007c01d4037803e00da01cc01f0071003e007806c801b0034036400b801601b200bc785002d1c163b880168e071db400b47018ed2005a37fc765002d1bf63c480168df71e3400b46f98f02005a375c761002d1b363ac80168d8b1df400b46c38ef2005a360c75d002d1afe3ba80168d5b1d5400b406380c6005a030c061002d00d601a8016806700cc00b402f805e005a032c065002d00c6018801680071ab400140598d8a016235ec6c50d791936375864c8c971bac32546498dfe192233ec6ff0cf919d637f86748cdf1bfc337466d8e0a19b2355c7030d5519fe381867e8bc71c042f146798e161bea334c70b0d85197638b865c8cbf1c5c36041018d9a04022f1c6fd0bc5197637c85e287ab1afc1ea41018cf2040202cc66900b1011632e80448c9b197c02240038c9a000a325c64b0005192632480029183126430488c09497182452548af8a9e22ba4aac00f12a9229e01588a693a30f9c4e849c38c0e270a485c47f121528f601a8a3c9487098c52149af89e626ba4a7c637129d255e24a8956918700d446140b5805202d211fc073047d22f624888bc847b01cc11e409f8032027a11dc073047505a600d816882db006c0b6416b803605aa0c9c02b032506460158190915717a4455493d8c02227a496c601127922ce01a892c86f700d41bd4373806a0dca1bbc03506ed0de601a837886eb00d41ba403b805e00ea452c60511490f3603e83cc879701f41e540af804202ba058c0210161092e03d824a806f00bc01b4039805e00e209dc0790275225e01a88b2818f00c406340c980620322065c031019506ae01981aa834f00cc0d340cd806203321b1c02506c504f603c813c835b00cc0d641a9806606a21b4c607112d0d960128364830700941b440238046060a0c0c023030105fe011817e94b7008452d4a378c1628da1b3c02506cd29de28985fa94eb177c12a8169094529ce1308a4694e3044c21f49d593aa18721d9c5d30766176a537c3910922167c29a46f58a7e14d40f3856a8dcf1bd4373446988d2186a536c17903b529ae137869b8e021a6a371c70b0dc529a62af804e8cc7198c02c4219843608641404661808a1b143304a678a8a183a379c435106d1b2637986f50d9129964c18a63927e2782530c0b305091a4e52785bc8c8b1914001464784760114323869294bf02741384a5d8a8620f252dc08d020602c252cc4350c19295e32187188907063424184ca94ab15fc30d4a5388a618c24e9c5130bed1b5e4e986d694a316fc527c60f149b23fc37749118f4a1ccc4884a4b85be041444d4a498c0e14da523c19d05251b6e38086db0995291627e89869487068c14d4a41825604bc4654a3f8872184246cc8d90db528f618b88b29477089c0f84a39879215bc27a85450b7928de302885c918b231401284ba8df71bec2f148a9831611fc4544a3582e212e248ac033122928ce2cd8a31863618aa517c3df085528b61eb83ee94570c8422e862c944b059451289ae94531e24036442d8256100a1a9c42b085a0d4c1cb4a2788ee11e443446638e06198a512c8eb04dd288e1a38396944318c431483090c7d1ba638186e8943f0c6414d42d988620b642f84a1d8c6617d250dc5470c19286611c85c6942f13bc25046d38e020d6436984a092cf1c843aa8966942b16f44aec95d0ddd284e3058880915f13ec30688890945227638086d28ca3194445747158c6a17e2328c7150ca21ea41ef860b07f61c843aa889d069a28461698430941f0bdc50348af8e2a19443d483df07fa182c1fd875500be1e4405c85f1115e0d441ba4a0d8c72244a505c2c50bf5282631c890e940f093c308829f0d71281630585f08d73) (ReplayFast.packedGroup 6 0xa6c0e68294986b151c2514c338a9e1ef2618c57f185f271430d4c2d8a9e256a615ca39086a3082614c54f135d309e32885eb0f4a0fb41a583650bd619443d283ed06960fbc247802f01461e42612cbb90659308e07a842e98431bbc47f89e08caf01f403d85410a8e195a60fcc1b07d930761f98c1b86960d9260cc24f06061e7260bc42f05aa14f260ac0d901ae022c0664c1381560fba608c37d0f792f6e3008bda981f150c2904c0d852e2efc14a499f8c12267a605c2e705d2013a604c25d091e09ec25c810f041a013a603c26704d21bea602c31b0b4a18c2601c50d11d9300615d82bd006d2ffe1eb83ec97fb122c248881706fa20625fdc3e708aa03c42154bf98226013a560c3d115812d3e44e869b169e12925fbc50b17eb066c2724bf38ab225aa5f8c3130c592fbe2d48bed862218aa5f5c79d001a002c00786fa97d3123424786fa82331874484811904262232254c01d003612a25b6c3d916da25625f3c0970ec92f963c8800d001e002c3614be3849e0a7c1404be1821e02ba5efc56f100d2f76316876505352cfe2db8332800b001459f4b69800a2da2468c00511a12b5e0028ad694eb001453a4a81800a2a02031c00500c51db6002876c944b00145124061800a0182018c00500610196002806480670014019496f800a25ba01ac00500691cee002873a9507001454148c7800a231a525c005149529a60028a6891930014464404f800a013a44dc00511352d6e1508b5a8bfb00142f7896e804308c40ea40098a9e233a003c5150bf900160048007000a008437f4b8b8c1212442d08b8a97b716743154bd9824a03225ebc4fd16ad2f56285891c97a711541fe4bd1818a0a6a5e7c57f0c3911ee1ad847b09492f3618c897697970df400b4b418a1a2d025e4c429178f0efc29a4bc58b46115c3184119822e046430f4bc386322f0631885cd0c590ab61568bb6977f08a40d44bbd847229425ddc60f177323fc3584bb7817e241a5d6c217176d05260a48bac976f083c1954bb5810222525d9c63312252ec611c8baf879217125d6c14104dd2eae1378ba983ee0caa5d3c58d0c7d2e9628584e4974707b416f4ba18752132247dc8fb0d612e7e0f6853e973b08b41914b9b83da0c6c16f4b9985ee093c14f871b0e3e1a6c4d2865504de25b41404b9781aa036408f80cc96770b0c491c50d0bf5012e4918270804b059445740218096009401083f116760f6421e42ff834e13aa08dc2ff0506046c30f4b9587b20fca1c4c33f07112e4e302863097230dd42014b8f8e1e27cc51c49e58c6a18144f24b8d82720cb25c5c1ed0a6d2e2617b8280970f138c2738597034d2e1616185f8970708e42ba8a50970309c45bfc69b16c92df62a0860e96f7059427e823916a21acc1954b7981b203545bbc11f02792dd61b984ea96e70c2431a862c96e3153c00b4b6f8cba1c1a5b6c3b7085d2dae091813c93d7059c4f54b698ac2013a5b0c2df04122d825b3c0ed085d2d96386860e96c710cc30a4b61820a0bba5afc6d909952d760ff82de96b7093c3854147842a051c0ef4b5982f612e25abc2a502ca2d4259bc4750bd62cdc25046b985ee093c35c860e96ab29145a9c6d10ddd2d0e1418b4305ea198a5a8c89d0d36128c5a7c5df04dd2d3619080c89593124456446438ab6183a1bec54f08ee13bc2ba837d0992190c36c4b4b85520a4a1bec37d0a9e293a1bec57509de11dc2a785bd06fa2bcc2504b4988b6169c3184b478c6a2a4a5a2c125018d2d0e141821705092d060ce82b303ad226623f8898967f00340078030967b162c2724b3b804200941fa4b3987fe0eec4594b3786b20fb259ac4810bc52cce1a2836493db13f40b289ec9663186c4c1857510d12cbe013802b0eee2cb60b281c0965701d403985c4965307140b287ae964f15c430e4b2588fe19e2591c2a510612c8628485fa963f155c3074b1d868e0d92363c6c708e52c6e34d8270963324841384b1787ae0f645454b1591fe23ca1e3c075078d2c4e5818a2c960b2c142144b118aba12da587c66f013d2c361f382650be12c2e439847910c92c261318b07893217c2582c129085d2c0e081808d015d2c061ce865a95ff1e64005800f001a1b1257ec2ad15692bee49f861e95f311dc27984a495ef00343564af5801a1be2577c81f15de1f72579c8890c1d2bc62bf886c95df110455d884e95db02745164aeb8ece2a4c3ab4ae986c20fb2573c3df111d2b9624884ea95c720242ba880495c3201c2b8880895bf122454f836f118923ce35187190506187c05988f2838b01bc03981c484330a0c10c8a8f951e02d256ec79d13831e444e087a895b715d44154ad990c615c443041e5893207945244ad7801e002c0194ad1891215745684ad58916158425e4ad389122b4628184b8959f05942544acd876e288a565c20902fd2b262c584e2958f23ac1394ac5905214144154ac3888202cc4654ac187a6192255fc7b30ef6199255ec6d10d3212944d8827295770f5c447c0bf07f9061e0c48187111d2ae625d84b7041605fa55bc23906552ad605f82949567062c4aa4ab1879221c2557c3b907292ab600c801b04e52aae282850f079221aa554c6550e3d2a9e28784b88bff0b042ff4aa588fe15fc33c8aa38e32186a550c3bd06e52a7e244850509c52a761ed836106ad2a6e24484b69533))) (q (ReplayFast.packedGroup 6 0x1c841ec83dd072a267c017472180921ec4619836117ae1f040a787b90e42017c45987a9184e18042f888e10ca2017c51683ff13de023c4ed8453005e17e431287548e4318046198c2700be167463885350a6e0d8c1ca83d90e4224f20a7c0770f79011e5eb87c100921ec403e807b008e143c31c85da808f1ef402380770f71011e6378c6d184e017402f80470b66053c2f485370e43055c57e414f986631b4637836300be017402385b31166053c2f38c3b0f51053e02487b1184e017c39085f0808f30cc637836300921ec43e08c270a0a12e402383dd029e27e2023c0490f6214143288047005e05d46328a2d0bf60b04057414f829e2bf2638c609110d31be02487b118660d843d249f180921ec403e807b13e131b63e08b470f211c861ec872098d70f5c2f84a5f849e297a4f1cc2700ba017c3e285b30a6e278c29a4c6984d217c2633c2bd0bf53196613805f002a052c1b984e6986730cc3d44c638de2286203bc54500ed1cae130872a989b00440574c338ca22ffc3d24bd78a8201de03b87a4940b281403640778f8201dc4b0879095fb09a4017496180921ec449cc513036d243e22489248f6b02ac352c2b904f506de16185fa836b18142f840778f821e5403b84f90f6a01243d881b50f3a23e415a8790836b1e5403b84f90f6a01243d885010f7a243c3e284ed04fa2bf461386a5030a13942b6861b0e3e19540da81b711b618e449c87a08d4b01dc276879509f21ed428087bd121e1f1413e8afd00fa01ec4b0856d0bb218e43d086a5126d2bf632884410f5228b42fd89db119525863ca807709f21ed428087bd121e1f1430d86a58e3626943ca807709f21ed402487b10a021ef448787c500ba016c02f88db11f21e4431c82bd0f422bfc32bc2f717c501de03b87c083a709844fc40778f2a1e4432880490f62017402d805f13722bfc03b87bd0a1e01e43d0860f054a1c3434d85fb056a1e7457e824f12c101e631c85fe80ef017c02e805b13722bfc02487b100f201dc1e486570f422d1c16087c501ae02cc2fd85050f6a15d42de86f10f522b744d281d305421a9232bca4f1431012602e805b00be01243e287910f82195c61986330c6a1ef43d087a513722bfc631870d17ae318c38789f30e1a22743e087a500921f1461986330f7a195c3288791058617ec276850d0f6a0f2423b84a1147216f41ac87b90ada31341f64c638cae183a5ebcbd70f2930ce02f805d00b630cc57f86570f8219443c887a50f5a17e43ce8afd053a093c04e8b8098671f0449a87908caf195c3e080490f8a18cc6194afd80f201dc02d83ef15fa034260cc1ef0a6d30465ab8b6495fb0f741eb80cc958f0654149465780921f142a786570f7927062a78b5a935b017402d805f086a27043d24211865a0ccc108823c933b16343008637132525961278284921f18cc4d6447d88fa0504251472b86320a4a2b4c5870c3a085c4ea41d3849a30641278afd0f3901263e087a50ca201243d0849d008e3044395899d121e18e44b287bd0ad213ec0e9499d87ea0fbc1ed836483a7017c02e805b15fe1274328872b00f201dc02387a9145a2ffc04e80af06b2267456e81d3049e1e540b28acf05422b1a4b2c04912c92436142890d038130463da849d00921e843d28c110ca2011c3958c6306ca0f6c48783ee98c70fd4487ca93121e02ba395c01307ba1caa630c013015d304602487a10c72304262fc8dd1526031a62ec9c50c39316e28a85fa98b3004c1b24c3b984e016c02f85f107f6181c23249e380ba016c02f8441088a01b44f1842a945f112c4ffc2fb0c3d278e1c98c3a93ab11dc26549c187b201b2024c7c1138201224cdc259169523661ef88808ad3153c3de850913fd0eae17b847709e6062c46c84ca80931e744f1879505460bdc192861700fa01ec02e805b00be01241d5854f0a8e1ef43dc8c590baa175c31d86510a1217cc3da818b0ad21c6c62a893700da1ea4220860707be10a462983fa8ad30bdc03c8077134a0a1c05980d70f210eae02489e30f2a1e7417b832507561ee423787bd0ad2259e52b861c8ad3185c03e807b0ada15fc2ea85d70f6a142431d446f8ae215a21d5c05b00ba017c3ce8c5700da01244f1879505460bdc613860707561ef427e86510ad215b44cd8537072630ec23789370f521104517446f84721c6438e871f11fe27cc32a860d143211bc198456993aa29121d5c05b00ba017c3ce8c5700da181c4f1879518b61e6402482f7184e316429a839312ce17c41ec87a48093127402485690f3a278c3ca854118b60eac3cc4c5b85460594127869f0c1d0eae02d805d00be150462b806d0c0e1ea41ef83aa98b315b42c5861d0f6a1c6c23b84f30db7062c36d4c57886a250462a4c3b83de30ea62ac445126d314e1a6837493c71f0424e87a50f52074e328807b00ee01740248bff07ae28b41b28015068a0ffc4ed89e30bf6008c28681ad03a5314631e85f492c302744b04c4f8a8a2ef2626c05f07b20f741ed8395118200ba39fc3610e7d312e2d98a4898932e6449b4c478aae08dc2df4a8d852a2a3414c4c45861e18b24d6c07d00f6164c4d64c438a0a17da620c32302a60b7a61fc3e50be130f61f380f50c1610aa61dc0f5005d0eae613898887470e8c1d585bc98730e4c21448838a0e220a61bc35106e90dee1a8837a839b) (q (ReplayFast.packedGroup 6 0x21bc3c08b53147133b6424837d108d27063fb886710de20344e0882099d712542f84ce990f221ac5008870944f289c430847f10bd339e40e881b147220625e5cbcb0d7d339611483228a77049404980cc8a7314ec2f2853894eb182453a41c182ca0a940e04c398c0e0f9461c48a387ce228a671c5eb09120ffc1fe83bb186d32ae0068caa99c30f645b68a23085d337e079895899b7167466d4c6d879231b266ec3fb07fa0dc405e800488e311c41994cdb8c0218c266cc0ab1905335e05c840299ab122428384e499a702e404d4cd189c622946504b5593da150c5aa4ccf82520984666c2df03fe07c265bc45d08b6332c0d28cb70bda098c65c84ea996f069414d8cb707f21ea2665c265001606946134cc980660a6a663c5cb097133160cc829a99870fc43a580ae998302fc55d82b1197f2a1465ec19905312e962c98ba499770e4c63d4cb986de00d265bccb50536309c5e28c99195a00c265ac32117a132ce130829299630c540064caf936e139a441c489110532b61b784ea9957002c00786ea9953030c1f18402994f16842cf8004994b16542cb8004840f17642e882070495085622e80c50642019c52184e1042a100c1f180609947231c2ea4ca186de0dc40058034993f003c005800d0e013276642806d09ae17ac2014a538c06294a64dc6010b4618c264cc495092600c264bc3af06e532560ba827a9927069418f8292978b169c2d480049727044c1f94215950a0f8420141f986322e4a0a0c141042a07d40fc4bb58f4a18ac2cc8004975b067414b42ed85da0bac6384bab945a2c060878c70898f0e74215448192b20e760768c7083632eb4195826f175606c40fcc193178a05aa08cc2f7098e12041ce40fd8d661c3438d832b065a183c30881f9023203f458049438a32250a1cec29f049e187438d87190e3e1a6c4d288ff0caa0a0414186110c1e2eac138814901fe0e745da4a018afe28044aa4c918a0a2a7c2728a8302a614fa550c4e51542139a0f5c1eb0019323e2d4862a991b0b941718c70991708342b54c8988f2193c2a388b6990f179c2f585a70c620eec2754bf98c5618b411383bf001500be0178bf8980300bc6004c09805e30225b4c02f16d1234601788d094eb00bc53a4a81805e2a02512c02f14490036017800c801700bc005400f805e003a542c02f1509231e01788c6947b00bc51e4a4b805e292a534c02f14d1230e01788c2919300bc4644037805e00da01cc02f0071225e0178896913700bc44d4c85805e0124005800f001a00d4274404f805e10ec0274c8387ae0fc261ac47918693206104802298ff0ac455a4c7d891a123c37c4af5805e003c57a4c7b8c0e14d2514c02f08ae11645144c79805e31e422e845b001531e6017845d08b6003454286f898ef18ac4db829a98eb21e417b882e98e7234c4498c3b0bbe0a12605c02f181531c6017804e95ef00bc0078af693b300bc14b84e713b21392637c17b04f531b62a289e1149a16f2632c08b018d314e11581a68ce719b43394c3b831613e42674007857e18e40034c338a1a1392613c0c3053529ee0b88a7a981f004c0644bf78b5218c25efc50309c92f662bf880697af23fc52c4bc58cfe19ea0c6c18b031a05a25cdc5990c510306060806096f70eb41e54b6f824a04ac16f4b45863a18b257ec359185924fe306893f126d07ee0fd824a946728cc2184ae5834a139256fc71915bb23fc3274ad78afe0eaa55fc7590c1d2a765b7860c95130a7c15287e2887f013421f4a83876a0d341ca4005805e002c0024a7982ca01da50bc477142d29be4048bdf10090d9e1b38431085228ce083843e9427042c09e4a0583320a4a4fdc10f05dd27c615982df02a606a24f5c31f13b5278e22d85a30c51276e2d2862a93b304ac44b49b9908e209442687e90a9e0a9438549b7845601260178048935b1bcc306477d8a0a2b7a3aac5e90ea91d0e28f877c801313bc00445498a9227aa2d6c2650e8516ae2d5806b0b59267e1528b7a92f7153c52841878056061a35cc29f0d711cfe1a5873e8eab17b43aa496187b62a2248ac741157d238623c8c0e8f8b11fc4bd47c18bd62a0a3dec59717ed1ee63038bc48f6318245cd47a9892a29e23d2c60514651e8624c899e8f3b181c53747998b3a2b923cac48d15391e461da8c52895f12bc60d472181262d12328c02f001a002c00786c080fb00bc006800b001e1bf203dc09317b101b6017800b001e003439d405f8fea0674436405b805e2452024c00d15ad011e34d8076805f01243d8802f0f82143c023879d00b624a43cc405b8f8200bc02487b10a1e016c02ec29d0bf5016e03687c1005e2f5c61380490f62143c25c815d00ba016c02f871b0e321a6c47f826f0c22093421a89ad1409011e3e0802f17ae309c02487b10a1e12e40ae80470f42017402d805f00da1c6c34d807b00ee2bfa03dc7c113b21e9203bc29f136d01b63e0802f17ae27c431987c500f601f402487b10a1e17542b680470f4230cc613805d00b6017c30d861d0f52111417b807700da284c3ce407786920f5c1b1402f8f7a00bc03b89fa829f099c2f8402f80921ec43d2802f0f8a2f5c02387a10f7a017402d805f0c7a01dc3dc87c10f222b743d4865111b626e44b082f707ae278c57f87951732187a017c7a517ae01243d8814f0f7230cc613805f06c2) (ReplayFast.packedGroup 6 0x34ec0f18b5d04d21db25adccf703d6106420d8417086634ec1ac84ed0a1e14542848d3d1666306c0c18d9f19ea11546a185f11b2e220412d8c8d16b6268c30889751a8e1c343f8881b054205945a74d9f8c66367a67ac1eb19ee143c0c1804f0a2a306c284841d0836105c69d835909da36e4220843311022d7412d8d53191a33d26dcc1eb19ee143c0c1804f1a7a36de0f383689b6b089c11184ea9b5f115c22c8c8f001d33de67b8d8994e207aa67bc1eb1b5e0d840278db5068a107420d8441086634ec5ae82611b121d644278cf710f6207c49f8c8d106136266d783611b6a0d141ac84ed109e33dc6468d9d0c7636226dacdaf03d60da46d9c1e7005d36c60f3804e9b5f07ac69d8363083a106c0278d9183c636445ae41e384ce078c16f4dad9a7e099c37c4dab88aa350a6d4c3bf0b61348e38c88ff1a450bfe1a58345002a0d64276836111020bfc6774da78eb21c6c38c889d11fe1de46d488628ef3369c3bc88069b53299c4304da78ef22b3c3f84d9f8c06115c22c862b0b36003a67ac9a319ea1c6c4ba8bc89b2f181c6554d8986960d142288455079636240074d8d8ffa05943f34d898b2e175c10e84ea83d707ac1f2860b068e10bc1a589809307187c5e489831b0135f640f82f71061353e0cc822e9a8f200c4ba8806979320b449b881a91570f945828bc91956003a0f5cd471afa182c1ac84ed03d636242148d2511560e0c6758d3d1a7e1d646a78abe9b13182c6be81eb159a10bc1698d3f06c9305e31987a483d7351c6be860b1a76305c45184290856131c45580f305aa08240f586310a5e17c20f5cd3d0722362424c8d8d03d5362669e839100c6367c52484ad1b59305e69d8da71b12365c69d8da71afa36a46d588d9182e36b62488bca9b572c746d4cd3b1b4e351c6be84ad0a0a2f2462589f89b3f16cc2828b1c9b2718cc2c689769b1334f46a3cd891b26145c6a38d931b3d369e30587a1084e35ea299c5ed0c16109c2994da58c16305c2138d7b1792312c16f81e703da31c408786f91b52308a625c26905a2018c6254d9788a6369c3804d93895a36946cb8d7d0c1634ec60b84271af6364a60bc60b182d35ee1338d7a9b5304b404d4da788b209a407a87b1184536961b28d971afa22ac4fc4da38fde15fc3f84d979b2e0d923c0cabf0e1a1c1c44e88e90f0236866a8861a9b3f362428d4d9d90e625d44324d978c1635f4256814f1b2d366e30584c69b33206c17b882c9b2f35f46928acd11b21be26cac0f305bd36261b28d891afa365413389f89b2b35f46c48d9393f2364613486f89b1336241b24d8f87760efc2754d8d892a340c6c5c1a1001936266be860b095a140c1b18ce101ea36246c285f09b130b4c0da4d8584ce361245bc545116e299a6c3c0170d5a1b3437e856d16a93616031806500c234826c1ca6710f1360663a881c9aff20ac17b88189afb0f641b14d7b83de0b7a4d1c81710520bdc4d14d799052151c416497592ea1d0a56bc8490fd220944258ad7102535de4d088989a07340c0064d7598f632ac2d9477180d61dc2677ccef19db33b44264bcb80c601940308bca9ae706941494d719ac6303268cc9dd13c1054612c82a91a3217c40a881809adf08e44bd4d6d99ee294c1de83749ad7012400282989ad30eec1ba4d2d8a8a16fa049c093006107fe0ff815a9793181c1c88bc883d707ac6964bc78c0e0e445e34adb95b620ba696ca49136e34b42d94d67936e0a626b2c06d0f521cea6b1c08b006135666ac8838995714d4113853c9797002c328800d179632aa6b0c0670b651e7666d84910f3a2f6c22c86250f322924111806c9abf205c1be881c9abb0df44174d5b9a1e202a6acc83f06fa20ea6abc3b91445079607480f118e207940304d558bde0a6c14982a717cd354e43388750f02222450d4d519aa215d42b888689aa321ac2bf887085b30f943058d4d05b1350e1ec89ef1a860ffa6a7ca270e1a1c3c44e86e709422184431878510bd34f628783649a7734f430583e5069634ea6a6c31b08ae003a6a5c1e70a79352616784309a8f14441b24d4585c6013a6a1c451000934ae0978d2a9a8317c4134826712dd34fe25685f09a7b0d8c1b284ad07b2182c69dc2cb0be134e62298cf7112e18a267bc45319ed34de3058cff03ce292429e83910b650b6e16d84309a6b206c2a2881c9a6715bc5de4d318a7a07fc6384d2f901227844034d2d82b6018a627c7f510ee313c4184d2b80d2049c51184309a53002c37c4d27824e01841f3842a9a0f219443d8d0710d9349630588a31a3610a2611c00b076e236630583e7184506c630588d8829305240d84d23907a299c41f4d218b6201b2570cae11019347e1a383629a3b18ec2eb85169a37288c1a3806499df33bc43c4d1984b209ea5eccbd91009345e31c88dc9a2b0d141b942ff8a1a0bfa689c00b002d34460c588989a1f207c14f88309a1b26944af881e9a170f941f380649a130f941f380629a0f0df443b4d0594ae187a5adc867101a20843fb886f0f122d6a681c1e902b5340618d831d0019268e3f6885f10c2205c5e789a3156533fe11682250a6d33f6190831f001902c606a80d7021202c267dc47f099533e641e847f107533de1ef83fa99eb22744238a27094a1d0c40381650fe12bc6578887299e721842bf885e99e3062c5004cef90ea)))) (q (q (ReplayFast.packedGroup 6 0xe4c1ab8985144935f624b83930401120630384808b57181c24b839305fa16ac0f54d77893216ac0064adf90da21cc2bf8ade9aaf09841ec86071aae351c65d858f0b2228440798d7596ba28ca65dcd530df2125c65d4d578c0e0c5c18a8a110722163c16d8538951f181c07a8269151e241416f845503da002a6a9c49904ce2a026a3c269151d0c1618283071421222e3d0888a9a7f22243214af78112146a240c04f09010cc60388073066113260058af687430e842644d3b991a208a69bcc0b0ff51c9624b8724831306242c389d49a3f079c6384cfb80e601c419944cf805a00ac2674437886e156430649a989da0d644d4837687130e941c44adf95be186a67ac89d186933be0b28c3499631fb44d3881691771b8c47f8a1b179622ea044c60b011132a64b9886a98fb21c455885bc98bf1b9c38e487d816e00c21eac3d910f9000e00183d4895712cc1bb4089811212ac62f81b1109d317e0448c5f0a8221b443b887b0aea323443d8c4b12cd31ee30f861b1b0215d46bf4c5f811212cc2b188c7005e043c5ca8840989735f443d4a33809e2562451cc0b091e12342888c4b05e20c641848a3308ae228a519c31d0636002c53148a380ca228c219886d0fea20c4405881f14661842625cbc1178f114c42748d9872e236257acc0b030612f4288820902fe099c2f883df109d298e18d831d15e928ce0c5870d134a2f8a2d9c4571735108e18b8cb0873b23a44248bcf109502260c18089073a122c2d9842293030f94531442393022f1c2118cff025e28422d9c48b04ce1e840f78a33072229240b98c710b6603b467f8d7a930326041f283e70df1260653189810df1108e5e38d750726108c20c8da4930309a407a8a8f114610c469b8cff072231c44c0800a94c70e4c1ab8c7b077a35d2519c7a103de056c1c88a49045616ca1cec39d10f525064a0861c873b02241ce8a330bda354443b887318fa2a3c45182f10866298c30e439d81123544519839d05e2187438c88ff0dc621b443b8873109e11fc2a289e107be2f2c2904a338882368438e89f310da21dc51c8872873b28cc0c1839d097a05e42f782d3005e10aa603c3e5098d0e765198c07189605c462f839d05bd317e0f88d090be1312e0c184bc980f28cc0c1817909792f2e219838308512a3e07a88a316ba013c5384a338a3a0226044848b0b560bf4288818314662844079812f1af6302c56584bc946702240c18a32930304ac4c04a33891612f41048a3309022102519c209005d28460058af49303044404d467984c2301a2d5c59103da2922225c7910805105e007800517210bf61c8858f18f5022643d884f09da1444044844108a2115443687f510e628040c2818b103e09840d88c7d184e0c54005408990f6213c605884107b2105c28884ed0f0e1efc43687f510e6202c40f847f0542093c0c58ab314021b6436f8449089619e435489650502022417e8a8e882f06c4246848f082e32a42d5495b96ba013a11fc6630d2208fa497c20918e11e761ef8a710f032d6c21445ab879a100a256c17d18e1108610482ee882f1e444978034879b12342478030851721b43e288728307182c1bb8183082e0f642828c1b0be22c741458a10830734ec1bb828b0306336c30186311aae169c26c8bf703d60d8c4f7884e83d70f9400780f30861060e305818307b20a2c0f58b3307f6213a0c1c18303d70a2c0f58d3b095a0f341ec804f06c216ac210895b03ce1e722d5c1eb079a0ddc1b083d9095a013c281828b0862352c07a8d851a7d12d63f488491096204c0c58cfa879b0a2c0f58d1f07990dde1bb8d88879b0d8c1f28a3287831f9c0c5881086ef0a2c1e083770c060f6458e8c1b130210c21e0c3770c0634ec1ec83611a7e35b41338cf486ef0a2c0f58377166627bc3c08d3b06b213b4677804f1b6e2f2a1bbc1eb0f02013c1ec828b086634ec27684ad096a0d841e68c4b0c1616ac4ad80f5084203cc62f83771a8e0f0403182671a0606144248611109a1c346bb884a98bf317c1338d3e9a8f16ac1bb83c1193d1e0630587810516143c59989ef0a2a306c1ec84ed1a8e2204646885115ae268a6a3c7810a1e2c740f58c1b1a96013a69ec603178133de63987069797182c0278c4b0bda12645ae80f51795312e3058d4b08420e440f18c4b16b91e061ec828b109e1e0459983fa99d3151c4144c5f806a00c42004b5b8f220fea4adc43103c62d741348d1a911703d437c479d8c16013c29e84211b211e06305836107b236b41348d3e882f14140c1428b8516362217fc7f310d620740c58ce8851707ac67b82ff08aa114c5ad84190836105c220843306b213b43ce8b3306ca306c6d583ff002617c46cb87810a1a0a2c646863c851717e462f828b018e0af46a98da713051e0627684410f011e760f5804f08a233dc20e841b082e34ec2828d3f06c222cc6d581e304d2018a3bcc7e7107a20e44118b550ff90bfe0f58a7105fe115c68a8d3b19ee2d6c0f5841b082e10cc1ac84ed1a7a256c286879d183617c43ac825b11161de4423495b96b634f40f5804f1a76107420c841b08662d742f68d4b06b213b43ac8a2712b6211a69ec1eb009e34ec20e841b082e34fc1b081e319eb09a438042ff83d629c43b881eb16b633dc20d8417009e33d469e8da905fd34f60f5804f1b6e33d60f5841d0836) (q (ReplayFast.packedGroup 6 0x19e63d887b91b861942024c049001e00145f58679143d0b6e22b85a3072218a4460853f1a160b6a6e4c7b10f72370c03e4dc78a1e2c4208cc24f053e046468e4dc588b22d122dfc24f0bc508ce11985be9b770c746e14cd399a6370c4ad87b19b7609a407a87b09b8703cc6bd8dc099a70c6c680831d001e334a6e0c06708b236f45fd4dbf86360c7403e4dbd872607aa6ddc60b0b4a07b457b84971b730e4c29f4d599ab2210a6dbc43f0ad536be1348b5d13f6026a4f8c261052a27c414d4d9f8c3e186c178856d1aa5347612782f7053e347261fc497187d3026538842e95ab35744144a298c6e180c60485b314522b546cf4c098c0618dc31685b315a908760bd8c0903b6075c10e81ac9623122c5884dad8fca34444074da5863e36926d5c4ef148a1b5c4d34cbd856232f208cc119171136a61e585d893b70c444ed4da7862236926c2c00b001e36126d2c6331b3f166c3154d978586274a6c2c00d0dfd192e14f807704e205843254d478ade20f2467c2050bad154e2a98167119d11be2a1846e99e700446794ccf84d2333a65bc31f196d31ce0978c72980f182c6034d3f8c16351a688c4f71a212d2e2da8b4a975700bc5d549eb8c0227aa613c265184d08962ce8adf092218045ed89190c52117402d84eb00da0894541853e9923123469f49838c2e260a08cc02b0231288624a8c908d430a7c35042d9863a0b6238bc605144112a6254871699e70994679497b89de25ea107c4ef041d08fe039823e999f17b46c24cb78b5232da64ec005193931ce0338cce96fb062c63945ab801e16aa20ec60516f907f624581fc8837106c20e418989e606220f5c60b03d536463018dae9a4f04bc6934d398c0634e2263c609098d2bde2d28af6969713045a54d4b8c12352a611cc23187935360978d4c975708345d5497f892a25fa53dc48f14f5278e30089e294eb126453a439b864a0d021c4c39b071135ee3048d7a992b097464a4be787ee2f9a6c4c347072900be106802e9ac315dc4464d5785f2161c31043b38bb60ecc1e54d3f8ace12da69ec4f909ea1fca604c17518110d061a087c88def1a2c37b4d2982ea23121a0c29f0f99000e1a080029a3b178c07e4b1b963603f2689c4f112e934362798c349a0713e43f64cf7908e1ffc41287e916aa212a531c01307ce298c2184cf381863032350c6a117c5337e0c58cf6800705840014cd380161afa3c0c3df0f0132ee11481ac988b01a46b04c05841a12f25a5cd510ade21d256ec00d1a25256e005895a88c718d462241518552118c12c81510be2303424b8d6292ab096456e86d90e3225545e7818505e22d2a5dac8510afe212a5b8cbd910192bd6679886695ab0c441898a1092f708cc2bc897a94c70ee41cb48a3909215bc426478580d2019c2d7462f88fe1e120fec43b009e2da456a81fd14911726090812b01ad16ae005800d16e21afa1cfc089178e02241cf8603114618bc2e48603091616342ae85aa8c5f0e7c04488a30b67180c2d945ab980a16ac29b8a1103de2fea2e4cbb515ea17243818a630c5d2ed65da80889147022430185cf11452fee301831d1a8e0182451c8a315e92f0e2b188c701da28ca5dac60311450e7e0448bc701122ed4044860317820224301831b063a28441cf85b284030e44100439f873e2102445cc0b10150e7e2e7808906360c7450882f10c062f0c43283d9111621cc427839f103e21b404484ed17f610cc50d870d0e26227434d89a50caa1d0c1ad8c0b1016093c418881f0f7e1d344058d0f140e2f8c1968271010204544534bfb87b2180c3c0488b872216ac4454bb5861234f25bec26106322ed463b495b801a003c35f444b8ada07e220ec41d12b5105e30183df08a62b7c2d98bc10b36105c22986030256049c225843096cf022c0644af78636354c03148ab892e0e4c4554adf8c06114c314472587ca1c92563c0b900610b6e301862705b5083e36e89f30af2275410785be944b03d4032420184021202482c3d901ea09a46694517841a013a08ec1ef02b5022608e80890a2d23be043809e91d70b9c02741ff84ce07fa08ec11d10f5129625288eb00ed1be66708b9486ef02fc477428b932a31a208ec089023a0a2c56f8864860b098c563428b909e13b4420886d0112219423b828b0e36268444e89a906ee181c1828a8f0df2340c5b3430590820a2c38c88ff128e181c182858f0b2228440978cde860b2bdc044884105161c6447f84ed10da219423b871b134222744d48377128e181c51286f901ea2fec4828d2907960c141218b7d1a390a2e42083d90c0e0474044861b0c3e15b41788b6701ea09a45ae804f0516085a5b3cd5307b2181c65d86f90abe29a41c9804f16cd340e6bd85c901e60bf2512c49903de23041338a7514920e4402685410902233c22a815d00b6340a1bbc3d90c0e0e4c51280ed087610ba145c60706ee2c745b38a68842f0f641f6411d811213b44328d0d1082355c40588730a9221b42bf87bf0f0e2b7436c87190516255430e83a9042e047402c868f1b11152669f85489b13051c6444d5787b21104173804f1b3534364208d891a19334e0518cd29a1b202c1ec87bf0f0e1d3422084810abe355c17188311896343c07e8d0d01660ff44274d898882210417384809aef093c479488b911610c217ec49905fa35da512c607092e) (ReplayFast.packedGroup 6 0x2a3e1918ccc92af019c030826919991ab64ab800c8b6335bc30d446f991a01b670b84410c1606c40368509084e11bc1338957001a03cc09782df1af636540a6856d1086186c38c88ff1bd6183c2a08ad288df06c470b806d0a12109c3058e25131211bc2c58ac915b231c40768daf1c4638ac642446f8362182c03685091c4a262470b846f01e6333c70d85b1069a35922d8c60b0362385c036846f00ce03cc63985091c4a110427184e714e215b40d3842f159a38b4421861b0e3223fc6f5446f8a12109c711846f1c36002c37a892688df1424213801316c5109e1dd83bf09c5109643c84fb10cd01b62378e170c1606c403685ef07ca0f7c21284270d5a019c09782df1af6054c2d88b748d5b00340f482df045a0dcc3d4442780da0f9c1f281b11c4a1cec00b84ed0a1a1414356406d8c1606c470e81b10c1626242378e17151e13b42868505084e322c03680f3199e01841c98b051b6e14d40c184d90e4901b6005800f00d9109e0d88a8f0a0a182c70b84410eb215940c1842718e6384a213c1b10c1611bc70b84671a42109c1b78d40884f06c4305846f1c2e11046da8e0d124e018c1ab84271881322e6458b8a80db01f403684c9002e15b42d58bbc9c1b388470f4c4185be0984620860e951f18f47068a8e96c7119c65c8e0e951f11bc70b81b116c638bc2338e0f1c462a3c65c4e2f96c606c430589891c2e03cc6d7cccf1c360e4c6b2ca711609333e096812f1b5d2d8e2378e17036235945b180670ee21bd4711892719712d8e0d8860b08de385c2208d2101e631cc097884313061c6447f8b63199e33325b1c759069a2d8c5824e2b8c1616840f6853f124e0e4c01a4e13957e310638388e91306210a37ac223044e1392237ce170362363c237806b00d2182c2f78d0b084a068c620446f8362385c1df83bb09c6143454f8d8f0c16262437a8e2b034611ba37ac1b10c16385c1dd83bf153e138c1db86f508a201ac034856503060e343b68a7118451de6150881a8c33340c25c446f8eb211bc307870711d218643bc4d6f9c2620fa56cc1e70abe14da30cc8430c32260a37ecad910cd1ab62b683e507ce1ab435f8d6f191a1bf21a9c60b14e20d4a716c50912a612dc0e485cb0bed38ae1c8859f118138a61dc83b512fd2ade4198ab70fed389e1ef88349c4b0f941f38e1a9c47383c02d889709c9388611685b098bf148462f861c9c3f08a42754e1d84ce33aa70dc033006a139a1b3c367071b0db41c64e17836220d4538860b07be30f470b8e19892612546ed4e178be2099c65c83fa9c2b200c12788169acb139c271822b0b6132be6578d649c2715c441e4d958c1613940d081531b2a3212539c2b314e5384624a86ff89261bfa707c4e7136e138a706c8db0361382e1dc83b509c536fe27283bd09cd35261dc8d488ca30c7418d8d011b7e0124007895b00161944264801708ee153c6d5439b87361f2a350c31d06360bc457f8d011b7e0124007800b0ca21324350801691c7357400288e29abb0acc50249278c16249a4a2c9451ab9261e27b89869c13374c4044e0790de21e44198821101a1fdc350c23903161a82702c26700c535766ae882a9c07123424780628acf12dc6fa85669a07372c6ee492784d2249a370c6e11a0508be0ee822e9a07340c42f4ce994fe366417b8ce88843019c035860b044e26dc16f81d501da1082700c015157137fe21088c89bfb182c4408cc9091a23626fdc48b03ce2da429e48e384c20acc471805b052937e63eb87db06fa1f5256acad5105537de6a8861c9993053c1308881091a0f346644df58976082c25b49459aa225126afc8211abe20626e9c24f053e012a3cec7591ba6218a0d8c8350362114c301879c9b8701a4452831d1b861e122b5c04d0ad537ce19c85fa8ccb1d143bf87b70cc9377e39e87770f5e19926edc0350062100a0d8cc8d0361376605f82b51bb22ad2624c515036d053e247814e8bb7176c2e88221049506c660588430f9e20d40d88ddb1bbe110441187e7102231243fe4df181720ffa6f7c547100d37b606280049bd7183c6f4c83d0a8e20e2583c267160d375e6eb8d7f0c3d06c60d885151bcf06dc3e74de387be0fec1fe87911bc5375e52a8bc8843b144c15d821c9a47208c4af87fc93a734f443585010fdd188615989d2836306c46eb88431bbe11046918620836320d46ac83df036212342478ce3018625ba3bcc779107d281613083151409291643587ef0a8629126f2c29f05461f824afc29f12bd18863108d7f0c4229546cc4cf190561f94678882c9bc71c842184dd79816375c6ac4de194e230f26efc60b0f3a20d26eec20d05dd253605f894c9bb7098457380bf056a2ad422884231819376602d82969baf20d41ef848b13f206c4126863d1076208c3fe883f108620442ba82f7053e258c1e08d970f9d375660b86330b66327c6e2c60b1b89255627989549ba7217c41487ed10c2374627b8d329b9f0c641824dcd84ae1922237c823107220fc421883d08de1f9a5fdc85f10c6219c3f684f7134518866a8862097d311645fd46c189ee2ef20bac48f091a2fa400b86cd0d5a1bf40ba86c09b9701342b341758ade15146e5411d8916096c0ba811c9b9713dc68886d7130d2fae25e818309710b6e305848b0f622ebc18e82db193d2ebe3d887b91b86327a50fc4f5175d))) (q (q (ReplayFast.packedGroup 6 0x1d6409d882b105e20b41e4856f142904ee1ec813b05b620646e9880485b70b6c2d58615049e0a7c58c45ab900629bc40388bb0dde28e216dc81b079216aa09dc6d71011007e00f82db027621222d7c86b13a628643f7413b82ea18cc00f88df1272213409d85ae91bf05d43198035104a274c426813b0fd234cc42548d9849e0a7c1ec85fb0956236233cc3d90c0619e2349c89d0011118e36888ff166e10cc50d401f806a20940ba8633006a0f6430187d10d261ec458388df11ee118c1618c15003e19e622b85a30722080421884971449118e0ba87d1061e00d431986930c060f6458384631206274c28b892710be19e43f7854f05e2267a493c24f0c6600d44dc446391be1ec41ec860308c62bfc24b84570b460802481c1750c66213200fc00b001e007a47bc13d021204341f748df80d23702349c30f07b21d643ff86d711be21a440c885f09f60a7c127869291bf0c3c3ff8813053e093c2b2875907b226e416185fb030623661f683f1086602743b8cb190c291b5e435881d10c621c414f824f09e21a4e4ba89b11701118e3d8860317d21b1457f80f508c519466e080488b5f13d41e487d90b5715bc34945178ff2205c3f183c90a9e2d5c63144af89de30b21eac0a307e10c3e1ec8c130a2e0af41ea81830bf505d630181750f6237141878b85095e18a42d18be4861f05d4301830f0c5a114c5d7430f8b5605d418780350c0616bc31485a30d4116be22b86a08b57180c0ba83d9160e1ec46e2830f006a096c2f8876913f211d44a185af0c561ee46e486790ada012400584c919a616ac6d580168b5f1ec46e286030b5e12bc31445af8ada168c32844af88ae2f9220bcb1d0a722c74257853e82eb0f64301817508ae18b46a4862886f71b5c5d841758c0605d418785af0c522b7c22c8c9e861f375420b85f482eb1e940ba4221895e060a0bac6031462180c116862d08a605d411080a30bea2e141ec830f0be20f641bc851909560fb420c87951c090c3e7018518844317d41ec83f1061e1c020bac60307b205d42f880670ada08b44db8221044e249c316845306f209841bd442186c2330a1bdc60307b217c4316845306f6096c1338063084215943b8818319851dc601c8c8103a9108628983611bea32421bdc3d904b6099c54780630f2a0d8420c837a82eb180c033856d045a26dc11389271c06159401a862d08a617b45ee81750072106c6058221045a10845f0818317290dee5f083f282eb05d46058a8e861f0f642fa84ab07e100d631a8035061e0cee3018457122d0c3e3018635006a2fbc3b88b4717c9090636889c6806b180c19d80350ee218d4301800b06222fe4493413b8a8a212a01ac603067600d412088d9168e18d4301830f12060c4409d862d0c56114c2b6837b00c6123c28c88f686f7090431a8603168e236401a830f12060c44316845306f618ac2b6813b091a237c47bc8f7151d240e31a85af132500d61208497093218d4032860313b61dc401a8d43193d09061ec86030be2099c1ec82410c0631a2380c5650305118e22b89028483180c120833b88ae2dca120c60307b217c43b88b470c6a0c3c12089db001e17f4380430f8ee218d43018463061e0abc229862b0eca359a120cb75057e1c5209dc2bf0c6a0c44120862d0676042c09d4b758c0623643b88b470c6a2f9418880630c5a18ac229856d06f2237c47b8a8f06c22ae2547c84d13a6289c42387590fd22a3c3ff8b75135e2d4c6734b75934e1ffc36c86d1135d2a3e434880514e30f244f68b530b79237e1ec85190f2a12ac20c83ec91b31dc45a386350c0616cc6d38be48ee318d4301845917e116862d08bf48dff0dcc707436386c62ae22d8c19d05662764523443f86de0fea1b3c5a10a7d0d4e0d8843f06ce116418e8cdb01e61164034835286cf10fc0d887710dfe09f42d883670026378422b88d9009116c618c84951486068c5e2872b09ca17cc4bb4367887e1dc437f831904c209f430581b10b620d9c22b8049192617cc64745b18ee21bfc13e843f036216c422b80490b52018c0d287a9892613923b8c43f0c1606c431a830916e6323c2298457193d1bfe21f81b10dfe114c22b87a914e21dc23d4c015001a0dcc2d487a88ee310fc37f8453019a06c43b8850d0076115c3058d85063634240318c8f092617cc4c480b10f9d1dc621f86ff08ae06c446f877114e3004c00588d98f62236246fc49504ce003468085a91b291dc621f86ff08a6033422b860b036236142d48d0900c61d84249834d09ca26240cd803b11be1dc450548df8c16302237fc43f0c1606c452d8de111be0d9c24a82671c4e17c21b3c1b10a0a378437f8de10362182c21f8a5b1b0a182c0d88d0b06ce019252dc31b17ed237e2d8800d0362125421f85a709c60dc441a477181da296c09e80d08b6310fc30581b10dfe386c2378e2317ee003a237c5a706da138a21fc60b0362385c2378493092a124421f80f3025e255a21fc1b10b621424538843f0edb18e446f443f94e216c40d8850908de12542498e17087e1144708800b062a332a21fc4670ee21db41dd83b1077e308c274843f033a092c01785d494e306c42d8850914e218e42fa4a71836211bc2488495092617b43058e1101ea2a3c03588d994e223622d8c1b108de12242488e170882210c6f5870711d216c25b1c9a512bd) (ReplayFast.packedGroup 6 0x1e4a1dac54710d10e7e1218d4e86230c7c6624201876a0d344be41278f0a049c318403590da11fc2b788b6803b12240da4003800600743d880351b7628420f2cc39085603a453481e4810f269c3f94049891637d201ac5a30722230433c402587b210ac5818b948007080401a801d07b2180c439886d000628a443b83c90ade13d42a28a390dde1b8c3178383085210cc50a4003804a007401a886d10e60804301840508a60e7c22c8433009e01241888865006613c4605881f106221b423f87870e9a202c308870d1a1e227434d824f1ba609bc54e8743010e000a22cc0350c061e02122c24514d90c461ec8bc3029e0c446ed848d06c237d2024c3190091114e00e86030c7e370c69c862c862303d43818a6308620eb410285d48093180c13e826103f22d742cd859901e6012216dc48f02e612e2105c31b0c59076e12381db04161752145c31f1979080600e8bc6806b009401a859d0922114c3018a5b0402229464e4035804a114c1ec803509120a2c2c9850314a6252c22c8e22851700d401282db0b4e16a4301848907b217c4229814f04d20a2c6ed42db88c6009201ac035004a164c22983d90c06296c4528c9d06e20fea057c0f112f900d6012831108a600741ec860314b600d423185a70e06386405785a705b6230c657446388a6007438b4311803a180c012845306220f6438b85a709b2100c057800488b301a4366445789f621921c6c4b303050c462d48bf70c520c4431f4331899213a216dc493071a003a145c01d001e02be0578dc4828725c440440af991a18fa03ec48906c2053c03e85f0806b180c52d8365163a00d203ec2691c3500ce439854710c9009600e884e803f0594405401d803a007c22989ef06de0dc41ec86031c3a0094381896e803b0074012c01f07b224f42ce84910c062c1c3d882690cf21cec16d8dbc803b009400e860307b2007c24485f10a0a38744c482691c360d846fa84bb096e2ae402781c912720fcc5d28dcb015d007600f8bb3003a2c7400f86030e0200cc52d8365006b124c23781ea8067007400f845708b2345460d85650306383a00ec01f0c06007431985b30a12164c6e2875c803b180c1ec801f1c3a009414e8033006a1afc52d83ed07e21d64219809d003a0c3c16180a300fa069c2f98143105e1944414414392a216ac28b828b0eca15b43d486c4803b0f6435f83ed009e07cc1f8809d086600d43ac8025053a00cc00f86030d860aec6618b0304d234fc21881b505e20e0c36b88250df6050c27d801c8287205c3b28802803b0f2450a857308ea286c2318c2d115e1c3c358801d06be1b9c19885270286077c3478b8d0cc11bee40d8765100d1b0e70e82c51312029c24986c28d7f180c1ec801f1c3a009414e8033006a0fb41f88759086602743b8830f0586028c3ce86fb0c06364431586bf1b0e1b1237dcd4d0d8a1d9437d479d88661d64012829d0c4e106c12686150e1a1a6c13887fe8ee30f641f6804f003e00d43b8850d057617d4661862704d2106a3b8c2e705891d765188c84804b007c47c8025003e0cec38085fa8d9b180c318812712fa10c41a687608993124c1b9433b8c662a5a012c01f11f20cec01244218b2622c219dc033003e00d41ec842112461d2c22c803b16d6305203ec01f0c06296c01a833b1b8a18b43148d010e06256c007807d09922bfc2b686cd16aa005a012c01f1642248c2fd8c0b07b20fc404e83ed0866254401a87590066007c2608cc304d206d436b84750eba2b143fd80250fc91d7628b875d0ffe1d961278770884300cc00f803507b2180c1878b2112460fb41f88759007610cc04e84210b9218c42b6828b0daf16ac4174651905a1fec3f284d588f20092145c95d0515108647b8c148067007c1ec86031356180c1ec801f05b200cc15a82a909aa12242828b0d0842386a26ac03309aa180c1ec8c1b1101135615482b5063209841ec83ed1986106c69f4033803e23e401942d984c633aa145c95112e500ce00f83d9164217ec2b2818307da007c1ec860306322204130841b09aa18c200fc03308a627bc00f83d90c060c6444083511ad904ee130841a8067007c1ec803304fa180c18c87b1160e1ee43284033827600ca0ccc2a50f8d05d61e485ae8277007c1ec86030632098409d8d3f08ae106c6fe413b86323322019c1750c66007c1ec87590aca00cc15a85fb09da14640c183ed07e210cc05186150e1e27cc09d81f90ada31f46548a39109904ee22b84590c4e10641bc8d6b060a066403182930bda0d5a019c03502ea18cc412801f07b2180c01987ff02760acc16c81f906320984145878501920a5216cc45708b2189c6b5819905320a4c132876482771d643ce860f13a61c343878b5713e61fcc3f78a390fe100ce00f83d90c06096415485f1132a04ec0aa803306aa0b640cc82db11d610a216dc45708b2003a16cc1a904562efc60687650c6104ee154825911ae2d34149401f803e114c46581750c66370c16d89ef06d602cc01a83d90c06378c3c08791061e2414219813b029e24e41e6896f13a617c41b082d9049a320c529809d019e15b436b882f18da20b236bc5ab0dae21a440c88050a8a236236bc6d71512012a36bc7f90fc234bc6f28cde8b57382440e413b93de232c5998c83013a033c09d84ed0bf50b6e1ec86030f622c1c33c80048277)) (q (ReplayFast.packedGroup 6 0x31941f8468f8d4e1b7432986a30da211dc0c58c3b02ca07041bf8af88137026c03043a5903620b462a885687131fe440b87270fc5050e11c85b50a02050a0efc6050c6a264a02cc3a503be1a3c35e8059089e0e22189c3130015309e3f885470fd91a9605086a49457062c4b149eb93c627ac515800a9847354c5ee424b84961752604c25d04be01821f4c3e9029d2fd62448bdd07c234a25d8c50117612a9e1df8460948f0bc44bb49d997ba2622134c48b0aba2a9a0ebc26900c102de0ce850b148e2eb409589d9194a326424a84e9018602dc64b803903b6008c0eb4bb997720cca55bc86717ea09ac375cbef07b21bac1dc829d191a2ada1dcc1ef091612dc1dc8d890f412ade2a0855d16d221e430787130caa2adc1788bf9820a35ea5fac86712721f7a5f7c60909162c1c4fc8ab904d22fa61b0806097cb01f455c4be19b7e139c5508d151c0116462c7859100152f7e5ee89908243048408f829a874313bc2bb83a10b7929760348a5c86bb19141ae865a8773179c2f58537077214f25eec3e307c201825e3c6290c561e94097800a85570aac4834ba38c120c545d14bc58152044c1f74bc3857a02ac06a4bbf86e2109c4f74ba7809e2ffa3a1c4330e8629f248cc919174e2ebe18e831b00152e9e48c862d191e2e9622e800a970f11144e54b77887606c2052c0a500c12dd661c8c3d00c129265248a830a7121fe1b2887f00c12b161ff8ac507f512b625684b896e71f7c5b2c5710fb110b62488a8316c9019665c84eb00ca016a1f2c3e707ca0182032c12f0859018e2b8887680c30184032806300152d9629484e296c72dec29a40e98c0e03a421741e58c0e07925aac19d0a162cf23e0c5970b2a002a1e6c48f079a1f0259ec49116792d4e0018844969b142c0d34b39985e21ea59bc85309fa1faa356c2a7156902e62f2894b0bce27bc1fe80b9017a1ab465c4b1d8026330a58dc14b034d2c6622e845b00152bfe014802b12ca1d8a10dc61b0436187a50ac3c9086a2852190c32100152af66a3883e94bb01ac191434f95420d3c27349878a9e29622c3ca5d10710ea64928585075213420c3c5df04a2094c32481870cce161c265496f8ade261a36dc18b0c3a258c38d85df0db5003e0b28abc801b0bdc14f824f1635002e6c2800f001a002c64f83d712dd131e02784c686af0fb420c835695bf329c6dc4933926617e256ec2c3170a24ce49985fa806302f405c86ad00612b3e27185eb19ae3862562c3f9025a383a547c2bd04b226fc55a8121142529ee2448a9f18a6139a53cc88306de067428384891b7e16846138e1b04c6290c53d8dec94db0acc53b4a63805e044c24b83471a61294e1ed836107e600bc25e4a318f56000c3e14a29887a28b2512c3d70eba0c3c21e8c1293a327442324a1196a22d924fdca9f06de1224282877d029607241b149998c0226624efc04d0879275621a8844938f124c1a28b869373069c27449b190a6151c42b49ab902a0bdc413499f80d6092a4cac3531515261628a88ec92fb2d744fd496d926e0bdc5b1871a92c3182c4ac495b888a2052045c3d70116250e1f8836500260d144b080c7025a0fea045c3d7128611044f788cb01162ccc661494392861a6c386869711d21f7c58185fb057e256c4aec9370f95256e30883d7086610d45ff8827163a182c21749438bf60a7404e87c904e2093c3e5472587ae0ffc1fd812d0e49249e46c8c64920710cc5ff48eb87ae2ce446548d980d204b445989ee8e4b3164063455387ae0fc4661808b00260f564658d6907fd037643d824f10ce1a6c46c80dd053e09bc0b28c5b0fed037641980dd10f204d631c8a9281bb23644218867113a13ec2a780dd026a0d645678a170fee248c437413597fe214206ec8670a9e093c46c88430d36227421980dd11d621bc23b8a1706b204d44ef426d8e4a26146be4135879e2a72080c3dd07a9037621988670a9e13ec46c89a1113a0a843fb892310de11dc0048553142e16ac5f9816104da0d6c3e1878b0ea218543878711079227cc2de85c70aee08ec32386910c82198c06e813502012366433869b05860b0415a88d891d7219c590892310f222c43fb48df81b203541fa810d16ed2366410883314f21fda46bc0bf0161230e46382db18e122de0a58aa09163059427e854f16a122663138cbe8f7314342fb47b18a1a16c2233c12d08c3118400184668f5321dc436889910e5022600180888f3b33b442847718bd21794523819d13b11bae1ed83dd0dd51d9649c803b0ebb02b415e810b01b11d0e421885117fe17ec47c84aa8e770bdc30880fd0e261a6c4d2865504de25b45c44717934a03f2002c3fb07fe116c22e8095006200142d287548e07168c2ce8374822b045c08a82828e03003c56e46fb8a0e2d6236bc17911911b362a5854d008916a62d486288d8b093c4454047808e1c3210ac21519690dee1bd89a68d8703cc4be45638ac6175235fc4890a06138a33ccd23102119863188ba70c5916ae2bc85aa8ca3054c0d346038316070a0c0c495030116ce60587fc8b57063c4ea45a1833a335222bc45710ed149e2448bde8a2f23240bc8c708993124428685a08007000c1a984c889b32d4c4b844c980062102237c63f12ed118e033806b19b61244711445991ee0342100c2010861067e18f819f04c60a6a229c7971652) (ReplayFast.packedGroup 6 0x34549882e85ff05dc21f803b036a21ac69e81010e021a3c2f98885112a02a443c884d07ae2ffc1e68bd305fd0f361e6860916d22c1c21e898100c122566418b96910b1a3c2f98017101205dc01d8701103a2d1c44a88df105e21fe04e8dd28d1f005c4048701103a1a3c5a38895105e374c3dac09d19062132347c1770fe6005c4048701103a1eec3c1874910f21a3c2198c53105e1a9616085fa8d1f005c4048701103a1eec3c1874907ea02742fd800d058220ba21fc01710121c0440e81b510d61fcc0c58d3d10c63234417868f087e2f8c44a8c7482ef05dc1f683f1013a10cc00b88090e022074646825f9ba620ba0bbc2c30e02207400b8809036a21ac3dd87830e920f3c53b886308ee05dc6468895105e347443c4177802e202443181b510d611dc3808c331255005e38080ab023e097c0bb83f10bde0f6c0b7801682ef1c0408f825f057a06d4435835902ee17bc2f4825d1826018453188711a2629dc431417781561ed40b7817700c20d245e28c7084bf0044009825f07ba1a940bd887e823f02ac15e803b0eba27345e1811f144a033412f892f04f51c0638087ad056a06d442683d7017e223c442874b07760dd448c871511322dac01d89be92331eb431e891910991c060da884d08b702fc47543ab8c1222021d4c3d7191a20bc0da83a919b22ffc1f88809086602746e9881d056a1eb444788850bf618f4313845b0a3233041ba43a9836a218c47580bf017a20741d4860903790ea62b683a90b46169438043a9905e06d443588790c7a0eac5c287f2847f10d45c341bd8e7e0d92007c24f08ee0a84279800e831313cc0c586850d461b6438c81bd023606241d4823e93af062c15084f3165924661608bb6920b1a541084895800610d442c443f854610fa38bc71717c516b6151824f19150cfe207840d01f60cfc44a445f817e0ad4130803b08bd06d60da884c88bf0a5406b80d50b9202a409e443f849e275a0dac065103a16b421f800310b2117c282850d18b6218c3f989050c6a20bc15184350c0a06d44c4824d13ae2022482c43f0c0a246222fc5f5036e319c4048065103a093c2d6843f0006216431a882f053e10d44da815d1ba6027422f87f3007605944318949097223145df8a2d145204346e580d1127a16743aa8ac688bf019440e8c671012093c21f800310b2122459d85fb10c61fcc14e8165086a26d221fc43f180600ec512883e887f202453d8b3b0fe60b0447c8951007616b441f835710b210d422f4357858217ec62d88f903b224143058e1d1a8232e421f83ff1a860d5c6da818315be159222fc5ad0bf6316c47c886302ca019440e82a1049e117c139809d145a0364086843c88bf1a7434d86d50e1a33bc30688710a821824392836f08bd29ee032881d1012093c43c85ad0f761e0c3a4882f18ea0a7c47988ff14f620fa62dcc5b09ae37c2645c165190329ac07e406d80da182c5df8d4106de2b1253dc611001a10cc5764949802a0dbc53d489782ba26d22d6c3d7107d019615a80bf00ca17bc4a48bdc80cb0ad4447888506e216b409780650bda37622d6c5ad190101964428371111e04bc6ec889704c609940324c8199720fe45214c6d825e388a4f5c60113d530ce2df881c97a717ec00185f90a1e18f40d883d9071a0fb46a281b0974f0aec28c4b4181562de23b8c00301e22bd42a3857f057614541a983d9000e21244c285fb17b20a74159860f103235fc47f8d768d8731244c2855285d7295417587c48577000c078856506a60aec3ce85970306154c5ff8b85009e0b8c31e45978bea17ec1b6c2bf0c790aee00180f10aca0d4c15d879c85d711041b589ee85770aec00188ed1266060c1758ba686831f0427442d986821f2a0cdc7fb05ee2032078c50d0006248c2fa82bf03360b6431e85970b2a03c216cc19b0ada0d4c28685f512460afc6018b3b07b2000c31e85950f821dc416c84e706da2a8216cc00307b21b0c22081291682184421982d896831c1c474861b0fbd1b0e0cb80f30c1602be1ec80af0862346c66143318c161b0a16cc3ed0c163382078c0f10015066e28683530ee20b64035819b066230ca3b8c9230566300c59d850d0006022a16cc3530a1a248c15982bf18062cec1ec800305b217942f6849301e20c8c1b283f10d3f2c0c4be40f198b612542f685e501e202bc0978ccc85b30f6427284e3032e0b64034837306db345458e42d98006002c672842706da34fc03041d987be02f45e940238ee20b6401c8b4103b2080c01143e789ca072c2ec40af87ce004c03480ae8737183c1cd869e98d30acc49149b980d626e2631c83312f21fda62dc493092a01820b7c2bb02dd1d861b78760922f0b0c3dc45a98c5a245c2d4831d0015136628082390a8613644f64c5997621fc2571c50f14390f8e5468bdd0bde0ad41f1894d00751b6e26087fb0fc2203457182f70db5235e127827d15120bdc1e0896287c70f5c1f182b511ad314e127873b854a1cea620c2a5112222c43864c3d857e248a3d8c5ef0bd61ec261dcdf90fbd06663e681990f912e6e22d8b9a9873151450a4af98b4616940054a8d87ae1f3a4c9ccfd06e225fa46ec63511b90bfe42c844505fd117e1fd83ff025a117c23283b70a691c9e28981b700720872392c6091a8102ee00580bb061a2a3235ec445106d1a9e1ff8725025a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1dac3b510bd1b3637086cd0586237a370c2b511bd1b36613885f14fe062c019885f0f5e1cf43bb8861124a1a6448c829d05820b0c15a872f057a20a461386e1118a385403b827113462c940af809d0f120f3c00189b110722b0436683ef01f210f2492c03312321b64351885f144e1d6416082c3056a1cbc15e88290dc232c4462856d15ea2f8c3198a46923300cc46fcde90eb22c842fc85fb0c6618e427685150f12268c22f884680630dbc1b8803091af15342a38dde861b212c2a3884686170c2c186800a8ebb02ac3ae8b78918b37bc40148c18fb2151c3ea41259182049400848c1812604940094585924a16145d045078a0e022244ac44f13fd15862488560910b140450c47db89ee22842ef89a68eab030c47547498186338a3a3c48d00c11c5e47583f08e070acc499457d813a026a17cc57d05f21872380c12d194d0396072809a8dd715142b88a148d8303dc2f8433f80320cfa058c06501611ae614f8716873709ac1cd400580060012356c61718f50e8623b83a08d1f11dc6d545af800626022d5c015138d049e0948126898b0f843aa44b3974e0222131c263129903be077895684bb0f94692417787b205da0b7c25d02dd100627785aa87d3270c0eb43dd84c22e8a1a4c2590d5909962ce899882b70f6c57440f787b6056a053c26301ed0186053806081d703ac03040e581ca0182077c0ef00c1030e06180608147028c03040a18142018207ac0f500c1023e0478060813302640304091812201820adc3dd00c10236046806081ef09940304097812e018203fc07f00c1004e00980f68023004407b40c78022031a064c0110191033600880cc808f039c02385131bcd039e0738b690e96050e1b083a881cf011c6058b690a82122c1eb83dd07b624e4030817114da29dc15f81430ffe17bc07381ef0b46292c0ad82f1030a2094307870d134a2f8c3e54143808e144c53b82bf14da0f5c605855d0a8212740a18ab71019050e3ff8813109a209417b83e8808f32342ae8b69008e050c2008349079a1504245863d0e022a2c304826111021da41ee806108e3295c6cf4401869215742a089d3107e20ec3f38575177a34ea1a4c143008e302c4218b69069212cc3a583e310a10d2637585fa828732340238c0b0aba15044e98349080236040a1860f0e1e27cc6314143808e15042ae8c0b13a60d242008d811afe050c5d588248803381c2008adb10561fec3f2880f049e0a8451544019c0e10043a487830f7621ac00b88090fe620740cc818b0e2d100670384010fc62e0c40c44019bca0fa436d880487d3183c35c87070166341447484410c3a232c347434993a602544218811069215d441d43499046379441d88d70db50b5e0cd87f8828715d417b86c10fc5025600b87da808f0b5c1e68095181615742a08047028614ec27686f30f9e005c3f388230c2a1c3c38989f30caa0d8c6f2823908e22862133c82b1556185452685ae8287025441a40e78022005457b800b1a02039a023c48b0c02099c2f883cf0aba302c16b85fb0bea18d41628017053a0f3404a86f30a82274c1a48011002a0fa44628af702ba011c0a18a830e062302023c801102a209c02386148287050c41587fb0fca203c58c8a59049e28542008707153a13140598b7c82872964386870f0d3627cc1b1807702850d8e4bc87e286930d8c1a48ab884cf302c04a848b0bde099c0eb8ab9068a1d1c41a8755950a0fea3a3c601079a122c03585a50eaa0d8c55c8347173d1a8658c85fd968a002a29dc6010c6a276c18989e317490c4e300863513b618a431685a306250b5e04a82d7106914ae11c8529949a25c216bcb6903a62f7418c8bf8812b02543008b6909160b5c2f88b090e9609945f442d7812a2da424585ef07ba0f6c03082d706322a021bcc70d0d0e263216bc5a50b4633f400580e781ce35ea04ac601079a2da424582d718d60f5c3a588eb06c202542fe800502ae2a0c381853e85af2da460582d70fa202a401d8379061203642f9853b17de0f741ed8061019a04ac6bd437982162da20a1c1430fc10b5e3008b690e020b5c316862b0b4614ac2948aa706f204a43ca81d705bd0c2605480d085af0c243008c0b0aba122c35085a30c520edc1dd88c10a7e1e5403082d70e8d1ed627b8a188e030f5c2fa84b30e951a3e2ba88488ac3181c5868b0900c10fd6491836d11b50f361fa83cd06a50fd642083cd96d203b4303856107b2013c2178393075327e40ebc26703ad0bfe2f6829702aa303200bc017107d02c605f82b5007633cc54780b08203096c4fb4017836a21ac3dd87830e921c0440e801710120404646882f053e0ea442c800310f2360417f84ab10c611dc4d4889d01f90ea61d482ff802e2024380881d191a20bc14f8101036a21ac42688eb0bf606dc06787f3145a062c21982fe875304041ac81b509da0f34289886312ea21c41d4884c879b3234080801710121c040da87f3105e2074435818b053e10d417fc611109a1c3447589a504bf02cc4b24177815210ec1f741018f6a05dc00b88090e02207401d810105fe0fd444a84330582097a17fc2ff002e2024380881d02ee1fcc15081b510d6062c69e824f079a2d1c2fc882f019e09c434e86970dba224c5f1860505e218ac2b684d106d623d442643cd85fe1e0c380881d002e20243a487bb10f2) (q (ReplayFast.packedGroup 6 0x184438789f302e90c6e3c684350ade2152133c61114ce1e32010c56d114a085c3b08565004213a4271815504ce2c6456789ef0f9d099e0eb86050636088c16f809307fd00862b68217114a15943b084350c221c3c4f98605000602541b8800b14b632dc1fc85df08ea122424a84df0bf61d640108b3b007625441338363107900863ea8039058a22bc27d897102ba00822efc2170ada15c63b08d408acb17ac5ee84e309ca0dc46c5401d84b60072295c52b0129155e67787f28a57185c10b8b650bf617d4160863c861f124c24a8060846b140411a855712e109ce417882d0ade20aa133c8f70146034210bc52b0006085c2b8852b0006099c28286fd0a1a15940c1875904e610cc41e8bff109509ce438800316e621c441e83d90c1a1c3434d87f1061e201c1f88165013a22bc23a85df0c1622043bc82728a57099c28287590a1a14ac3b287d9168e0b0443088570fe200ec43a878d15621834222870d0e0e1c4434d88e90d9611cc41e884b0266019451280d91036201c04e82a112891d962b6852b03be085c2b8c571012914ae13385050eb21434276876510e221843f88857105a14ac4c3476584ce14143ac850d09da02543b2836393b61fac3f687e50fc210d452c8479185a1c3c3f3835913e61f1c3f48065190621fc1b149db89aa226426cc43510a613644004899886a209a26ac899105213543fd4899847214a629489e08ecb099c282850d09da00ec44c87e70eca1f1a44cc759113126b63b287d2913300ec44c88230eca1f3244cc8990faa1f4c4c383c9149a221244cc23900761d9429489ac8ecb0af43ae42679aa2025444c851313ee000c4ed876510d221542a2843504cd1d9601d856f105a1e343ec8957100e1d9441e49578fe208e430882a50e1e1c4c4f98655066604e409b89568ecb0af43b28b4093ef2d2c43749db812a35442b689db03be21ba4edc56d03be2d2a44cc0951aa213b428c84b311320afc4ed87151695276e38a886e9133289c4ed856f1696218441687d905861e346168abd06b217e44258c8319b202745378dd31132206a4edcd510eb2289c437885f10aa20ac3eb82c31076296421a85f90e1e30b44f983591092320c66c809d14de374c673889984c602fc55d889901450bb63028988842f21d443c8b4b10de141437e84790a1a1fdc2a284ed042e29f4176421793b615940c1821706a5276e00186fd0eb20aec219800310f221d423c87f709da0bb650d88af0e1e05944f98ae105da318a299c60704c230fc29947b390561dec3d98741103235fc2d6453387b2181c1d58b0916ea03d41ee842f16da002c6938532929314144a449cd8a0a2a6a0f2c50d07be1244264858b12961b840f2800a938f15c447049c387ae1d3a4dec4f513c227744de4981891e12342f583f101461f32468c64702fa2342323c98104f516f62de85c703ee084c32349a78c160d4c1ec85f093332ae425d84b70296172c4fa401d803a14141eb8bf4930317b45298c088e8f123c3a3497f86c212f24bcc7e31762203a311c60505bd117630582de88b318146a041a191b623e424483fd08ba2c64312862313ea26444fd81a1011e1162461c8c3014525d6314862b06362c6236dc8050fc2185c40484f70db525be5c78a6692af1fc427b823918b225c42bb85790aaa155c33249039066219c4818878928b0594139824f0c3620742b8881a925f251425087188fb71f6c40787e31032206c69a8c2112dd1f6e3ed8d7f05ee366468c8dac8fb735446fb89410e3615144d289a1105a21a43f882a30fb5240e62087f68dc7093c17b8b150c1d1b6e3fd88050ff2379436d44098dc6102431748d58a8a3742462c5791ac11ade04c86b6918320945de87e88c27101c30947c5892209841d58609171603dc3d081ef1c52108c0058b6f14851e261818cb28bfb16642fe44a18da223fc250860d06b2240a39bc7cb0d870ddc40b80d70d860b0416182bd101e1f8c39b86cd89fe3042361c377102e035c590881909e204d44078c49023e1f8c60887f886ef0ad43d68d17164217ec319851500761d74361837708be2092361c45f0ffd0dde15a85fb09da035c307870d13421b0c430885f10ce211c3e283e306ed1b0e15a85fb09da304422f87e881ab0ccc11885d68123025c04880d481af00cc06b88c08d3b3094308449f8c66305c302810997361a8206bc0d70eb204244628985023e37a2084c3b50f121b34278830d01ae29fc6468d79144e1d640848359093e37a403b83d70d860fc434e8c27013a194c46a837f13ad04266468d79076a1e2436684f101ae29fc5138759094a05946248c2681af0c346468759125e0f8c4608c49111e0ad405f803b01ae03540918109027924be1868c8d0eb2261401d8a8f118124ae15a82a90aa5237e2fd8929056a154a045c515130a312404543b5876a1e2649788df14fe1d6449585930f1215b401982f70c3a302c4628b99184e2cec460492b925623024a6c0f5013524ae0198de90eb22534495878911be18e46748d7914fe142459d85fb184e0af44628b9918aa187c18689b108822c5c3b089ef0c16387407a8200929b1d644898032925f32346bc492b8eb200cc28485410c661744492c6330c0a16a41d88bc6852325fc0618291092613aa48cc50b033a13a246fc033061a0194460472f8bd22f42370c45508a2) (ReplayFast.packedGroup 6 0x1224039806f037606144fa856d141a1e7c67d86b10d5e23fc47484690c21104634288ff134e239c3d5438b8a0a28721a6c6f716550c2e18587be865301540298051008200f401f8ddf1652246c4f6430b81a2302c3cb803f00aa0104029803d00a219940df82170f3e0c2c28486390bfe1e3a185c0d1007e01540208053007a0144332807300ea1eec0ba85c30de21bbc44e88ff13da0d8c3d787ab0912269a172c2a10f361e3c03287a6842f0a945dd8cfa837f01540298051008200f42a088d70912141425c40d1981601cc02a805300a2010401e8075007e03443dd82e51bbe153c27e85c70f2e03443dd803f008201440298055007a0b946ef816509fa153c10b849100e601bc378868716ae2ca40df879f053a0a840c2879b1b7e0c2c65942e587161e5c10b849100e601c425c854116d20b943cf860f054a2ee2068c0d107161e5c02a805300a2010401e803f15a2377c10b8491035e2cf437a8153034e085c59e818508221a1447f860f0a821f143d140d18b161e5c10b849100aa014c0288041007a00fc0688ddf069a0ca4208818516790ca603980710ca61ad43048a4b11360bc4172879f054a0ca21a6c2170bd22b2445e834d03ad10460b2807300de13fc0df438b835e1c8c0ae8797042e1244039806f00e232343cf82a506661acc343869b037601dc13781850f36093430484e509ce28f45b040d18aba1244068436d98161e5a10bc03f008201440298055007a085c6ef84ed00e601d43df85090f76153c52785c6848312441b784eb07f61c041ff42178a0a1efa0bcc87d0135003e007869302f21434491836d0be905e6428886f10861a4c10b8879001e165c1eb84ed0a26219c2a78477071605e430383ed037a26a42b6824087171a4c43c800f1086165c1e4851310ce11dc2a784ed042e147c0d787510f161f0c42e8a7d130e037450a8c2d09421c1c2bc857706be0d6c377865f12e2037c19284ba81bf07dc2de823b0d221aec331838b01be111c2084693801e001c25dcadd0fbd0e6e244807d139a12ec2a0815d07350fd6300848b0b1a14da136c42718d905e60bc8003001e0fd415d83530d260f6443c8867167621bc2a78765113a285c1ac89a109de11dc027860704da2c1c2524765800605e443383f510f2153c219893a8e87105c252469380061f7a1fac3f506a5158e305804f08362d7439088ca87eb000c1fa800f02f2022c42843f58006003c1598c8d126505e63b28178835b1224440417987ea05e400180890eea003a0bcc3f500061a4c247848b0f1a003c0d88217009e24e40bc8247007207540d6806b04560f2c2b146938ef2000c1fa87430f1a06c410b8693009d1e36001887a8e87000c3a1477980060fd443d8003001e1b5c0d843f5800621ec001800f0912144c1fa83530daf013c21d86d687eb000c1fa800e8d2705e434947758a2602223b2c0030e8629b443d4743801e21ea392c3e50c160974566842e8d270f345f540e987ca044c08780e90726026a252c0a307e110fe00a849909a90dfe1048b0084f3029c2f840e58182039206ec0dd130d068630481d70be104d613c8a2c81bb1a4c38640d18b162924564400f801e2142067c0ab11a1003e01d87df10860f5c007806508b60ad44df80bf111e1d2c4838b6a801f1f7c42183d7001e033c41982c10d4a04d447c84ed18b621e410b88670a9e0d5c304872510ba0dbc50a89ef11ea15b4096873f13a1033e192800f104200ec3ef8843144a20341eb80cf0a0a236c24489490c7a2efc0368d41158a29f405c80311ba6119404e812301a1033e192882110ce240c06e85090e1a1c14327887509221c92007c03b0fbe210c512880d0fee20841eb886f09f2033c43389c1087e059423b800f026a1a1436c883313ae1dd41bf84a4819f00ec3ef8843144a1fdc437818b101a0a846468833034210cc3a18bff145a033c47541a1849e374c308809d0e1a320c4d281a08dfb12441d546a791f2302c50682c48bbf283450485528acb0f5c35389ee8a53028c1f744df8c120eac130876901ee07bc26a44d983de226a26ac537155e14f2212c2f712cd085e43a88790a8a085c38789f302ea135451c84250a0221bc1fa87f689ab25cc43c42179b0621d20d0ca6111d505d60d0809502ea008410b80031096275441283c90a8a278438789f3110a1fa422ccb3b0fa10fe62a2852886c7151452c431b856a17ea10bc52b004221420d0c2170341077e25d814b157106062f68495092601840c041a186c60ce42fa40218042085c3528217004214ac2fa86350fbd008610b85fb034200843e741a1834205d410b856d0ec217d40ef85e50bda122424a8273011a358c03088cb0c4e25f2139c3d718360fc20efc1a107ae05d410b856d0ec211620d0c0210a561f7a010c2bd058605d42958021101a240c31e88da804315b40ba82c300760af40ef82170ec2025400180210fca151428089db09122a7c272837113f60f5c0d080bd1b162b1a010c1df012a151400182bd058615b40ba82170ec2181445281d7004215943f589910a02136426a41df82ea14ac43a800310ae1f6415e802082eb025429589f70ada09cc0ef817484e702542b7852b13ee000c18d82170ada077c1398c0b14de1f642fd82c312ad05d63eb817505860d8e10b85fa82eb0254434854504e614ac4fb80030636))) (q (q (ReplayFast.packedGroup 6 0x200c40b8e150e7a20a439d87ec81a320143d987ee81431fd4432886d1a1a21ca039c53f076e1d4a032c0651b6a1942032c53f076e11943a98067002a069a016cc23020100a631b8b9b005100ae0508ac701a500a64a7800a804f1e1c3b78757005a1dec06880730eee00ac013802900ca24d43b1875f049e245c3ad82a109fe059448640d180e600b43bd802901a21e0c319863918161e2c3b3875f03821dcc131875b18d203c43b181e50866283a131c0730eee13fc319878b0c721d9c0398777005a1dec605875f03821dcc1ef850918220ed42c584910c0e15c20e0c0730eee00b43bd802b004e00a421a84450c2225b438687630d0e31a43ad84ff03810346016877b0b6a03443ad82630ee600b43bd850d00e61ddc2a785b509f6285401080410b2d098e0018c3d0c7903460d780d10ece00ec3ab82e504c61dca172c02d0ef601943b180730eee13f42a78a590e1a1dac3438a250ebe0a845974263805a1dec2da83df06ae1daa0ddc1bd17fd0346039877709fa153c2da8325047218f400181bb0ee501ce039802d0ef601943ab40738ec601cc14e8c0b0ebe2bfc35188ff0d3218444dd843315da1daa039c02d11f21dea016c78701a200b427685f4805b1dbc3c380d1098200ac016807308ea11fc23b877f0eee011c13184d10ada09ec3c585750f06143c2fa427b8c0218ac3148cff163101ce3c380d10056009c26786d90dbe1b4434582630eee09ec172875b00e607043b385ff0ead0b9613d84cf0dbe1aa43c380d10bf20a741598afe84c7098c13dc75f01a21e1c49a875684c71b7c354868b0f0e034401580270bea17e42878513053a1e0c3ad8aff131a0abc3b34259856207161308ab4837f0ac413140d18f0e06fc3bb81c50f1603441be878281a303440e281bf0eee18e43b3878b0056009c01684f1123e1b7c34586a90382195c3ad87030ec507160df8777005600b400186330ee61e0c27789870e1a268448f41c38bd613645ee41bf8056009c0df875b03861d7c0e2878b000618cc31a87730f061d9c21a84f7054a0de430841c5838606fc3ad876f098200ac01681c50c721e0c2ba84f709a21b7438e861b088211143b981b10c1627bc3c08791086610ec02789bd1bf61dfa0e2c75f0eb61dbc260802b005a1d9c15281c50f06143c12c890b0efe011c58882690c121c8c24585370a7a163c1a38d8907be0ea212cc76f0a1e1d6c3af8767054a130436c86df11fe1aa43088aff086610d43b9876b07c6237c305815b042f053c3aa41c58056009c016857509ee1344456898c83871d5c0df876f007628943b541bf8a2606dc3ab40d198161d7a039c0730f061ddc614875a80e71ddc276802b004e14543ad81c10ece18e4575405d84aa373202acda9075e1762020cb3b0081014e49283e680a3302c40040418a1a167424884e50992065c3e884910b3a334201fcb1919b900f602e87930f7e00f4161878e807b03443df805d0f2601cc02a805300a2010401e803f0bf613b428985151266377c3dd86170a9e28c40ddc971149a2962068c7bf00ba1e4c15f80d10e2a1f0a068c05d0f261efc15f80d1000e1eea068c7bf00a2014c01f8055007a0104068891500ba1e4c1be8a770f5d03463df805d0f262cec3c740bb8bd62f740a584b880eb17ac1a740719552187202ec05d0f7d01be1eb8abb137e048c47b405d86da03443dd805100a600fc02a803d0082017448a84f700e601d403786f10e1a17142ba88e7146101be3d187a700a2014c01f8055007a010402e891501a21eec27b868700de1e6c3c782b5035e00ec135807300e201d41f189b308b6223c4df80bf0f220fb43a584410776048c17f8433027a1b246ec80bb07f215042f48cab0f6d0346068879f037606fa037c05100a600fc02a803d0082017448a807300de0a8430141bf80a2014c01f8055007a010402e89151a2e1e6c0c58797049e0a8431c807300de13e40e1868311a6224c14280b30f4e2a4c54683ff0bea0dac287891f1bbd06ee0688a090f3d03460d7832501a21e5c0dd829d0f1e00ec3ae87a2837733ec068805100a600fc02a803d0082017448a86b309f21a1c3cb805100a600fc02a803d0082017448a807300de07140e1815d03161e6c12c82a904f61e3c05587a281a30144029803f00aa00f4020805d122a06bc13582a519f61acc34380d11bbe13cc22940d181a21edc1528cfb0d661a1c0288053007e015401e804100ba2454134815d09f20712068c2a519f61acc343805100a600fc02a803d0082017448a807300de085c2a088d70a1e13e40e281c302ba062c25c879b091a123c3a487a680bb01540298051008200f401f80d10cca017412681bb05ca1e5c194879f0f7e085c67d81bf0d66057453543298f7e1e3c160830b0f7614041728797037600fc02a804100a600f402880d10cca23e4194430b8c722a5a172c25b00b906ee1b682e50f7d01763df80d1007e0104028805300aa00f40dd8ddf0616057402e84ff007e01540208053007a014433281c5069a1a1202ec03f00aa0104029803d00a2034433281bb1bbe0c2c0ae807300ea017427685090f7605d42a185c119ea1bc21a6c6d1186906ee185815d01a21efc28281bb0f7605d4280834d00ba07120ddc7bf07160c2c0ae8489082206ea1c5cc0b0f2e0a741528c430c721e7a0ddc38b0f86) (ReplayFast.packedGroup 6 0x6dc28a81d304da10cc2b681750c0206ec42243b997fe13f451640238a1a0acc3d8802284db0ee428a826c87730ee442a8b3b0fa50ee642c81d310a6153c41b86150e1a227450b835913862112136c1b70fa5074e41b808f908a023c088c3d70752056c1b0843d0222320a047c1d3011e209c31c863504da141442288550a261fac276800f10ae13dc2cf426d83a6023c6f98826811f023c02841578916144c02080e7097212dc0b8836103ae1b02099c48b17de03dc1ed83b903de039c21683550b3a1d4a047c26d001e074c31987d3108a108c40a8859053e24e43f58239011e374c04e8a370c221c4c32a8333026620dc49c83d7190628a40a7803b06c22b1c184408f8de611b45dc861104ce183c219860109161504516815b18d613540ab808e88470c9442287d306f729b401d806f016109e624580e709bd09b6192873904da1fac3e9827910b2143c211837b18162004293831b1029149e5cc84ad0c3a06142b6852686f709e442c850f0fa609b43f5885518ce0c6c1bd880088470c6c4d542798c2e0c940e985b50c7904ae244850f00ea09e42d4852f03462efc09584230e5d16a66058acb15a50dee1928739102a26ac0c584ac84db24e43e941d38fa6074c46d885483a7365c3f5858f104e09b400781d305ee1ce40c584ad126a20020e9c8150c421fac2c7882706f6216442287ad11b6215454688d503a6215a1bdc50f15221f4a136c37b04da185c51b8c170bfa18a2136c41d0b521f4c136885710aa11fc2c788271b2e1fac4e983cb0f5a20522d4c5a906f7236c1bd441d8c2e28da1bdc617146e10745718855102a09b40ba885910ae11fc2c7882709ea0dec3f585130be9107642a826d10ae163c41386210fd609ec46a885884f70c644bb83bf1b4a1074096812913e109b6136804709161804422827b13c61694350426d89161804282826d1405167e42b885902ea14042a2897284db09b45ed453b8a7621122c7ca930fa5150e280854314e115c6035806708c106461bc8681032114be24488b70971141e54c820689fb249c47544f78de21bb44d088e905d513ae05380c31819139e46c88ea89cb2ccc2b2441b831622845c482f11b26003a1f5c8cd07dd0f2e00b817506f5033e15e80ce872f0e5c1b0892a872f0f5c10b892a871b25e440e424b80d6166412540cf8156033c64a80f6830306044c443558b3e14fa198c06b00ce1bfa105c4610416002a190c32109fa1cca190c7f309e621aa03ac0f707ae068c03a42b986de1e520bdc0ab057205ec323431f8bb60ecc4cf83ca860f1404426428f814e0a3c04d42c789122662153c3d701560a9c46841fd863e0c82095c94b0f822b94005406382ea018a044c7510e8215fc3a2405d859e0a52024c60b00ce03cc04480150256012412d8ccd025e0b9c5194049825632340448015009203cc03383d90c1607f402e8441025e31cc66685ed058e1c6447f82db0e4a0fb216dc43301d10b1e001800f1792375c4c1861b0ee2069c28488f080bb182c03380f3025607f41008c8d011201a41ec843114460d544408003001e0f6402e83f084030f64370820113dd07f6095884f01e60f6430580670dc2080403386e113dd04ae04483d90c160e4c24b8b05009e08346a540e981ae1832044c0f301d2258430581d714662d741838003058e18ec0fe8205005e04ac1ec8431009217c4248852f0112174c1fe879c858f03cc074860b1466000c0eb8b5d060e07f4173831702560f640078a41160e026c02ec09d1026017441240e983fa075c097812d01d107f61ec860b03ae01a4198812f08360e5c582406380c621ca057c64f10c90126079806907b2182c02480af03fa075c5ae804f14662c14096839701d3182c0798b5d1af603a463841fd8c1607f41e683691b6222aa0fec361091a005402480af01e6019c3058ccd04b60b1c6fa850703f90b1e1ec804f07e6043c64682ee809303cc1ec8049009e0b1c58083f2858f0f64305836107523382024c0f307b2182c024836103ae0ea46958b5c80930f64305814f01e601245ae85ed04b637d428981fd95963012024c003001e03cc1ec82f1025e29044b08049086614142878c4503fa0e744c740af87b202bc1f8860b01e604bc519812b07b20e346958361079a075c16d809a815f03cc18b8307025e25843058a3318160f641f58049015e141c01d82c70b9102be1ec860b01e6258421d8c4d18c20ea4057404980d237d4024848d06610a2e05f828b18f113462bc823287cb182c1f280f5085d03962f485e701c90306060809a899f23f438c4119853e03f44d2811881bf0db419440d181a2217a02ec735001a1ffa013c02700b900f6013803d01bd1326013803d118906260138188867f009c01e833e897700f401385ac895b009c01e86b888d300f40138c8088b7009c01e8c5280b3009c01e805886bb00f4013835c830f00f40138186801b009c01e800c88a7009c3254119804e00f408c40fd807a009c07e4411804e2b021fcc03d004e2d0a1e3c027078d0866013803d04310f9e013864487c7009c32443b5804e19021c5c027007a22321bcc027007a199a1b6c03d004e198a1a7c03d0c99011601e8044869b00f432d4329807a1962172c03d114d098e63e84f510d1079628788c70959070601e80270e6a1ffc3f4882518a6204a069c03d004e)) (q (ReplayFast.packedGroup 6 0x62c4b182f10322211c0a781b10d82075c1b081bb05822c720ddc003001e11040c0884b07b21fa430588490afe0634409818b03222f4c42341b18c1617b4186419188fe22ec2798b5e831b182c001800f07b2017422082af06062204130878902aa06340d4822305be03d4171804f180d06360c0805d0616122407888468303017422083131516003c0c083cd03810606423861715160174220835309020f640f3818110920df4426863908390606303849103420e4c1aa836703d503c6426837d1092153c30b8a8b00ba110442580f10fd2182c1a983d903021ffc4f686cf0daa22d438789c7179618320c0c2b70301050624586010a0a167423189f5144207e40d3405d836201745458633109a05040c6856d13aa20943f48bb1149a18420c6c1b100ba2a2c319884d104a05043f489d5031a1804220863105e208e447d832b054607e4409418d836201745458633109a01740288435109620940a087e9047206c402e8a8b0c6605d44f0870f13e60c1c696416d8a8a1b9438686130c5d05a608281248283050402e8169108e144c41289d502da0634245804716b21ffc308870d0d3601dc5368812831b017402881b1151618cc4268141109230ac425416d836201745458633109a05a44238513028205740b6884b0a8a0174545814102d2211c289815d02da212c0d8863313aa21344248b8f0c1905b62458047097105a60a08849035e017402881b1151618cc412847702d221343ff854f09de2244386870f0e0e25ec44e89a113e6285c00488e5074605842238379071610440b685bf109211044098191089613320b6c33d07ce094c32e416984d60504424805d00a206c45458633088221342a784ef02d2204c0fc856d142905a602e80510886111c0d88a8b0c6621342a7814110922094277849d03761c3c4f984d106f219f433a87130caa1c344d089a5113a037423b81af088205b4425860103b615b431882f102d207dc2e3846b065d05a60b484a9031a000405a828883b7132c623818c82db228c241816c8283302c0a0416d82d205b40fa8c88828306c402e8a8b18d2204c020884b0c6605d428684c1035e209442687ff0a8a099c386870f0d362694373829f00ee26ec1278aad03b6238429085250282121424381f5050a05ac04083b50cf5076e0ae884b03620174545863302ea01444128385080e0e1c205847508f2121c42384b91b9631c40f9816b0cf60ed404083f880bb06c4001863d00ba0e6c2e681da80bb0d4c1ec860b0736220441281b1000618f4187804900ba0fa42f985cf0306142428783f105fe0ddc5b343e98736076e18d87d080bb0d4c30582610092110428a82b3036e238c01c81db00f601720edc3d9086228cc1d681da873720940d880030c7a0d4c18783d90c16204c1f488490a12302c3ff824f08be06dc1cd80f088bf1ffc0d8863d0a12003c41287e908be01f4163445f853e093c17b884701ae12ec00c8b8087d3000c007882510260bdc0d8863d06a60c3c42583d90092182c220857f179e1c6445d88470a1e053c1f480cf04b62624065848d0e8e25321f4c813104a1ffc3e88b990bf60b0c3f4430f87b20124305844109021644583855f03ce35f45ba83e90a72302c07a843307221ffc5ae861100160bc438683dd134a204c4af8dd3016615f2186c48d01ea35d2105c60513cd06c60d885f483830c3c1a941b18882082c545830d109a07042a085450a9e212c423850503620c3e1ec83e913f10706426800f15161104305835307b211b45838b7508660704424879d0aea117a0e0c35307b2182c2868491061e22040e0446d95162134007852b08be1e7415d830f19ed117e42684ed0a262302186c20b001e2a2c27688250882142428a850f109206c43f48847083a212c1868ad7182225543ff420b8006014422086050c5a18a418e856d041616642d1884d10961514211c4ed1429107602484810b22157c0f3853916f6233a187c25b06a6269c1ec8221061e0fc202ac2490a160154271441b95060dd41de85348377211c426879d130e2d4a028c05104da14ec0dd883683a7126426c41bb83761fac0e98853104e106c21188588837117c0dd87eb03a6214c605880108da209c20d89b11821106e0dd87eb181620042368827054a10740e9885302ca09b4319858d125a18ac3d28bc706320ec440a8207049e01dc284869710aa224c20d441d883a09b226ac10507b906260b2824f054209bc38586990ab60622028c05103a626c442b81bb0fd6214c22f8af319dd117e0dd87eb03a613fc429426d88be09b442c846d8c72163a22fc00f03a6214c0dd87eb104e302c400846d08be26c4366446d904e074c42981bb0fd61ce440a89ab0975117e60588370c1209843b481bb0fd6209c40081d310a613fc60885410f8a137c24c884508be1d542a9426d906e06ec3f581d310a609b441384239882200401d89ac84db06ec3f581d310a60b844008165001e0df442a854f166e20dc13686090922108c07b8881102a0a84508406589b60192211c83704da182458383d7108909b60e988530a9e06ec59b85b50fd6215c2cf84790dde128442241bb83761bcc13641bb8fa606dc28a8859167621540e9885303760df400741bb8fa606dc28a885903a6214c59d885508ee13b413684330a9e06ec4b988450de21b4c5ff41bb8fa6) (ReplayFast.packedGroup 6 0x22440885f5170a1464361816d10421804084881282db205c40885f509da24d43fc8a93101e2e143f18c110a82022428c86c30267206440983d70c122c1c0998051030607d41b484a4826713b421a8186811324d43fc8b850fc62a4c40785f50a1206d42828c41102d012e16085f50096000c31e8089086604cc0ec881682670b0415e86110e0e23a447f800310420f6416187e30c1605b40c8881b1032375c27c81db0049012e16187e3057a1fe4160880f009620746208817102a17d431e84350c221c3c4f9881d12f205d43008132811317d4160800307b205dc1f7863d0112056c461408981121b0a03cc6111242085a025cc490fc6205439480790bf62874407829d057a20843fc895b086a184438687070d3623a432f82170096059440b404b82be0574407872904d2206c6eb8489119203e461785810095085e4da82770bc20944207840d185e03ec1d3804a83b317ec15e87f9143a208414e8c490fc6059427f8a110ab615640ec881512b610d430889b50e1a1c1c2f0825104a61a6c5a7865f067e09da0ecc8110bf60a7415e87f918921f8c27f81651422150424e873707b2181c40981d9160e16440fa83690e8507d61ec81ed03ce1b8426341bd893a20442da854f09f607d46af8003102a28540ba81bd102507d640787cb10222cec08f87e318821fe20f9c7310821063e0c782f30501045e2db84c90656045c19940e78ffa0d2441a408f8b4a2c62044c0490c1602a453482fd0b2231c46be80a28087001400786110e1a1a6c49b826b0042023c0cc80510086187c17881990c12038c1268261071205b43564043801e184438986550e221b2c386889d0c3615b430f82fb04363684598808901ce0db434881e3008603e409c821108e60ccc1e18381046207cc2878ca283e72bd406b8a2702ca129a0f1c2450cda1844386869b00960004128809f04e1039e487858110d1012e30887070cbe187c17d821b048a0de433b8411081e020c02540e38d3e0faa047c26b0332003c00283cf0bce0f6407b8051011e187c30d889505e210d430887070cbe103420783a701b609140f1867705de020c07c804b8096094c071408f87b2133c0284021801e1c0c01085eb0bce17bc3e786c107b22c5c02884cf1b3e375a010c00f000a09ac4998703053a1f3c0478441004a27bc1fe855307720d140598433141e0d944ad85130042165a047c7cf011e1c6c38c869b11fe184421983b907de02744dd8812811f00144ae800e80df11941fe8c6507d50016002806f093e2092037c825011e20ac007803b03ea014444c82170c121f9427c882304d60f5c0738b07101e098403781f2842f11144158c31105907d6047882b001e1f9427c803b000a208c13583d90c16039c4078881031220b441281db00de1b442a98cef0696085c41441db8db21c64175418984c2012430583d9160e1644299876916ee07d402740e79056003c3f280050b6a208c13580e7031205b62878bee81cf1f94415818b0542003c4168cf11566110401286df07fa1aa412f408f800a14540db87cc80430d841ec8515036e00e41dc88eb0c16075c1d486d7009e1c842b184b1048e080411481d4800b20ac396882f011e20cc001805111320014414827b130e11dc2a784ef185a0594387870713e6197c1e48a1512e20d7c1ad8a390af215dc01e4005904a023c419816d00060144417882b104613d4002882d004230e2002c36107ae000c0738601091617c420d800482db076c411408f905e208c30b8ad50c7a20941eb85f50a262a54407824f011e0fb44c084330fb604063048100811f2b54411836109560ea40b6808e8313062441442658c120bb20b6c82d15b620bc415872d04ca05b441242658a8a368455289cb08121c620b6c47f0882113c226816d13de26842f1836b09a60f441e982e4830f09ac30880d30e1a23fc44e826512621f8c0b2818685db07bc21f42e385ee003408c809d079e0fba137c2f70959061e15284770e1a1c1c44e869b134223a423d826f0b0a22540c3428381020a0a0fdc53703f6175a15bc7ff108e1fa4620882484cb093c17b829f11e504763028727008e122c4ec81ef023a14dc11581aa806f00dc6008c6e83870b3429c41098f4a042209ec9f312e502463198900807f296c00580910ad604f460a81c3007d024624882650a6e0e3c0f7809103410a2665b8b1884f720bc41480dd1055099e319860504f6082a04bc2610c3e186c178856d17b2354c2ae8dc7091627e43048537110e02640f6809713e1020e04189e884bb05d44e480e8848b225410d838a83ef13942ef41f594d2079c07a853907ba0e4400541f38aa61da43aa405b825e016a088c083081d04061eb85f103ae0d842828111079a16ba015cbdd0056125c08041eb8632354a0dec60103b606f42738af883b7000c4e141c18c0a053a01ac873006a21da0ddc5710c6106363028067063a3332078c48d07c20bb2012c025132a017422089e4804b0094170805c804b0174220802513ca2a2a012c05d004a0afc0c080070576144c49c8039048a013c1ec84411b350096001800f07b21ffc0c0884b00ba11043f4860b031a38740c8884701e218e454984ff19de1b5438780e90866097401241919c3a12242828be4831b1fa43ff8003031a204c150824f00ba06041ec860b001e212c22088490afe)))) (q (q (ReplayFast.packedGroup 6 0x98430583d90be2039c2448bd281cf006401282610c1602c41ec85f10006003c02480e7092a124c07a810305e20c540058b6d025710cc083cafb01d1040e1308d731999039e032801904c2182c05883d90be2012417f80e705e232cc0aa849b181e0c6c1bb84b281cf0064001802501ae01e6682800e80cb006415985fb0a26145428684b28033098400c8605063201941598d5d1b9e0a5403c80e382d2333203cc0190c0a0c64130806505660a540588dcf01ee1da46b183ea80cb02c403c80f700ca006418c88dd0c0a09844ef81130192266c34481250c46088c0d4889f199901e6032801911ba277c03c80c982260bba03cc019063209844cd80750d11019600c831911ba1814130806500f207ac6bd81ef15f204145b78689012f3774132407981620064302826100ca1da418c88dd01ee1b04021893d13f2054434f8c1c80cb006430283190162098403286c100f2025c061834b17fd025e07b80970462024a04bc6050c462d746668a3b037501e600c86050162098407b831911ba1a2414a82b501c5019600c860502be0c640328079033e27c40828127002101e600c860502be0c6446e80b104c201d4395899b056a1a7c03c8a2d019101e63c2812d03f101d60a981690c45019600c860502be05d446e831901620984521849503463874635872b1336321c4268467056a05b410581dd029a17cc68184b9157e1c3c37387d9117e1f52021c0f70a51006664680188047040c0838a2c803300640078023008618f43d68df88087008c007801900a202c413e80430d861114028800f01ae2f5c38c861b15ea1f640288435001e286c38388e914aa1f5a02ec4f303b5010e058804309be17ac3a780b10c1209843b4802306c9010e01180b10c1209843b4854114d2183c38388e900860d944e14043816218241308769001e01746cf861f0d8203ac178852d05bd008e00c80b104f20064011800f00a211142678da08047014421a89c50a1e24a40078051088a10d4058831b0032010c04b40198162098400c8505091201d42d8802318a2302c0328be10346077c1b0812b118e0294075828f1641019613080b10a0a01d44fc848900ca16c415c8bab0255008e15788f8803301440588019055e1e2418581a301ee1bf40f1800e8033014400780e71816183c383870d0d3604f4284831b004608a402e865f11d2066441287c9086a006403c884702ca1f1a114c0b10a120c6c13083d7045a038c11485e50f82165439784e1158908b628485fb062e0c541468193001508a6284876106ca270c058413d801e0144058813d07ae1bf40f1c435088a097209ecc0b0c7a1eb4011822901ce014442681e302ea04f411641e381620984304889f07ae0ada0edc4a103b5039e05885410f8a035a058c83501621824120826101ce208c15782ad151a0eac44f824681cf0c94073800f016209043f3873106a6014437986bd18161ff415286110e0e23a432f807903c605746c6883f04d220e2073c0b10c12090446e831902be20fc41a81e301ce1f3a0f1c8230fce310441c837b0f9d057e18c81e2816302c40af883483c70244133415f91ba208c41e82410fce0d4c028849f107e05d41b1870f13e62ec2058c241106a057c19280b10f9d057e007883d06a6208c15787890de61af40c28a65107e1db418584ed140220ea070c611054a1c1c61788e90cbe16040f1840f081a01e412280e1070e057c1f34247960e125c27542418566098453682410a2a091c60580b7092616c2123c91104820acc1338932848329b441c883f0a9e24441a982b30de6183438689a1048218f43dc8d58848329b441c831914e620ec23b84ef05660c64539883b0e5606146ae84cb0ada07e458c8834846b04dc17d832c8033006400d8276846700541ed86c104630d2c1f6422d880a2a2c0ba82171b4233dc59d8175042e2a2c6d0802319ed04f609e871c845313b42fb82b312a1085e007887a83eb15cc11941d989323062042c085050506f6246897e836b01ac0f68539131614da014c6050c6e00a458c859b17d900a631b8bf10051064e1b8834080a3014442d418d9af604a40c3c1050021060e094818c82df0ce431f406181460184164416d84c205260b482de826712b41278148822f08b409783bf0015040623e819281572f7420140898e0e23a430f885080cb382c1cc404b8f96022402585f301561fe408b880f168e18e403285131246357a032c06500960404282881701561fe408b880f0fc6022431c881d103605d42a14065811202ac3fc8117101e18e440e804b102204045a3882117fa204c3048b4707ae35041ab836f048201941fd4101902202ac3fc8117101e022431c8b470096357c409813309160402099c089009617cc05587f9022e203c5a386391abe207441084ed10362f4c375826c8157204408f8811019e205c0558089009617cc2768515124605bc40e881901ee11dc60983f108662bf208bc3250096045c2898515102e06f440e41178112012c2f981330a1e23e440c881d07922a243f183250e5218f40018815086a1844387871313e619541c682350f6a2cfc08b855502720d32099c7e3064a012c27680891022205c6088c410a8229fc40e86330a1204cc410404b9022012c2fd408990222e143f18a93101e17d4044881902da143c40e88d51036122c080881282db) (q (ReplayFast.packedGroup 6 0x122437986110e0e23a462a82170b260cec3198052805700640258c0b0ffa13b46468823000220f441f8a670e1a1a6c03b815d09f620e42448618804f16cc0d78c8d1046000441e8019009609ac01385471b1a2dfc03b4027991a208c00c804b049e0a8c2768001107a1cc41a988390912009c10b86050de618444da870f0e2605740b181b913e6195425c870906660cac2a0813905e20bcc0488175107e0f1c2e1402785ee2e642938b27107d0006017891100010076248860903da2e2c2168366800300040178047009e127c41f83530de6182400c86110e1e27cc00e811d107620e42a784ef004e0a743e782e912e615b445281d3142600aa013c02f0002011c00c804f003a047441c883b00960d4c02886f30c221c3c4f9849f107e1c344d0854f0742227450b80dd09de1004411873100ca095412b802d05ea09fc1bc891f067a009a016c6110e26195434e8ba9026e04e41ae838a803b00bc0008047009e127c304801909220894020859d0f9e2294016803b057a189c00e803e80cb00bc1a980510de6184438789f30e1a26844d28001008e013c24f883f10461cc400c804b0982063c08e806f107211dc2a785e307420f441e9837905ca19d405a8284800300bc023804f093e20fc411873106a6014437986090032012c3fe824f0c220a7c6e9870d0e1e1c1c3888713136a26944d089f30cbe1b2c32a80651076063c037807305e201e422084430c620de41c5856d0cfa19dc0418001010207cc27a84828103178c209814506860f8a000c9a5053e093c00083d30102178c4b284770986062c623816a80f301e41e9811080f30a7c04b8079013d025e09c80fb08e60ccc20783c50b7216ec2ee83d105ca132a03cc66b0cda0db426483c508e60c9c50f407390461ff414f8679171a021404f8673016901be08a82f50d3901960ae80410b3a36343be8838809f00bc41a4047805e010e41183530de60064025800f0d7a273a017c043005e03dc6bd83d901b6063402883cf00ca011c0c08c0b009e0c4c007807300de1e82039c54108e101be00781810ada0e0c20a86691545013e6bd8105012d00be3048b07005e013c07580f5087a1824583802f009e02341d4836507e5013e017860905a61da2017c04f041a00bc638810f07dd013e3048b070086011c039804f00f2347c24b86090a7a2334037404f809e0da203cc10f00f101ee5c4882480f3010c023807300f20d1c5c940798c12010c02380730ed2125c4cb4065808e010c304801907ae2c1c5d5806500f203ac039407987ae1d2c24b8361068e0d142b28cab07fe0fec0bb84c5017a0efc23240738c1201ca032c06518e101ce0eb8531034101965d5860907ae2c1c02181e700ca0fb451680730bda075c1a38d4a80cb010c5d581e70c1201945ae81d706d210f2032c04307ae079c3048b0705a6019421e4047808e0b440218d5301ee182436089f9183e36cc023404f83da079c30480490902013c00583b716da0f9416e8c3e808f010c6a98609008e01942f68db903ad0196304876901ea1172023c0431aa61824023806500e71da404682de80cb01940218d5301ee18242f681d70a7e01be1a383ec80cb011c021811318e208346a986090a6e302c64685ed092e02344be404780ca044c02340658086354c07b860907e6050c20b40478086354c07b860918e2011c0d08ad90e7e10f41f94047808618246a980f7091610f420b83f280870b3c3048065008607bc21f8c8d008615043048b0707ae07bc24c8015181601941788ddd00de34042d18073125a15ac0238157028101be0c080788087182402182cb0ed1010e64680f71816019402882f10032075c1d481a10922010c037831d072a0edc496807a808703dc0d084910752075c6468c0b00ca0144178801900de0c7402186330c4e01ee21a804b00f602746b180b111961ffa03dc47501ee012c04d80b304e6213406584a506b201ec40284af100501ee5038004808701bc03d860912ea010a058cdd30009010e037831d00f6075c64680f71816006416685391bba00bc05280430196026a037cc8d0032297407b8c0b00ca0bc405880e7148201ba073c0510302022447340b18086277c064407b991a019417880190ada01ec18e800f00a210d462e407b95f22e72032cc8d0c120f64583804900060bc400c8a5d06462e740328959085e0e4c0d080430922012400c83b908c10196001800f0c120f64219804f1afa0684248802f0c220784383841911d2187c5ad80248033098405880190006182c1ec80650ed215844fc8189191a18f43d68c3a80cb006430580b104c2019415482af056a040c34f807b16ba013c37c407b8032098430580b107b217c40738065055e0ad415481030d3e09cc03d829b02aa03d41a583f082070194154801901ce0ad4130860b01620f642f88003001e012417883150016040c5818273004a04ac11983651729040e001800f04022db42198025020d039e032801904c2182c05883d90be212241cb80e7091a123c07a860b199a15c40d840e78032000c05882610c160f642f8848900ca0e5c246848f01ea003c02482f1062a0e740058707128e2db2032c06504c2006430580b107b217c407385fb04422ffc1f8874b009e040c1a884d7186e0eec2758ae705ce3132081c0b1003201246a189ef062a04ea073c0b10032) (ReplayFast.packedGroup 6 0x1c7c34d88ff0caa00840078017049e184414f8aad026610cc1714017800e1ffa007c3250032004438d80170042000406b80cf1342009c0038039043a003c0ba89d30969003e00c8001002e035c0138021019e00e410e832500221c6c01380170042000406b80071092268400080cf0c2e001c0118bb5001d008e27c87c68043001c41a4017864a295c008400f804e0064003800104b6033c0078037043a12d2008c0270032001c00080251bad003e056874703c9001e01380010032012c0088007002e127c00780d700560f5c010802310522bd44d187ed05ee0a8c27689410dc617ec21981351005008e0038017093e003c01380190042008c0088c0b01a1008e0038001002e127c00780270046368c010802b0022035c00c8a27009615fc0c584f3105a366425082a30d461c641438ac31791008e010802b0002004400b80d7093e003c0038027144e008c016882d00ba1f92016c0170002004406b8019093e003c212804a8047005c010802b07ae000400880d7004e006424f800f000e03446bf89410866304c1dc40218056005c31c80170022006454981f6802f00040038011004e006402580210006014400b886110c61fb4017885e802f00040138011144e005c003832101ae128437786d90042000c0288c8d02ea0064025832101ae289c016897318fa021c52240218002004406b8017191a001c0138a270032012c0078bfb064224ba00bcc8d000205d40038011004e0064025883f10761f9c41c88230b0e1a3a003c011000e000415d805102ea035c01081b70846005a010c0070022000415d80510042035c0138a590e1e27cc0118807100a28e440440238e1e27cc0088027000e00040ba80d711da13b44b48c7c800f008401380110056000406b83d7144e006402580071892261424f82d9100e2dc4007819b0046250462f805108660e0c3058b13085d00860138031000e312424f80208063004400080d702ea0aec0288031057e1c5402140318022000415d805102ea00ac00c804b049e09ac01380d707ae289c002860f053e1c3c0118b8113e61b9c04e83f107de10f4086803f06ca06dc5c282c3002e0d1406c826313de13140e781d10a461894313822e80572444411801106a601440158001107e161c0ba8839004e20ec1a9805109e22852015c01100020064025849f001e035c62b4011805600443e7402f86c62774688402b92720064008802710760f043f38911004e20ec27c800119f220f41a980190096208c1e5849f001e1af4500401187ae004400a848d06c2056c3a583f1013a00ac06789391572143c49c80cf0866009c21e8003001e2f4c160802e805700441b0848d07ae1d2c1f88c611312182c21e815a8023009c00c801100561c9c08f8031018e01a4096837513dd00c61eb83d48057004401380190056154c47584e7018d00ae008848f005605cc0ff83d7029e182c0e08027003224e40d5806b00ce0dd423289ee805700ac638402f804e006402580b10db500ae1eb8011004e00643a588eb09ce2f140634023804e006400783d70002012c01186e30009008e5b8823e80230f5c0118d6307de044c0118d631452008c56383d71ac600e41f783f10022075c01380010032182c2558bd30ac608043608c0b0bea32ec19a821f09620754162402387ae009c1ea401187ae009c008808d01261c5a008c02307ae053c3058125002204a44654027805e000406b802f0a82302c0158027091214144e684b906c20dfc104817f191a14bc0648a2c805f0004020803100a200bc0ba803b0c0a010e11f800e807732340208505004e302c015819107ae0f6c07b852f006200bc0008d028063302c01580270c160f640c8402f976600ac0138041007614142448c0b0032323448982c706c2075c01783d713222efc3538ac5006202e42328123061237fa017c027008214140158c0b0032323448982c706c22ecc01d848917c20cc40c281a7163614bc46485cb153e0dcc03480cd005e042c184402f804a00bc30740418082010c02885090bf60064013802b1816010402383d900962ecc00785090002012438285ab004a0fb421982db01a624fc38687e5105a1fec27f889d19dd012600c802b008e302c162802707b2182c70e81d7094a306c4d34047804e01243e0860b07b23874284802b003218e402385d91b520ebc4dc4047866e0c2a021c041141a00646058041008614240158a0a808700046058041086a183438388e90e1a227420285090056006402586a5143a003c1d280d318aa1f943fd84ff19dd01060008175181600ac307870d0e1e22744f9895112e631f4404855710c500b6414882f09f62852015cc0b187a116401580270a1a17d41eb80190c7a022c244894b00da1ef43a7800b06c201f428b802d032e05c46638cd4805b0294072402b804e143422c85f507ae2cec00c82d90002012c016802b01ae183c386869b0f92297c01fc3d7128500be38689a500320b64025800f011201ec12782d6805712242868027000218f4302807d0acd009e6468001107a0d4c0288027005600b40ba8c39107d00b630285090b2610843198c17178e2494103833b0bb20eec0e584e8805732340214027991a208c000883d06a6014400c804b004e151c0158c57001d00ae015849f1069009e01580270fce13b4646882306a6014400c804b1072))) (q (q (ReplayFast.packedGroup 6 0xec040843501c103360be831e819700c41278c0b003d032612780110061031e0008c2e81270284049848d0be1012e01b80390c3a24242b6858300e6012a045c0910116002a061c01f006201a44dd40bd893a035a039c139026e037a025c32d003e0a74025804300e600ea055c1fd0b4e0a241b88993052202aa05dc289169218c45fb8215001502e60198545005d02de01882a3007502d6285819d0325006e00d85c68167101421e40b1880a1192028c42f00a102be2148050815b10ac02840a181ea014204cc43b00a1025e0768050812b03cc0284093883e0142048c45500a102361c8805081171144028408987260142043c3df00a1020e1ec80508103182c028403d8c0e014200dc01b007901f617b8118809f1804027407b8a22145a037c2b100dd01e6302897480ef122437d406f817e06fc5ee807680b731fc02d806e80ef06745d682990bda029c1b78cad022e100a03ac43100a101ce285819d1232335448e83510bda02da037c0bf05620a5a035c5ed092a0694249806a80db123424780c280d7030c14d400180022bc2030c00100c101a60008d5a80cf00040574035800200d2032c0010515017e0008b0a80bb000459c40538002115a027c0010cc101360008c4a8097000468740498002341a023c00100bd010e0008b2280830004577403f80020b2201dc0010fe900e6000874c806f00044184033800221ca018c001103d00be0008876804b000431d4023800218fa00fc001101500760008864802f28bc10d836c80070004001884e800f00044364003800200940d7801d0046007c00180510b6a21945438c0b002e1ac4003802b80020c94308870d0d36202c43684770e9a207c6ad824f00ee178c0b08167005e104409c8904800f00942c681f9000e2c62012c0250b1a180400181b50c02163458c8631004a00ac5d781c3004a008c192858d075a1754102824a8057007400f80010a350076012858d0c02000c0ec8b8b0042229458c8ca1003a07e45a68798803b124400e40258002213c000801f10ca16340118a69000601442a08a590e1a1a6c015802508ee21b423a8601114a04242e7801d803a252c005402b800203e40018051109e00ac018402f8002207c1e883d30bc21d3401740318002207c1e883d30bc21d34605802f88a6202a012c001000615045438a690b1a2a740108025005707e426a8b18804b1b1440f402380022674418401f803e0b342c6855d0c0207642458023162212f42888c0b1595008e300858d0aba122c29a80031b120edc64d401f8aba0fd200bc001000623fc5438610802700044d087a88023004418c82610c0a000c00b8067003e0a6c0cf8223034a004c16f401f8002007c05f87dc803f005c0018605063205b4113802e802f000413086050632005c00180e3004605642f8802b03ba01d4008886500661fd4012860f0ada1c340fc889d1632119c6c780a11aaa007a016c0011b3900ae18c830505622f9c0fc856d04c2000c302802303ba0044012c00110e632244324017804a005a009c6b7020a004a012c26106320a54158801980021f7200bc00104c20c6414d8605003217c40aa81a909ba005c0fc40198002004400c887310ca21b43fa80af09e61c3444e8cef1115006618c8a4301ee005600088408023098418c801905361814008815304460b546664011802a0064008802504c20c6414a829b09b62f3419c800e804b000400c801504c20c6400881cd0a390046000801504c20c6430282df020a006414d800300220c440ce82ab032a049c007801300160efc1de80990806213a008c01504c20c6430282df00320a6c01280110056049c4db846103f100ae00082610632006414d8011002a0a5452181a50016060c0b7820a80230c641308605000601a403580110352169c244842703f1009613083190c0a0b7c14d800300560044012806b169206a2015c2610c0a049c10a88a4804b00041308319052a18140b78c76802b098418c860505be041400c829b0006231c012802d006200ac58c8015148600445e0806901762e42018c019020a098418c829b000601ac033819f034a004c5ee837507fd00b61308319053600b4015822b005f15c40fc402d84c20c6430282df0536000c247814b002204a45e084b8805718140d485930d7e140c0fc83bb18e63212012c001020a231c1308319052a0a6c188819d039a06540e484bf109e2c645ee81f90806166445940198632098430280030292006418c82610c0a000c012822703f215c406183f7091a2202013c001189e21ca012cccd03e201340924019863209843028003004607a400c402396de004200cc00104c2000c18c80750e5600640fc820b00420314005859902dd0086000884e8033000400bcb19109d00460c382de801f0004237400783da0c541cf400580060142000cc8d000e00040138004800f000469b82e1002d00060038835001e127400380010032004406b80210fd213cc60887ff023e1f42010c007004231243e840218002003c008849d00420aec04a84ef004601440ba8a148047003c24e80010eb10086000800f093a1d640008175000e2134008800f0032001c025868f0fd1004600380271091003e00380271092001c4238011001e2b8c10b4011801e085c0018051000e00044258c2b1099003e00c804b05ee0c94008871b0e32) (ReplayFast.packedGroup 6 0x34c00b80308017005410b801f0072002400085030912020c6468037010206b4018804d049e11a40ae8ad112a6002c46440178b422b9428386be800300540048039003e085c00380010076323401b80170062008413083d7003a27e42228435018d005e0c5826e800332340108025000e085c1eb801700660104000847f0c1e08fc387870701021b9c474852114aa032c1c1844104c201d4057814f0125005e288855d008a005a00ec26107ae0204440814f091a01b4030809a802f075c1eb851109161574304809100f601dc2c880eb014a0302005c097010202640284009802e014c00e800b000a005c01789870e221b2c38789f30e1a1c1c2a78435003e00e4004803716a2058401580330192033c0fa8b8107a60f441da83e70cd6028405d83c908e500ae01180210053278c03c8baf011e013a004c01d003e005c017854f001600144c3870d011a1c3c4f9889d0e0e00e419280090066033c4f68c3507a60f440b083b50d2225cc4b885730475002600e801f0016005c01780090042001c300851f064a0074017854f000a261c386808d0c2e028c018824f1162261c38789f30a9e25c44b982130e1a269444e823b0d2219fc35586e902021624140805706010026004801b92de00ca004c005086a153c4c3870d113a1c3c4f987070cbe0c9423b820f0012285c4d789a10742147c1e480b706b6006a00bc00b000a10d400f801d007200542da80030082017c06480e9153a1c3438983d307a21954014802b005a00dc5c089b502ca059c0b08411076a005a016c4ff00a900ae44e8005086a000c020801f01922a741e883d3006616d401c808d094633bc01640178d2a19ac00b4029800a10d40018041003e008444e85b5000e26bc01d8029006e00ac02d8018805b058420883b50d2a19ac01480371702005e05d821080170074646800b0092014c01b801f005e008410b854f11221c3438388e905f21c4c32a82350e1e27cc44e8c4100760df401c89730af60de4340810104de00c403780188017005c6468025003a012c016801d191a005c0258021006e085c5178025003e00f4307870d0d3626940238059088a112427f803b001600c402680c30196093c042821880b3016427f803a808f13042768039167a13fc0c2804704de00c2025c4f1000d005e00b8020805b1c6447f80670c1e00cc2a0802c807b15040168040802f32340128217003e005c01e8719009500f600e88ff00ce00f4019404b991a009400b8037042e007c00e803d008200cc02f8c110c1e152401d87130caa0164222800b0156013402540598a1624dc30f861b00620bc42b68bd5123202a43b085e500d6034201ec037007200b42a08c110076142c5aa8b3d00fe00c2016c6090b1612445c5853501222dec05f4017842e007c00e8015000e005c0208033000200b43078a110a9222e4644870d0e0e05844d088e90ad2016452a4017803e00e430480170e361c6434d89a511fe190c21b8a3f0c220d3c21984350ce2021c01e83dd0062013404f80c2802f0f5c2da8037042e243c51780171822183c508803b0e1a1c4c0b389a10caa15a41b68691047a0cac178804d04b2006200bc609006e085c01c855b0ab2005c2208445007a02b403a8433013202243088c7103ae1c343898b5d1342195417885690199005e2ac855b0a8228bc4878d570c36005c039838b0ada0ca404a80690e260f0c32a80d4812b190c21b8a3f069902465b185d08017142c0ce80910f8202d405e800a8123098404a80c501220c5c090813081a70bdc09940d181de3282067c05f01921972046c16716a1015601d850b0b2618dc02a82490bca36a42ec83b10c5100f604b8a690079021e043808b011a02b404a800a8143110c05040cd889201cc19640cb809a187205fc50b03f500fe5ef8a790346290c14980bf007d02f61218da8817704e447740a384c2028a05bc55112d500f601e80950b2101460288acd0159027e042809e8143111c1c5408d811a02ba01ec097007a29d4050403d807a022424b8534815710dc4448bf2815312544fe40a788222cd41f14069947e10e43634065991a01a2030c0a700c235c202dc065157501066468040805300a401040418042010410b80bd002a016c2a08005003a10d4008801907ae18140a780a903ae2b1c6718c6a815303c40de801f00d2225a051c0ab017501fe0c2826e80830054646804080ef123c51a4045891a0d8425b4041817a016c01980390a8202e42a6854b00fe10cc21a8439008a19bc33e8083006e00cc00e8039003201dc00f80a9000e11fc020871b0d36178c477800d04ea09c4018815d008609840de816b027e028c05081788153006430b80250912140c56984b707660d84101831f18e2071c0548a2d154101fe019854b0a9a02e401b80bd003a016c01c8541003201dc00f86110e1a1c1c34d88e9016e00ec2888041000e1224569807b096e05740b880f906c209d403f8b0f008901065e78a5505ee010205bc0370c221c1c47480390086116c4da804102ba2954569800680ef185c0128037006605ec03b803b000e000427c8021054e00c402680b7115101de03b80ca80b7016c00c40cb95a6140c066409b8142026a02dc0cb0022032c13e80bd003a005464680370bc209340198039042e010401083d713660a9c55d80bf0776007c671805b0be2)) (q (ReplayFast.packedGroup 4 0x1c2000c001001600bc00680110a0200ea006c00100a5002e30b8001005e323401b801f0072001c260800b00620134004824f001a03f424e869b134a034c35886af11fe23a43078611163e0be4484811b0aaa03fc06f400b801200040178c8d006e004401d823900161ac419582f10026323400382610c1200fa009cc8d0002018c013400b80160052008c013000d003e18c80110b3a003a009c5a1110628f453c4007800e000401784f50042005c00f80190062093c0038001005e323401b8039000a006c05c8033006a183c23f856f0e1a178c52889a100260f4c11b8483028e029c346401b991a0004011802880330064010400f991a00040074019800e00040178c8d002e008c4f5801a8017000447f860f001602e200bc001191a085c01c801f006e00bc0038575002e00c4026807d001a31741e7809d08660fbc00a40178002012400a800700020084017801b001709841eb89f8800700ec00c806f0041000600080650016008400f800100ca005400c829d157626cc1dd8003016204bc0e2400395760a7404582ad0086281401d40018042006400080030082007c06480051702005404e83d7145a2f14059400b80060042000c2170016111421a801f0072002400085030912130424e8c8d006e0094308805d0e1a1c4c2b6869b0caa) (ReplayFast.packedGroup 2 0x18163234003801f0002019402180028003005400480070002085c3028489001600c40028c8d006e007c21a8dd3013a00841eb8c8306c23502005c001042e003c00340018042185c6468037003e00e400384c100160004018804d049e09bc07e8469030a1a6c0d9803b001a127466a80d30ada))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h36 h44 h48 h58 h59 h61 h62 h64 h93 h94 h100 h102 h112 h122 h123 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u48 (R u44 (R u36 Z2228 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2234 36) 44) 48)
  have u60 := (R u48 (R u44 (R u36 Z2240 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2241 36) 44) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1093 70),(R (R Z2221 u108 108) u123 123),(R u121 Z3142 121)⟩,⟨(R u1 Z370 1),(R Z1344 u59 59),(R u57 Z2502 57),Z3501⟩,⟨(R Z656 u30 30),(R Z1558 u29 29),(R u36 Z2666 36),Z3861⟩,⟨Z894,(R u44 (R u36 Z1810 36) 44),Z2820,Z3970⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4076,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1146 71),Z2311,(R (R Z3236 u59 59) u64 64)⟩,⟨Z450,Z1377,(R Z2562 u58 58),Z3572⟩,⟨(R u71 Z720 71),Z1579,(R Z2721 u61 61),Z3902⟩,⟨Z937,(R u7 Z1965 7),Z2845,Z3990⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z4120 u42 42) u60 60),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1194,Z2382,Z3317⟩,⟨Z513,Z1420,Z2594,Z3733⟩,⟨(R u1 Z795 1),(R u1 Z1649 1),Z2753,Z3927⟩,⟨Z975,Z2005,Z2882,(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4148,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 (R u93 Z1255 93) 121),(R Z2430 u112 112),Z3378⟩,⟨Z587,(R u94 (R u93 Z1508 93) 94),Z2639,Z3801⟩,⟨Z854,Z1727,Z2786,Z3948⟩,⟨Z1034,(R u121 Z2104 121),(R u57 Z2928 57),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 (R u70 Z1100 70) 94),Z2281,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u1 Z383 1),(R Z1348 u59 59),(R u121 Z2516 121),Z3512⟩,⟨(R u70 Z670 70),(R u93 Z1564 93),Z2678,Z3874⟩,⟨Z905,(R Z1874 u5 5),Z2832,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),Z2323,(R Z3258 u123 123)⟩,⟨Z460,Z1405,(R Z2567 u58 58),Z3579⟩,⟨(R u71 Z727 71),(R Z1608 u30 30),Z2729,Z3909⟩,⟨Z947,(R u7 Z1976 7),Z2850,(R Z3996 u43 43)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4126 u43 43),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1207,(R u48 Z2390 48),Z3321⟩,⟨Z522,Z1427,(R Z2615 u59 59),Z3761⟩,⟨(R u1 Z806 1),(R u65 Z1675 65),Z2760,Z3931⟩,⟨Z979,(R u48 (R u36 Z2028 36) 48),Z2886,(R Z4016 u12 12)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4153,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u93 Z1261 93) 121),(R u48 (R u44 Z2436 44) 48),Z3388⟩,⟨Z610,(R u94 (R u93 Z1513 93) 94),(R Z2645 u123 123),Z3818⟩,⟨Z866,(R (R Z1745 u100 100) u102 102),(R (R Z2804 u102 102) u126 126),Z3954⟩,⟨(R u93 Z1041 93),Z2112,(R u121 Z2941 121),(R Z4038 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4066 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),(R Z2300 u61 61),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨(R u65 Z403 65),Z1365,(R u121 Z2525 121),Z3545⟩,⟨(R u70 Z677 70),Z1569,Z2686,Z3878⟩,⟨Z919,Z1892,Z2836,(R Z3980 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4099 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,Z2328,(R Z3263 u123 123)⟩,⟨Z472,Z1409,Z2577,Z3615⟩,⟨Z735,(R Z1612 u64 64),Z2739,(R Z3917 u42 42)⟩,⟨Z952,(R u71 Z1993 71),Z2856,Z4002⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4131 u43 43),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1225 57),Z2419,Z3333⟩,⟨(R Z575 u108 108),(R u94 (R u93 Z1459 93) 94),(R Z2619 u59 59),Z3776⟩,⟨(R u65 Z828 65),(R u65 Z1682 65),Z2765,Z3937⟩,⟨Z996,(R u57 Z2081 57),Z2906,(R (R Z4022 u12 12) u43 43)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4158,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1292 u30 30) u58 58),(R u48 (R u44 Z2453 44) 48),Z3417⟩,⟨Z619,Z1534,(R u36 Z2650 36),Z3828⟩,⟨Z875,Z1789,Z2808,(R Z3960 u43 43)⟩,⟨(R Z1053 u69 69),(R (R Z2167 u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4071,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1129 7),Z2304,Z3231⟩,⟨(R u65 Z412 65),(R Z1373 u123 123),(R u121 Z2532 121),Z3564⟩,⟨(R u7 Z695 7),(R u93 Z1573 93),(R Z2696 u100 100),Z3882⟩,⟨Z929,(R (R Z1902 u69 69) u102 102),Z2840,Z3984⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4116 u42 42),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1181,(R u62 (R u48 Z2345 48) 62),Z3308⟩,⟨Z504,Z1415,(R Z2589 u122 122),Z3620⟩,⟨(R u48 Z755 48),(R u94 Z1626 94),Z2749,Z3921⟩,⟨Z964,(R u71 Z2000 71),Z2869,Z4006⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4136,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1246 121),Z2424,Z3372⟩,⟨(R Z579 u108 108),(R u93 Z1466 93),Z2626,Z3786⟩,⟨(R u65 Z837 65),Z1693,(R u62 Z2770 62),(R Z3944 u12 12)⟩,⟨Z1002,(R u121 Z2096 121),Z2910,(R Z4027 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4164,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u94 Z1307 94),(R u57 Z2493 57),Z3456⟩,⟨Z633,Z1543,(R u36 Z2657 36),Z3833⟩,⟨Z884,(R Z1797 u100 100),Z2813,Z3966⟩,⟨(R u6 Z1073 6),Z2214,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4056,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),(R Z2222 u123 123),(R u121 Z3143 121)⟩,⟨(R u1 Z373 1),(R Z1345 u59 59),(R u57 Z2503 57),Z3508⟩,⟨(R u70 Z664 70),(R u93 Z1561 93),Z2674,Z3866⟩,⟨Z896,Z1852,Z2821,Z3971⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4091 u42 42),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1148 71),Z2313,Z3240⟩,⟨Z451,Z1380,(R Z2563 u58 58),Z3574⟩,⟨(R u71 Z721 71),Z1585,(R Z2722 u61 61),(R Z3904 u12 12)⟩,⟨Z939,(R u7 Z1967 7),Z2846,(R Z3993 u42 42)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4122 u42 42),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1196,(R u48 Z2384 48),Z3318⟩,⟨Z516,Z1421,Z2598,Z3735⟩,⟨(R u1 Z798 1),(R u1 Z1659 1),Z2754,Z3928⟩,⟨Z976,Z2011,(R Z2883 u64 64),Z4013⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4149,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1257 121),(R Z2431 u112 112),Z3382⟩,⟨(R (R Z601 u5 5) u29 29),(R u94 (R u93 Z1509 93) 94),(R Z2641 u123 123),Z3803⟩,⟨Z856,(R (R Z1741 u100 100) u102 102),Z2792,Z3949⟩,⟨(R u93 Z1035 93),(R u121 Z2106 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1102 70),Z2287,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u65 Z396 65),Z1351,(R u121 Z2519 121),Z3515⟩,⟨(R u94 (R u70 Z673 70) 94),Z1565,Z2680,Z3875⟩,⟨Z907,(R Z1875 u5 5),Z2833,Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),Z2325,(R Z3259 u123 123)⟩,⟨Z463,Z1406,Z2568,Z3606⟩,⟨(R u71 Z729 71),(R (R Z1609 u30 30) u64 64),Z2730,Z3910⟩,⟨Z949,(R u7 Z1978 7),Z2853,Z3997⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4127 u43 43),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1210,(R u48 Z2392 48),Z3323⟩,⟨Z525,(R u94 (R u93 Z1455 93) 94),(R Z2616 u59 59),Z3762⟩,⟨(R u65 Z821 65),(R u65 Z1676 65),(R u62 Z2761 62),Z3932⟩,⟨Z982,(R (R (R Z2059 u100 100) u102 102) u112 112),Z2887,(R Z4017 u12 12)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4154,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,(R u48 Z2444 48),Z3412⟩,⟨(R u93 Z612 93),(R u94 Z1518 94),(R Z2646 u123 123),Z3823⟩,⟨Z868,Z1746,(R (R Z2805 u102 102) u126 126),(R Z3957 u42 42)⟩,⟨Z1043,Z2161,(R u121 Z2942 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4067 u43 43),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R Z2301 u61 61),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨(R u65 Z405 65),(R Z1370 u123 123),(R u121 Z2528 121),Z3546⟩,⟨(R u94 (R u70 Z679 70) 94),Z1570,Z2688,Z3879⟩,⟨Z921,Z1895,Z2837,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4101,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1172,Z2329,Z3295⟩,⟨Z474,Z1410,Z2579,Z3616⟩,⟨Z739,(R (R Z1613 u30 30) u64 64),Z2745,(R Z3918 u42 42)⟩,⟨Z955,(R u71 Z1994 71),Z2857,Z4003⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4133,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1226 57),Z2420,Z3335⟩,⟨(R Z576 u108 108),(R u94 (R u93 Z1460 93) 94),(R Z2620 u59 59),Z3778⟩,⟨(R u65 Z830 65),(R u65 Z1684 65),Z2766,Z3938⟩,⟨Z998,(R u57 Z2083 57),Z2907,(R Z4023 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4159 u60 60),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1293 u58 58),(R (R u48 Z2459 48) u64 64),Z3424⟩,⟨(R u93 Z622 93),Z1539,Z2651,Z3829⟩,⟨Z878,(R Z1794 u100 100),Z2810,Z3961⟩,⟨Z1057,(R Z2168 u122 122),Z3096,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4072,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1130 7),Z2305,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z417,(R Z1374 u123 123),Z2537,Z3566⟩,⟨(R u7 Z704 7),(R u93 Z1575 93),(R Z2697 u100 100),Z3883⟩,⟨Z931,(R u6 Z1912 6),Z2841,Z3985⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4117 u42 42),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1184,Z2362,(R (R Z3313 u112 112) u126 126)⟩,⟨Z506,Z1416,(R Z2591 u122 122),Z3661⟩,⟨(R Z787 u112 112),Z1638,Z2750,Z3922⟩,⟨Z972,(R u71 Z2002 71),Z2878,Z4007⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4137 u60 60),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 (R u93 Z1249 93) 121),Z2425,Z3373⟩,⟨Z580,(R u93 Z1468 93),Z2627,Z3787⟩,⟨Z840,(R u36 Z1696 36),(R u62 Z2771 62),Z3945⟩,⟨Z1003,(R u121 Z2098 121),Z2911,(R Z4028 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4166 u60 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1319 u122 122),(R u57 Z2496 57),Z3488⟩,⟨(R u6 Z638 6),Z1544,(R u36 Z2659 36),Z3835⟩,⟨Z886,Z1798,Z2814,Z3967⟩,⟨(R u70 Z1086 70),(R (R Z2217 u108 108) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u94 (R u70 Z1097 70) 94),Z2276,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u1 Z376 1),(R Z1346 u59 59),(R u57 Z2505 57),Z3509⟩,⟨(R u94 (R u70 Z667 70) 94),(R u93 Z1562 93),Z2675,Z3868⟩,⟨Z898,Z1866,Z2823,Z3972⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4092 u43 43),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1150 71),Z2315,Z3245⟩,⟨Z454,Z1386,(R Z2565 u58 58),Z3575⟩,⟨(R u71 Z723 71),Z1587,(R Z2724 u61 61),Z3906⟩,⟨Z942,(R u7 Z1973 7),Z2847,(R Z3994 u42 42)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4123 u43 43),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1200,(R u48 Z2385 48),Z3319⟩,⟨Z519,Z1422,Z2606,Z3756⟩,⟨(R u1 Z802 1),(R u65 Z1670 65),(R u62 Z2755 62),Z3929⟩,⟨Z977,(R u48 Z2019 48),(R Z2884 u64 64),Z4014⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4150 u60 60),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1258 121),(R Z2432 u112 112),Z3384⟩,⟨Z607,(R u94 (R u93 Z1510 93) 94),(R Z2642 u123 123),Z3805⟩,⟨Z860,(R (R Z1742 u100 100) u102 102),(R (R Z2800 u102 102) u126 126),Z3950⟩,⟨Z1037,(R u121 Z2107 121),(R u121 Z2939 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 (R u70 Z1103 70) 94),(R Z2297 u61 61),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨(R u65 Z399 65),Z1353,(R u121 Z2522 121),Z3521⟩,⟨(R u70 Z674 70),Z1566,Z2682,Z3876⟩,⟨Z913,Z1889,Z2834,Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),Z2326,(R Z3260 u123 123)⟩,⟨Z466,Z1407,Z2570,Z3613⟩,⟨(R u71 Z730 71),(R (R Z1610 u30 30) u64 64),Z2733,Z3913⟩,⟨Z950,(R u71 Z1988 71),Z2854,Z3998⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4128 u43 43),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1216,Z2396,Z3327⟩,⟨Z526,(R u94 (R u93 Z1456 93) 94),Z2617,Z3763⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),(R u62 Z2762 62),(R Z3933 u60 60)⟩,⟨Z986,(R (R (R Z2063 u100 100) u102 102) u112 112),Z2890,(R Z4019 u12 12)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4155 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1283,(R u48 (R u44 Z2448 44) 48),Z3413⟩,⟨(R u93 Z616 93),(R u94 Z1519 94),Z2647,Z3826⟩,⟨Z869,Z1784,Z2806,(R Z3958 u42 42)⟩,⟨(R u93 Z1045 93),(R (R Z2164 u108 108) u122 122),(R u121 Z2943 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),(R Z2302 u61 61),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨(R u65 Z408 65),(R Z1371 u123 123),(R u121 Z2529 121),Z3547⟩,⟨(R u7 Z691 7),(R u93 Z1571 93),Z2691,Z3880⟩,⟨Z926,(R (R Z1900 u69 69) u102 102),Z2838,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4113 u42 42) u43 43),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1176,(R u62 (R u48 Z2332 48) 62),Z3297⟩,⟨(R (R Z496 u12 12) u43 43),Z1411,Z2583,Z3617⟩,⟨(R u48 Z743 48),Z1620,Z2747,(R Z3919 u43 43)⟩,⟨Z958,(R u71 Z1997 71),Z2859,Z4004⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4134,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1231 57),Z2421,Z3339⟩,⟨(R Z577 u108 108),(R u94 (R u93 Z1462 93) 94),Z2621,Z3780⟩,⟨(R u65 Z834 65),(R u65 Z1685 65),(R u62 Z2767 62),Z3942⟩,⟨Z1000,(R (R Z2086 u42 42) u43 43),Z2908,(R Z4025 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4161,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1294 u30 30) u58 58),Z2488,Z3425⟩,⟨(R u93 Z625 93),Z1540,(R u36 Z2653 36),Z3830⟩,⟨Z880,(R Z1795 u100 100),Z2811,Z3962⟩,⟨(R u6 Z1063 6),(R (R Z2169 u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4045 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4073,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1142 71),Z2306,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z421,Z1375,Z2541,Z3568⟩,⟨(R u7 Z706 7),(R u93 Z1576 93),(R Z2698 u100 100),Z3884⟩,⟨Z933,(R u6 Z1925 6),Z2843,Z3986⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4118 u42 42),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1186,(R (R (R Z2379 u102 102) u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩,⟨Z507,Z1417,(R Z2592 u122 122),Z3668⟩,⟨(R Z789 u112 112),(R u1 Z1644 1),Z2751,Z3925⟩,⟨Z973,(R u71 Z2003 71),(R Z2880 u64 64),Z4008⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4139,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1251 121),Z2427,Z3375⟩,⟨Z581,(R u93 Z1471 93),Z2633,Z3789⟩,⟨Z845,Z1699,Z2780,Z3946⟩,⟨Z1004,(R u121 Z2100 121),(R u57 Z2926 57),(R (R Z4029 u12 12) u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1322,(R u57 Z2497 57),Z3491⟩,⟨(R u6 Z648 6),Z1552,Z2660,Z3837⟩,⟨Z889,(R u36 Z1800 36),Z2815,Z3968⟩,⟨(R u70 Z1089 70),(R (R Z2219 u108 108) u123 123),(R (R Z3103 u108 108) u123 123),(R Z4052 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1099 70),Z2278,(R u121 Z3148 121)⟩,⟨(R u1 Z377 1),(R Z1347 u59 59),(R u57 Z2506 57),Z3510⟩,⟨(R u70 Z668 70),(R u93 Z1563 93),Z2677,Z3873⟩,⟨Z902,Z1869,Z2824,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),Z2317,Z3247⟩,⟨Z457,Z1404,(R Z2566 u58 58),Z3577⟩,⟨(R u71 Z726 71),Z1595,(R Z2725 u61 61),Z3908⟩,⟨Z945,(R u7 Z1974 7),Z2849,(R Z3995 u43 43)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4125 u43 43),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1202,(R u48 Z2386 48),Z3320⟩,⟨Z521,Z1423,Z2607,Z3759⟩,⟨(R u1 Z804 1),(R u65 Z1673 65),(R u62 Z2758 62),Z3930⟩,⟨Z978,(R u48 Z2025 48),(R Z2885 u64 64),(R Z4015 u12 12)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4152,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u93 Z1260 93) 121),(R Z2433 u112 112),Z3385⟩,⟨(R u93 Z609 93),(R u94 (R u93 Z1512 93) 94),(R Z2644 u123 123),Z3806⟩,⟨Z863,(R Z1744 u102 102),(R (R Z2803 u102 102) u126 126),Z3953⟩,⟨(R u93 Z1039 93),(R u121 Z2109 121),(R u121 Z2940 121),(R Z4037 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1116 7),(R Z2299 u61 61),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨(R u65 Z402 65),Z1356,(R u121 Z2523 121),Z3524⟩,⟨(R u94 (R u70 Z676 70) 94),Z1567,Z2684,Z3877⟩,⟨Z916,Z1890,Z2835,(R Z3979 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4098,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1158,Z2327,(R Z3262 u123 123)⟩,⟨Z468,Z1408,Z2573,Z3614⟩,⟨(R u71 Z732 71),(R (R Z1611 u30 30) u64 64),Z2738,Z3914⟩,⟨Z951,(R u71 Z1991 71),Z2855,Z4001⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R Z4129 u43 43) u60 60),(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,(R u57 Z1220 57),Z2398,Z3331⟩,⟨Z556,(R u94 (R u93 Z1457 93) 94),(R Z2618 u59 59),Z3775⟩,⟨(R u65 Z826 65),(R u65 Z1681 65),(R u62 Z2764 62),(R Z3934 u60 60)⟩,⟨Z987,Z2064,Z2896,(R (R Z4021 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4157,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1291 u30 30) u58 58),(R u48 Z2450 48),Z3415⟩,⟨(R u93 Z618 93),(R (R u94 Z1533 94) u126 126),Z2648,Z3827⟩,⟨Z873,Z1786,Z2807,(R Z3959 u43 43)⟩,⟨(R u93 Z1048 93),(R (R Z2166 u108 108) u122 122),(R u121 Z2944 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4070,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1127 7),Z2303,Z3211⟩,⟨(R u65 Z409 65),(R Z1372 u123 123),(R u121 Z2531 121),Z3563⟩,⟨(R u7 Z694 7),(R u93 Z1572 93),(R Z2694 u100 100),Z3881⟩,⟨Z928,(R (R Z1901 u69 69) u102 102),Z2839,Z3983⟩⟩,⟨⟨⟨Z188,(R Z4114 u42 42),Z188,Z188⟩,Z1178,(R u62 (R u48 Z2343 48) 62),Z3299⟩,⟨Z503,Z1414,(R Z2588 u122 122),Z3619⟩,⟨(R u48 Z749 48),(R u94 Z1624 94),Z2748,(R Z3920 u43 43)⟩,⟨Z960,(R u71 Z1999 71),Z2863,Z4005⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4135,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1232 57),Z2422,Z3341⟩,⟨(R Z578 u108 108),(R u93 Z1465 93),Z2623,Z3784⟩,⟨(R u65 Z835 65),Z1687,(R u62 Z2768 62),(R Z3943 u12 12)⟩,⟨Z1001,(R u121 Z2093 121),Z2909,(R Z4026 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4162 u60 60),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1295 u30 30) u58 58),(R u57 Z2490 57),Z3443⟩,⟨(R Z628 u69 69),Z1541,Z2654,Z3832⟩,⟨Z882,(R Z1796 u100 100),Z2812,Z3965⟩,⟨(R u6 Z1069 6),Z2209,(R (R Z3100 u122 122) u123 123),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4074 u60 60),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1144 71),Z2309,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R (R Z443 u12 12) u42 42),Z1376,Z2560,Z3570⟩,⟨(R u71 Z717 71),Z1578,Z2700,Z3886⟩,⟨Z935,Z1958,Z2844,Z3989⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4119 u42 42),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1187,(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩,⟨Z510,Z1419,(R Z2593 u122 122),Z3706⟩,⟨Z792,(R u1 Z1647 1),Z2752,Z3926⟩,⟨Z974,(R u71 Z2004 71),(R Z2881 u64 64),(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4147,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1252 121),(R Z2429 u112 112),Z3376⟩,⟨Z584,(R u93 Z1480 93),Z2636,Z3792⟩,⟨Z847,(R u36 Z1705 36),Z2783,Z3947⟩,⟨(R (R Z1025 u5 5) u29 29),(R u121 Z2102 121),(R u57 Z2927 57),(R Z4031 u12 12)⟩⟩,⟨⟨Z368,Z1333,(R u57 Z2499 57),Z3498⟩,⟨(R u6 Z651 6),Z1553,(R u36 Z2663 36),Z3854⟩,⟨Z892,(R u36 Z1803 36),Z2817,Z3969⟩,⟨(R u94 (R u70 Z1091 70) 94),(R (R Z2220 u108 108) u123 123),(R (R Z3104 u108 108) u122 122),(R Z4053 u43 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
