import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 1630279) (lf 15906676941)) (node (node (lf 1302673) (lf 17046683653) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 1695823) (lf 8523833435)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 1117012018962530456) (lf 3326223)) (node (node (lf 6375858207) (lf 138552693194836) (lf 6375858207) (lf 6375858207)) (lf 1135011022027194524) (lf 13134568224772871192612) (lf 3506497))) (node (node (node (lf 172037) (lf 3342715) (lf 172037) (lf 172037)) (lf 8486322024707295297670) (lf 127008023044291) (lf 1958095)) (node (node (lf 1319057) (lf 13422362631) (lf 1319057) (lf 1319057)) (lf 11879702695) (lf 16040845519) (lf 1720444884832075870)) (node (node (lf 101715094446217) (lf 125355600674856) (lf 101715094446217) (lf 101715094446217)) (lf 1116994424628740264) (lf 696349) (lf 3162395)) (node (node (lf 270365) (lf 139653278580836) (lf 270365) (lf 270365)) (lf 105015911309487) (lf 1612345298024710182) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 1089543) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 119311039013061) (lf 16040927441)) (node (node (lf 1220629) (lf 17046683655) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 1794243) (lf 3162371)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 69825364451407) (lf 3162411)) (node (lf 93469629776035) (lf 1441185969645944864) (lf 136904835915945) (lf 3342685))) (node (node (node (lf 1679505) (lf 13422362629) (lf 1679505) (lf 1679505)) (lf 837765199746654370) (lf 14698537163) (lf 2039929)) (node (node (lf 117110136316053) (lf 14362001425) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 1540282755446259734) (lf 3178761)) (node (node (lf 10537361557) (lf 136351925076026) (lf 10537361557) (lf 10537361557)) (lf 8389107765) (lf 778321) (lf 3408183)) (node (lf 125905692598437) (lf 55531042021443) (lf 16040681643) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 56630151028807) (lf 15906676941)) (node (node (lf 1433735) (lf 1105937) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 6375989319) (lf 2072701)) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 14967070923) (lf 3227925)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 128108474179749) (lf 3178821))) (node (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (lf 26940786647049) (lf 8486466157489704943750) (lf 16040911023)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 5436448841) (lf 141304358887615)) (node (node (lf 7969822190145161576596) (lf 139649252048936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 12839492371139302883356) (lf 3359011)) (node (node (lf 88521290481808) (lf 138555109113976) (lf 88521290481808) (lf 88521290481808)) (lf 140200551866527) (lf 1071984270166769830) (lf 3391829))) (node (node (node (lf 110512261243017) (lf 1089553) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 7969930299079227113608) (lf 17248886993)) (node (node (lf 29139004497941) (lf 11274616849) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 5704818709) (lf 3227907)) (node (node (lf 120409073868947) (lf 119858981978166) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 122610245099727) (lf 3178801)) (node (lf 55528894275619) (lf 6644342851) (lf 15638241449) (lf 3440993))) (node (node (node (lf 1417373) (lf 14362001413) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 7315497035) (lf 3080313)) (node (node (lf 1237015) (lf 15301640209) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 119311441764553) (lf 3326217)) (node (node (lf 12684861589) (lf 117661166649416) (lf 12684861589) (lf 12684861589)) (lf 95509714816837451367415836) (lf 6913040483) (lf 3522871)) (node (lf 8412490009117514285188) (lf 97926090784102505085681668) (lf 15839346858) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (lf 100617059360931) (lf 56630687948871) (lf 139104127590573)) (node (node (lf 1695919) (lf 11274616839) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 14027448519) (lf 140754468831420)) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (lf 101717107875993) (lf 122060489179290) (lf 3227927)) (node (node (lf 12819095703) (lf 125358956118106) (lf 12819095703) (lf 12819095703)) (lf 8523341879) (lf 129757741613220) (lf 3342663))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (lf 1333091880732508168) (lf 1477220814650114056) (lf 16040911055)) (node (node (lf 3422740499) (lf 15301640199) (lf 3422740499) (lf 3422740499)) (lf 16040583343) (lf 941365585509941392) (lf 140754603065534)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (lf 94905178124558541550600218) (lf 6376054863) (lf 3211559)) (node (lf 3422855203) (lf 1144019321196232862) (lf 15638257893) (lf 3539285))) (node (node (node (lf 237585) (lf 11274616837) (lf 237585) (lf 237585)) (lf 1342104577880981547) (lf 8560262142083443753096) (lf 1071986469257216176)) (node (node (lf 83417800140907063963435012) (lf 12214255633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840787) (lf 119311307415701) (lf 3326211)) (node (node (lf 2214830107) (lf 138550679928886) (lf 2214830107) (lf 2214830107)) (lf 8389107771) (lf 140202699612319) (lf 3309873)) (node (lf 55528894341157) (lf 13356277955) (lf 16712016073) (lf 3375461))) (node (node (node (lf 253969) (lf 15301640197) (lf 253969) (lf 253969)) (lf 4094009381) (lf 893005) (lf 140754200363224)) (node (node (lf 47832447000599) (lf 16643981329) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 119311441666201) (lf 3260685)) (node (node (lf 2214846487) (lf 136352864600136) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 6913024035) (lf 3522875)) (node (lf 30239321546787) (lf 125908377182403) (lf 68726792429613) (lf 3162479)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 118211393167559) (lf 1648378493358686254)) (node (node (lf 270353) (lf 12214255623) (lf 270353) (lf 270353)) (lf 4228243495) (lf 14966972619) (lf 2089087)) (node (node (lf 1261025489527685128) (lf 102265856147496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614280873) (lf 745501) (lf 3424537)) (node (node (lf 1318945) (lf 139652607492186) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 61029808365607) (lf 3457353))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (lf 97318121824393) (lf 119310502125765) (lf 140203773452495)) (node (node (lf 1220755) (lf 16643981319) (lf 1220755) (lf 1220755)) (lf 11215841098488869093392) (lf 1745043) (lf 17249067261)) (node (node (lf 10404368998033204142098) (lf 126455917625396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559963) (lf 8523603999) (lf 3408169)) (node (lf 87650737709102135901454371) (lf 4228259873) (lf 16712016103) (lf 3473751))) (node (node (node (lf 630813) (lf 12214255621) (lf 630813) (lf 630813)) (lf 102816082649251) (lf 13893214411) (lf 1007715)) (node (node (lf 99516339626131) (lf 13422362641) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136125476) (lf 188022797295686) (lf 3482023)) (node (node (lf 270365) (lf 117660227125306) (lf 270365) (lf 270365)) (lf 68723570860077) (lf 1004422578034032798) (lf 3473717)) (node (lf 99517145063587) (lf 1630403) (lf 9150634525732254580904) (lf 3506533))) (node (node (node (lf 647175) (lf 16643981317) (lf 647175) (lf 647175)) (lf 11611234469) (lf 14027432133) (lf 1153058409375531192)) (node (node (lf 84022336846697872777953286) (lf 17046683665) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396149973036711958) (lf 136903762026649) (lf 3211535)) (node (node (lf 4228112411) (lf 119860995244116) (lf 4228112411) (lf 4228112411)) (lf 851282596235411612) (lf 59930162274341) (lf 3375425)) (node (lf 56628540153895) (lf 125908377247941) (lf 2072813) (lf 3342703))))) (node (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (lf 88858040197222780681601030) (lf 47833655337027) (lf 16980484301)) (node (node (lf 1433745) (lf 17046741118) (lf 1433745) (lf 1433745)) (lf 12684992677) (lf 5436465223) (lf 8523833403)) (node (node (lf 118209782161559) (lf 102264782405656) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168998) (lf 1117012018962432152) (lf 3424531)) (node (node (lf 10805829787) (lf 139652204838996) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 1603340847750348836) (lf 3522881))) (node (node (node (lf 303109) (lf 3375485) (lf 303109) (lf 303109)) (lf 1384489) (lf 127008023109831) (lf 1958063)) (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (lf 12819243183) (lf 8781650092566125297862) (lf 1720444884832075838)) (node (node (lf 119309428072601) (lf 126455112319016) (lf 119309428072601) (lf 119309428072601)) (lf 1116994424628740248) (lf 1024077) (lf 3195163)) (node (node (lf 270361) (lf 136354877866086) (lf 270361) (lf 270361)) (lf 105015911309471) (lf 1612349146650951718) (lf 3211601))) (node (node (node (lf 79790579942186610048679940) (lf 1106053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118005452542083208) (lf 128107132035269) (lf 17248919785)) (node (node (lf 29138736029715) (lf 17046757502) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 1794195) (lf 3187075)) (node (node (lf 102815008776339) (lf 109963377180726) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 69825364451359) (lf 3195179)) (node (lf 1351717) (lf 175926021586976) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 1286277) (lf 13422862408) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 14698504387) (lf 3080313)) (node (node (lf 117110136348821) (lf 14362484822) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 14564384919) (lf 3211529)) (node (node (lf 12684861595) (lf 138550948364346) (lf 12684861595) (lf 12684861595)) (lf 8389107757) (lf 778273) (lf 3424567)) (node (lf 125906229469349) (lf 55530505183301) (lf 15973843146) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 56630687899719) (lf 15906676909)) (node (node (lf 1695879) (lf 1187975) (lf 1695879) (lf 1695879)) (lf 1433647) (lf 7449731143) (lf 1711436586065690684)) (node (node (lf 7896026205551422750854) (lf 119856968712216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974313) (lf 14967070875) (lf 3277077)) (node (node (lf 10671579287) (lf 136353804124246) (lf 10671579287) (lf 10671579287)) (lf 8523341883) (lf 129757943210180) (lf 3227973))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (lf 10920688686960707141640) (lf 1646665) (lf 17114718415)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 12396576851988690042896) (lf 141304358756543)) (node (node (lf 7969822186296669536392) (lf 100067638165556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94902964506261946789871642) (lf 1826911) (lf 3178789)) (node (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 127558852591782) (lf 3424597))) (node (node (node (lf 6198790635083801870468) (lf 1187973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 25841543503907) (lf 8560226109437932765320) (lf 17248690353)) (node (node (lf 46731190542357) (lf 11275477032) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 186922681532436) (lf 3260675)) (node (node (lf 837756402579759250) (lf 125356540198966) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124085) (lf 140202699612375) (lf 3211569)) (node (lf 29140078370853) (lf 5033746499) (lf 136904835899593) (lf 3490145))) (node (node (node (lf 1679517) (lf 14362386518) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 663629) (lf 3080313)) (node (node (lf 30238247673875) (lf 15302008932) (lf 30238247673875) (lf 30238247673875)) (lf 101167217803412) (lf 136903762043093) (lf 3178765)) (node (node (lf 846764701413228692) (lf 119860189937736) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399665325) (lf 6778806339) (lf 3359035)) (node (lf 8412526040113556504708) (lf 97926681079912863791333380) (lf 15973564586) (lf 3195245)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (lf 127005338427555) (lf 98531217785703672605851654) (lf 1957999)) (node (node (lf 927837191354318982) (lf 11275395112) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 14966989007) (lf 17181941948)) (node (node (lf 10330320810210796666888) (lf 138548666662936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614297257) (lf 745557) (lf 3277079)) (node (node (lf 14966579351) (lf 126458467762266) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 1062977070777794724) (lf 3375433))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (lf 1333091880732491784) (lf 1477224663142154248) (lf 16040911023)) (node (node (lf 10109040946669330530323) (lf 15301927012) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1450033) (lf 1761493) (lf 140754602934462)) (node (node (lf 50031738724379) (lf 117659824472116) (lf 50031738724379) (lf 50031738724379)) (lf 94905178115550791936065562) (lf 8523604055) (lf 3227943)) (node (lf 6644080675) (lf 1144019320927797406) (lf 136904835916005) (lf 3359063))) (node (node (node (lf 368657) (lf 11275378728) (lf 368657) (lf 368657)) (lf 11745468587) (lf 1663051) (lf 1153052362329948336)) (node (node (lf 83418980732527781374738436) (lf 12215001142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 118761551593620) (lf 3350935)) (node (node (lf 1946378261) (lf 139650191573046) (lf 1946378261) (lf 1946378261)) (lf 33539064504365) (lf 140202699579599) (lf 3375413)) (node (lf 88253503491431971867082756) (lf 13624713411) (lf 16712016041) (lf 3391845))) (node (node (node (lf 385041) (lf 15301910628) (lf 385041) (lf 385041)) (lf 7315234853) (lf 14027432139) (lf 140754200363192)) (node (node (lf 30238650327059) (lf 16644186232) (lf 30238650327059) (lf 30238650327059)) (lf 34638307680279) (lf 136903762043033) (lf 3293453)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 13060754226330580041762) (lf 3178813)) (node (lf 56627600613411) (lf 117111747322053) (lf 1639370194458083372) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3195259) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 127007486189767) (lf 1648386740299874350)) (node (node (lf 401425) (lf 12214919222) (lf 401425) (lf 401425)) (lf 7449468967) (lf 16040714443) (lf 69827243663455)) (node (node (lf 1261025489527668744) (lf 116559507521576) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614280857) (lf 8389353557) (lf 3473689)) (node (node (lf 2214846489) (lf 126459138850916) (lf 2214846489) (lf 2214846489)) (lf 69823216705567) (lf 61029808136231) (lf 3490121))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (lf 128104447385737) (lf 128106595147973) (lf 140203773452463)) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 1794263) (lf 17249067257)) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (lf 103916399583387) (lf 52232909938767) (lf 3424553)) (node (lf 11208532131) (lf 1441185969645944864) (lf 15638257865) (lf 3490135))) (node (node (node (lf 9887797121271134814212) (lf 12214902838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452195) (lf 13758980291) (lf 1007667)) (node (node (lf 117110136283283) (lf 13422960712) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136125460) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 4093878293) (lf 119859250413626) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 1144036915530088606) (lf 3506485)) (node (lf 125905424130211) (lf 1663171) (lf 16040960203) (lf 3539301))) (node (node (node (lf 385055) (lf 16644087928) (lf 385055) (lf 385055)) (lf 12684992683) (lf 15906513101) (lf 8523849851)) (node (node (lf 84023517438318590189256710) (lf 17046839422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396146124410372118) (lf 136903761928345) (lf 3244303)) (node (node (lf 6375596059) (lf 125358553464916) (lf 6375596059) (lf 6375596059)) (lf 1135011022429913260) (lf 1603340847750594628) (lf 3408193)) (node (lf 30239724199971) (lf 7822338331541218279556) (lf 1941709) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (lf 88859811084653856798556166) (lf 56629748359235) (lf 16980484269)) (node (node (lf 1695889) (lf 139271) (lf 1695889) (lf 1695889)) (lf 15906218149) (lf 6376005711) (lf 8255135803)) (node (node (lf 118209782145171) (lf 109961363914776) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168982) (lf 1794139) (lf 3178773)) (node (node (lf 10805829783) (lf 119861129461846) (lf 10805829783) (lf 10805829783)) (lf 4228341815) (lf 130307766132933) (lf 3547567))) (node (node (node (lf 565253) (lf 3391869) (lf 565253) (lf 565253)) (lf 26940786663461) (lf 7896134315035445444742) (lf 17114718439)) (node (node (lf 1712273) (lf 14227767303) (lf 1712273) (lf 1712273)) (lf 16040468655) (lf 1712209) (lf 1720444884831944766)) (node (node (lf 6789122479188201341064) (lf 136350717116456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424628641944) (lf 1024029) (lf 3244315)) (node (node (lf 88521357631641) (lf 138553901154406) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866551) (lf 130857454854342) (lf 3342673))) (node (node (node (lf 79791760533807327459983364) (lf 139269) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123400) (lf 128107668906181) (lf 15906709713)) (node (node (lf 46730922074131) (lf 10200743953) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 981902380739608722) (lf 3195139)) (node (node (lf 120407194820755) (lf 116560447045686) (lf 120407194820755) (lf 120407194820755)) (lf 103366643761306) (lf 69825364418639) (lf 3260715)) (node (lf 29139809902627) (lf 175925887369248) (lf 16712016101) (lf 3375457))) (node (node (node (lf 1417349) (lf 14227767301) (lf 1417349) (lf 1417349)) (lf 3288703019) (lf 981897982156300482) (lf 3080313)) (node (node (lf 7822122132367603810436) (lf 14630469649) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846777897163456660) (lf 122609976533143) (lf 3227913)) (node (node (lf 10805813397) (lf 139650460008506) (lf 10805813397) (lf 10805813397)) (lf 8389107741) (lf 663585) (lf 3473719)) (node (lf 125906229502117) (lf 55531042054213) (lf 15973843114) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 47834057990211) (lf 16980484301)) (node (node (lf 1433759) (lf 10200743943) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 7449862223) (lf 141304224653501)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 122610245001371) (lf 3162391)) (node (node (lf 12819095707) (lf 138552827412566) (lf 12819095707) (lf 12819095707)) (lf 4228309039) (lf 129757943210148) (lf 3342661))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (lf 1333091880732508196) (lf 40136939708425) (lf 17114718383)) (node (node (lf 3422724115) (lf 14630469639) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 14027448521) (lf 140203773386943)) (node (node (lf 7969822190145161576584) (lf 102266661453876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178124558541550665770) (lf 6376087639) (lf 3227941)) (node (node (lf 2617548835) (lf 139654889193596) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 1071984270166769830) (lf 3473749))) (node (node (node (lf 7379382255801213173892) (lf 10200743941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438747504683) (lf 8560262138234951729288) (lf 1153052362330144976)) (node (node (lf 46732801155093) (lf 12080021521) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 14564368533) (lf 3285391)) (node (node (lf 981871590655615122) (lf 126456051843126) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124077) (lf 122610245099679) (lf 3244337)) (node (lf 55528357437477) (lf 6644359235) (lf 136904835899561) (lf 3514795))) (node (node (node (lf 1679533) (lf 14630469637) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 630853) (lf 141303956054201)) (node (node (lf 47830433718291) (lf 15435874321) (lf 47830433718291) (lf 47830433718291)) (lf 103366241058964) (lf 119311441764505) (lf 3195149)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 6778806307) (lf 3391803)) (node (lf 8412526040113757855876) (lf 117111478853827) (lf 1941613) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 98531217821735768159698950) (lf 69826438291535)) (node (node (lf 1187857) (lf 12080021511) (lf 1187857) (lf 1187857)) (lf 4228243499) (lf 16040730831) (lf 16980476092)) (node (node (lf 1261025489527685140) (lf 139648178307096) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614297241) (lf 745549) (lf 3375385)) (node (node (lf 14966841503) (lf 136354072559706) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 1892455) (lf 3408201))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 1477224663142137864) (lf 17114718415)) (node (node (lf 10134659219) (lf 15435874311) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 1794261) (lf 140203706269886)) (node (node (lf 50031738707987) (lf 119858847760436) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124557991190806554) (lf 6376054815) (lf 3309863)) (node (lf 2886000675) (lf 4228358193) (lf 128108608659657) (lf 3408215))) (node (node (node (lf 630801) (lf 12080021509) (lf 630801) (lf 630801)) (lf 11611234467) (lf 1486230763086635074) (lf 1153052362061512880)) (node (node (lf 83418980840616371454885892) (lf 12482723857) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 29140480991253) (lf 1761367) (lf 3416479)) (node (node (lf 237595) (lf 109963645616186) (lf 237595) (lf 237595)) (lf 33539064504349) (lf 140202699579551) (lf 3391797)) (node (lf 88255274378863047984037892) (lf 1614019) (lf 15638012073) (lf 3424613))) (node (node (node (lf 647185) (lf 15435874309) (lf 647185) (lf 647185)) (lf 7315365933) (lf 13758980293) (lf 140754200232120)) (node (node (lf 47832446984211) (lf 16912449553) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 136903762026697) (lf 3326221)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 1876069) (lf 3277117)) (node (lf 30239724216359) (lf 125907840344261) (lf 1639378441399271468) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 8486322021408760414342) (lf 127008023060679) (lf 1958119)) (node (node (lf 663569) (lf 12482723847) (lf 663569) (lf 663569)) (lf 7449600047) (lf 14966972615) (lf 69827243663423)) (node (node (lf 119307817394327) (lf 117659019165736) (lf 119307817394327) (lf 119307817394327)) (lf 136901614182553) (lf 696397) (lf 3490073)) (node (node (lf 270367) (lf 136354743648356) (lf 270367) (lf 270367)) (lf 69823216672815) (lf 1612349146651181126) (lf 3195211))) (node (node (node (lf 1368199) (lf 57349) (lf 1368199) (lf 1368199)) (lf 128105521225897) (lf 119311039013063) (lf 17248936173)) (node (node (lf 1237139) (lf 16912449543) (lf 1237139) (lf 1237139)) (lf 11879686313) (lf 1761475) (lf 17249050873)) (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 69825364451415) (lf 3457321)) (node (lf 11476967587) (lf 175926021685296) (lf 15638257833) (lf 3539287))) (node (node (node (lf 1286289) (lf 12482723845) (lf 1286289) (lf 1286289)) (lf 12550791339) (lf 14698520779) (lf 811059)) (node (node (lf 99516339658901) (lf 14227767313) (lf 99516339658901) (lf 99516339658901)) (lf 1387137825643986964) (lf 188022797295638) (lf 3547567)) (node (node (lf 237589) (lf 125356808634426) (lf 237589) (lf 237589)) (lf 4094074925) (lf 1144036915530023070) (lf 3522869)) (node (lf 125906229436579) (lf 1613893) (lf 16040960171) (lf 3359079))) (node (node (node (lf 647215) (lf 16912449541) (lf 647215) (lf 647215)) (lf 15906218155) (lf 15906480325) (lf 8389615707)) (node (node (lf 84023517546408279781031942) (lf 92369177608216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036613654) (lf 1117012018962530504) (lf 3260687)) (node (node (lf 4228112407) (lf 126458065109076) (lf 4228112407) (lf 4228112407)) (lf 1135011022429913244) (lf 1603340847750594596) (lf 3440961)) (node (lf 56628003266595) (lf 8412670170696942895236) (lf 1941677) (lf 3359091))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707747) (lf 47834058006599) (lf 16980484325)) (node (node (lf 1302663) (lf 1187847) (lf 1302663) (lf 1302663)) (lf 15906349229) (lf 7449747535) (lf 13946306041455445753914)) (node (node (lf 118209782210711) (lf 116558433779736) (lf 118209782210711) (lf 118209782210711)) (lf 101167352037526) (lf 12765696389844702937114) (lf 3195157)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 4228341807) (lf 130307766132901) (lf 3490115))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (lf 26940786663433) (lf 8486466154191170060422) (lf 16040911055)) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 5436465225) (lf 1720444884026638398)) (node (node (lf 7969714099905612644488) (lf 138549740404776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116994424494424216) (lf 8389304349) (lf 3277083)) (node (node (lf 88521290514576) (lf 139653412798566) (lf 88521290514576) (lf 88521290514576)) (lf 140200551866543) (lf 130857454854310) (lf 3375445))) (node (node (node (lf 79791760605864921497911300) (lf 1187845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 128106595131529) (lf 17248919761)) (node (node (lf 46732801122323) (lf 10201735192) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 1744981) (lf 3219847)) (node (node (lf 120409073901723) (lf 117659958689846) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 69825364418591) (lf 3309867)) (node (lf 55528088969251) (lf 4765294659) (lf 15638241481) (lf 3408225))) (node (node (node (lf 1679493) (lf 14228168788) (lf 1679493) (lf 1679493)) (lf 4094009387) (lf 1679437) (lf 3080313)) (node (node (lf 7822230220957683957892) (lf 14630920282) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366442524836) (lf 999917878962077846) (lf 3260681)) (node (node (lf 12684894365) (lf 116561655005256) (lf 12684894365) (lf 12684894365)) (lf 68723570810925) (lf 193520355377184) (lf 3506487)) (node (lf 6641602578041397330052) (lf 55531042086981) (lf 130857723052202) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 56630687883331) (lf 139104127590605)) (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 14027448523) (lf 17181941996)) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297269) (lf 14698504347) (lf 3211543)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 4228309023) (lf 127558718357668) (lf 3227975))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 1333088032240467976) (lf 1477224663142154308) (lf 17114718439)) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 14027432137) (lf 140754603065566)) (node (node (lf 7969822190145161560200) (lf 109963242962996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124558541550665754) (lf 8523604059) (lf 3309861)) (node (lf 2885984291) (lf 860289795624386718) (lf 130857387475110) (lf 3490133))) (node (node (node (lf 7379454313395251101828) (lf 10201636888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1342097980676988962) (lf 8560262142083443769480) (lf 1153052362330144944)) (node (node (lf 46732801187861) (lf 12080783412) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 14295802005) (lf 3293443)) (node (node (lf 1286173) (lf 136351656640566) (lf 1286173) (lf 1286173)) (lf 4094124061) (lf 140202699612367) (lf 3260721)) (node (lf 55528894308389) (lf 11880144576919061954627) (lf 128108474212521) (lf 3309923))) (node (node (node (lf 918828892453732484) (lf 14630821978) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 7315497029) (lf 136904835801273)) (node (node (lf 47830836387863) (lf 15436226662) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 136903762043081) (lf 3244301)) (node (node (lf 2214846491) (lf 126457259802696) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 6913024067) (lf 3440955)) (node (lf 1368103) (lf 125907571876035) (lf 68726792429645) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3162491) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 127007083520195) (lf 69826438291503)) (node (node (lf 139273) (lf 12080701492) (lf 139273) (lf 139273)) (lf 7449468971) (lf 13893198023) (lf 140754468831420)) (node (node (lf 1261021641035644936) (lf 98967321215016) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973658265) (lf 1024091) (lf 3408153)) (node (node (lf 8191210140627843104918) (lf 138553095848026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705591) (lf 61029808365639) (lf 3424585))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 114912455614661) (lf 17114718383)) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 1745091) (lf 141304359002361)) (node (node (lf 10404224882845128286226) (lf 125356405981236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559979) (lf 8523604047) (lf 3375401)) (node (lf 6644129827) (lf 4228358177) (lf 128108608659625) (lf 3424599))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 12550774955) (lf 1486237360290627659) (lf 1153051262549885104)) (node (node (lf 83418980840616371656237060) (lf 12483436602) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 33538661720085) (lf 52232641372183) (lf 3449251)) (node (node (lf 2214830101) (lf 116560715481146) (lf 2214830101) (lf 2214830101)) (lf 68723570860085) (lf 1144036915530088654) (lf 3424565)) (node (lf 88255274414894044026257412) (lf 13624729795) (lf 136904835670185) (lf 3457381))) (node (node (node (lf 385031) (lf 15436128358) (lf 385031) (lf 385031)) (lf 11879686315) (lf 15906480331) (lf 136904768684216)) (node (node (lf 47832447049751) (lf 16912621692) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036711974) (lf 119311307448473) (lf 3162383)) (node (node (lf 2080595991) (lf 117661971955796) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 59930162520101) (lf 3350935)) (node (lf 56628003282983) (lf 125908377215173) (lf 1941733) (lf 3309935)))) (node (node (node (node (lf 73733) (lf 3309947) (lf 73733) (lf 73733)) (lf 8486322024707362447494) (lf 127007486173379) (lf 2089199)) (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 16040714439) (lf 69826438225983)) (node (node (lf 119309428007063) (lf 119858042454056) (lf 119309428007063) (lf 119309428007063)) (lf 833265998702641304) (lf 1024085) (lf 3522841)) (node (node (lf 2214830105) (lf 138553766936676) (lf 2214830105) (lf 2214830105)) (lf 69823216672799) (lf 1612349146651181094) (lf 3342667))) (node (node (node (lf 1630343) (lf 1105925) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 128107668906183) (lf 17248936169)) (node (node (lf 1269907) (lf 16912539772) (lf 1269907) (lf 1269907)) (lf 797232803100295312) (lf 1761427) (lf 141304291885304)) (node (node (lf 102814874558611) (lf 139650057355316) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637226) (lf 52232909938719) (lf 3522857)) (node (lf 11476983971) (lf 175926021685280) (lf 136904835915977) (lf 3391835))) (node (node (node (lf 1417361) (lf 12483338298) (lf 1417361) (lf 1417361)) (lf 12550758563) (lf 13893198019) (lf 203417839222834)) (node (node (lf 117108525703317) (lf 14228267092) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136010772) (lf 188022327394326) (lf 3383707)) (node (node (lf 499741) (lf 126456320278586) (lf 499741) (lf 499741)) (lf 4094074909) (lf 1144036915261587614) (lf 3359031)) (node (lf 99517413531813) (lf 55530236715075) (lf 15906463915) (lf 3408231))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 1062963875027697860) (lf 8389615675)) (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 977398781112287384) (lf 3293455)) (node (node (lf 6375596055) (lf 136353669906516) (lf 6375596055) (lf 6375596055)) (lf 1135011022429847708) (lf 1603336999258325028) (lf 3473729)) (node (lf 56628540137507) (lf 8412670172895966150788) (lf 16980484325) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147c57a4af78d7a2bda57cc6df105e2b3a57bc87d0a2e2bce25a886c95df14cc5664ae9860e216251aca2f10ba28d41824acd87221a9254dc533159e2a0e50f84d88f6f203c3db47b390621eca4f1ca9b046e213418d80e913c619cc33a84f910ca2a143d487ad0daa1b645778a8310b1278e4f186bb1101278e54d89e301d22b34567882f0dbe1f4456f49e3846e213418d89e311021adc43e867709f22ba24f1c237109a0c6c0748acd0cee13e44328a8513c62b3a549ca93045d2b361c1839114fa216254dc869046e213418d84f30cee03a454d8859143a07bc5664aed8fba1f42566c023003e174c566885095bf16e42e28af09537174c4288023003e2a6c566c5b90b8a08bc43a8acd10e1297e32d865900460084341867b10ba21f452f802500460dbc333880b0daa1f4c34a85818bda17fc2c0887095a717e43474ac388161672545c02300420b0452a471d83c61724243c5f70b19121624284868e0307e45364237846e21e4010801f0cce204c36d871d15cd1b4e03f86d30e0108de0748adf01e208dc42c8a8b10aa196c0118021003e2b0a545ca8b0042007c5768a838e7a1e645414a8b8cb6008c010801f15162154561c2dd15e61d52545ca7d15162bd238dc357065d08de0748adf01e2216411b81a30042007c08d871b0db21cf43cc8a8310aa2b0c5698361158508de42c82370cda068c00f802102361c6436b877d0e2a1b7c417830507060efc56788810d6e0e9443e835110b908de0d1801f0042046c38d86d90e7a1c6436b877d10b208dc42a8ac306c22bd635e887c846f008c00f8a7d143a0c3c1c181ef0cee0efc1a4822f05ce08dc4284af38daa1c5c5734af190ea2b744384a238daa288a577c7390046007c54d822f0ba62142569c34915a52bb636c871b15cd2ba628f886495bf21a45748adf10c92bae187867695bf144c56f4ae9896621a2573c1a302352b961b78694959b2b3456e4ae38c1201ba39fc6dd0e7d2b8630a86a08e77203c39d4adf897621b256ec025004628fa56dc3f70b152b662b4859c95af15a42d04ad5950a2192543c20f0b4d2a0e0128023003e287418781ef0ce62a1c1178a8310c12b4e349887c95a30e941a04acf8a661a92566caad0e712b2e2a98ac98c721aba563c41d0b49294e1078a52958b29243e24ac38046008400f811b05be2b06558871694c71ac453186b2957f0ab404949e393c620ba55ec5b90ce12aee187867495732ac43bd4ab78e3a2ad636d88130ccd2ace29b8567090f121c3504a878046007c2eb8a869563209c3aa4aaf94b21a82556c8270fa52aae333811b10262aa63e6871c954f2a743324aa58ba219c2551c75f10621de2550c6d710191c8640c8720953f0d241df4a9d901a203c3be4a9b8b72174c43a81f910a12a662eb8a4e952f1a9424686a2952b0efc1a486928df301fc09c86f90e4720743914a9383f216e443a46c780fe1be436387230a5e04e2546ca8d0ea52a462998a4b8cce292c3524a8f89b2122c3504a8d8dbe20bc3524a8b8cfe19ec42e83a511012a261b78340950f08bc4284a85804a00842654a8388622144205820f10e92a0631a86ae94ff132c4324a7d861e0c1253dc759045e29e636c873c94ef197c3a988310ff91846308806e94eb18943584a73904e2092538c4eb0ced29be29786a494db008c00f8a6b944e08ba51eca3d0e7928ce519875e94d31d1416c4a678c3e1aba3aec6dd0eb929961b9869494c71554316809294c3132c52eca5d0f51297e52a885494bb1b5452dc80b0ccd2966525866694af1a944404a558cd2202c413875505b9294e185830694a3209c3d44a4f863219da526c9ed0eb1292e4048a49906220ba522c5691489291e3ee8808948b00940118a438afe29064fd86688d9b1b3409c4a3f8ad215fa51ec7fb10211d063618741049d1cce403873294770d2c1964a398c3a169a51bc32d0ed71b7c3b54a35908e20fc1d183a1012528ce36f8a31901219a2517c2c3145b008c01082dc944f289c39e4a2b8b6619c23cdc6db0f3528a63cc8a278db220443344a258bfe1a42511c7a90995288620884d9091a167250fc7b7101e20d23c7c8070f1d27e620584308a7714ec20884d88e8b19a44fc87548d9b1c9c3668745049d28761878306943710742df85aa94331fd43a24a1785860d5c16c4a158ea61f7641887dc94270f942bf4a118ad215f2507c58f0b1a11f4305806e941b163c2c6847d07f5281e24f8a069417097c2f54a098c3a17aa503c2b10125281635d86ae940711dc3474a0187520e9c04949ff8c5627f635c86ae93f71f4c4fcc827101527de07b80f5138127d63b289f38ff61f8a4f8c1c30b2127be1d485550d6927b636c87d693d703c417c49e983f20bda4f3c6d50eaa0b6a4f2c61f0d61278e36f87a693c316442c585cd03cd277e36f87b309b1273600381d1139927761b9860493b717942f5828708ee01ba4ecc2ad0381275e0f781c30381275637c86ed80b61b1c37649d38d86031c360c6c1000d274623185e8939f001c4e6c05b0d82206437549cb85ee272640489c790621d7a302c6050c0601ba4e2c3970d45270e1b0868a938307fc10089bf800e01fc362881d0df126f637c807e93771b5c41449b98ffa20c440449b787a6178a4dac4bd097e006a4d9c2090b5526c625b84b901c2006c4d7c1d905d5) (ReplayFast.packedGroup 6 0x277a599c7bb0f9a1d9a598c7b5104e1ffa597c1cf05bd2cb633484dd16571ecc40446db8f7603c41c282c90db61d9c17c40bf8102017405f814c965303c426e4b278102222c05e8108956b2ad43dd4b2196420b6a592c0a50146187c591c5f90ca51d56051809f06261d52590c7b30ea52c7e1a48694963b0c643394b1b948215f24dcc65f137219a258cc2150b5d1a4635c8690962f0e2c58ac1a3077d1e0e35c868e8dbb1b743c14b138a661a82588c1a3022926ee4dd87d4961f0c3c1734b0d8146027c18982469617167c4774b0985ee08941de4b0587be100c2184aff81e22bd61c282f895d317b434a4a9f83f21682545c5b90d7a19ca3afc75f10621c5253fc39105f9297e1c1830894bb001c39886c5903a1b1252bc1a3078927564ea807e946b100426f4a0381e2137a4fcc27104d60f12430c0c905b5216606684ca905f0d2c1df47f785860d2c16c47d78dd6016a3e9c3e50af51b0e16386c18d861b023d4c40b09b11e6603f86190dfe1f0c3fb437d87a611d41ff437b86fa01a41bd475b8ad218744d14755841e091239ec47b08f2162a39cca0308c91c062118a568dbf18a432a46d98082046a36bc98f09d6260a36ac41b0b4916063d488510e72007c011866910221b6439e822f03de03a42c08ae90f521d5439c885110c22bfc4348023003e19a440886d90e7a00943cc8431080227e443a822f03de202436f882f0fae16ba2c0c7390dae1ea4428875510c22bfc434858110aa008c00f866910221b6439e8233004a1e642188401086a12944fc8875056608bc0f7880b0daa1f4c40486df105e08dc426830d10b21f5c2d686530e022a7a3aac7390dae1d6c42a8581804a008c010866710161b543aa87d305be0b741a483610cba21f42c08690901b18742d2475b8f52214439c8237109a03a4423883f101a28d443a8a5d10ca13dc07081290cd2202436f882f0b761d6c31486270fae024c42c8a45830e0c1251ac739046e213441f801d148a2974438886501c212e425b82eb03ba006a4dac5bb0b4d203639c87a910a208dc4268023003e0c3442c86691012204436f86d9105e1cf411781f910ea16ec3ad87d78c4a1f5c52f88808f531ce440688551516216411b884d06221ea24d8c20f060d1ea651a88610e7226c44348b050f5221d24d8c80d10aa1ce453f80e9151626d442c480d901a29fc11b884d107e00744d84a7f8e7208dc4268317161528d639c8237109a28d427b8af4946b08dc426804901d229fc42a8b09025a04ac0b28739108e069c545808f0cce216440a875d14692c2639c823716122132585c85516130c44583ca8b10b12bce3408acc953f17b42c1887094ff08dc4268a7f09ee203253fc237109a03a402483170256038440649b5907e00744da8a6d840e0c1a514c7fb0f311ea651489f88daf1ce401180210dae21543d4865b14a91ea639c87a915e9295e31385a48f531ea439c86d710aa2a2c42c80e9096621a4333880910161b7c36a882f0eaa28bc42e830507060e945678880946b03a451a47a98e721b5c42a8a8b10b208dc426802300420c4442884b310d2199c40586d50eaa0b7c1b0887d0d722204299873901d2008c010801f0cca202440588110dbe1b5436c882f0eaa1cf416e8a2f045e0b0442e81ef10b20c241c183a514ad1b5e36b873914be220401280210e72199c40586d50f52132c43286b910fa19f457947018046007c186831710b2214411781f90b6221d236bc6d70e7208dc4268025003e1c04335880b10221b5436c87a90f3229fc542886509ee21844fc843110ea100431f85bd10a229b4549c1ef0b5d29fe54f87018e722bd436b8237109a03a4423883f003a0384380812b09a6111c54947018e72199440886d90f3208dc4268025003e0c3418b885910a21c04536887503de18fc2dd8861086210042d746d78dae29fc39c8237109a20fc00e8a9f0cce202440588110dbe1b5436c882f0f521e64542886501c213dc43089f910ea2c1442c84b9096e0bac00d8aef0376220431285a6960b1ce4074830703de083c53688509607169c1c281ef05ed2c061cb8ace93f3009400f89f8953f08dc426886909da2036406886493c70a4c1e1480d94ba1ce236bca7f0e7208dc42680e913c6216418283830cce202c40686d50dae1ea43be8a8510ca038409482e903322a7a57fc73909662bd64328a5d94ba2a124f1ca7f0e7208dc42680e9108e20fc00e866710161b543d48a8510ca038409589e3152726c402749e394fe08dc42680e90e72199c40586d50f52202436f882f150a2194070812b0092214438089e310e929fe39c8237109a0c5c428830d10b21c04333887510121b7c41789e38eb61f5e309862511020e44351475b94da07bc2d3473993c621e411b884d15ea196c01180210eb61f5c3d7885505ba1d5436a86750e720c5418e8859152621423d7c31b0ce91d6e32d80250046008457b885505ba1d6c36d86710f5e29fa57bc31b0ce529fe27c8a7e95eb21e44f186bb110219ec57a4aed83de0c1a56fca4910452b5657685a093c721e457b8237109a278c42a8aff0ce619d43ebcad50f5a1b643eb8ade95ff008c0108315063a216442882c105ba1d543ad86d50db61ce43d78a930ce22b5627c8ad495fb187c5024a938046007c5494af795ee21e257dc6d50eaa285a57bcaf710ca)) (q (ReplayFast.packedGroup 6 0x1b9a364c8070d911cb6403872c8e23201c3884709900e1c22372c8070dc91a1e40e86868f9b20743f5479d903a1e723a1c81d0e851c1e40e87068f0f20643c3470d90321c3237ec80f0df902ce40780b28f7f209c3ff4785904e1efa3b6c8270ed91bd641886f4837320c40dc47718f0a1dc238fc7850e3d0f3e3e683ce8f771f343dd468790361a1a3c3c8170d0d1ca641086868e07207c343465f900a197a37fc8030cbd1bf6400865e8deb1ff432f45738f9e15ca1e7c787079d06e639481b881671c0c059407f8dfe01fa378c6fd00fd016e37a805a8ddf1bbc02d46d18de2016a003c6d1000d1b3e36780068d971b2c00346c98d92001a4e0c03513812eee01f8bba971b15a45c643ed89ea0fb2580c683160119e618e8678977300fc5dc4bdd863a2f7207dc03301f50ae604d82b881a7008406940d5804203524e2c6831389075e01181d683a7008c0e941d58046075207ec03301f903e601980f8840b00d41024203806a080a20ac0370829104e01b841287d700941f543e9804a0fa2022c01f0089010e00f804281af008406b44ab813a12aa023c01f008d034601080d0982719ec4e14c118cf61a8a23dc0a508f51d562e08754885300fc2144425807e1092213c03f084d0ff601683fc809f00e402744b1814a12c2072c02901c9039e01480e6857f028c15f41a9814206a2025c0390095013601c804c940f00fc50341098076042210fc03d043d086601e8218821700ec08543fb805a0fea0f6c02b03d9069e05081a6843b00f410e4221807a088210dc03d04350ffe01683fe83d700ac0f541e9805607a20f3c02b03cd0df6016837c946b0bf40f78a350b59303e0368380981b11842f144958c9e125432b4c0b88c218c42f14c0988c2128a562cac50acd20964128666980f20543334c0585b21d5e4078756980718042f184750b152096412880a9803063c1a04bff8bf617f40374bfd84ae0cfa37bc6f700fd2fee252856697f3166c17b4bf7853a0a6c17b4bf5873e2fce29c86a497e3057416d46f380b61f0c3794bef8a7a13625f6c67b0d152fae2b4897a8d8b1b14003478b900e1e2a5f4c291051e0bda5f3c25d067d19e62eb84fb0cf12f96024812497c706fc19f4be18c262f7e20085a497bb012427d812c97b7287c5944825904e20943454bd989f619da5ebc62f0d692e562978b9497ab097c19f4bd38a961ad25e8c71502312f3e0a38196979b17343394bcb8bae19da5e4c3f50b152f1e1a3833f02c6276a5e2c5ff0bc92b8e3058ae2978718bc4be4bc18afa160c2b583e8977f083c1814bbd85920e5c1974b5b842a0c223fdc663165613823f1c5470d491f863f087e3101e1fec41a876516b61a8a5ddc4250922127c3284bb98746281a5dbc65b14d12ece2988567090613625d7c06b00da0de25d6c19507612e363328a470b41298e17582e702d20392506ca0d005a163a23dc47b096128065008a63007600f40438089112e28745928b8d0bf21a42592c6bb13c92c8e1648b1d870a0bda552c5d31639298e5d98b250d76298c5db82a30c5a1aec5928bb3154a2eb45d78b228fff1ffc32f4bb7964a2ecc049855515f92b060ed858c940312ec5004abf807a2afa500cbb3164a1aec2fc861f0d221ac456083371402179c0098738976b18b41d386b09767154c4ff4aa589de2a92560c349164a1aec35786b10aa615545d986730ce213ac27984ef15820c4c1d782a3175b193c32a860d09612b06169831f05e20eac5d680930586228c44988a7111e01040d180cd02362b0416d4bb38d762c9435886af0aa615541a485b90b8a17442e98baf17660bc41d58bad01260b0c45b88a31166224c2b48b370966229a5d9c3af05462c8a5d8c2c3058225025d7c6450d1d2c9635d8b24975b227c4a0809317570eb42aa86b2949b073c5268b4a975322ec04946f790321bda526ca4d05b12cc64ca84f512d51fc632f8b3109b11bae02d86190dd620643f84ba783960d7416282d8974b01fc07c86fd0fea1c4a5d1c2c305b12e861d28308973f1adc3574b9d8d7619c21f6c5d107d92c4e33d8b1296cf029404f840108162d9a3d5c80f0f551f5640787d48e33203c38c4b9b973620da5a4c56916911e5e40787968ed31e143b44b9b93e616725ccc6130bc92e5e35c8b6e972b1a045574b9388162e4626c859d171f27cc3dc43ed814a027c4458085089e11441f68428971b0dbc1d74b6d814a028c5b64b8b824e231a5c4c0a5014617b430e8650970f08242d34b8587060c0a5c1c5b30b4d2e060428061003206f423285e896ff171c56d4b7d8c0e029405186bd0b8a195a5bdc1e30b6e163a5bcc38b0d452dde0788b2907222ccc17c4b7596861692262c015003213124fbc2f913ee0bda37dc6fb00fd2dce20584de96e316c42c54b6f8c5e1aba5b6c61316452dae30e8b4496d31ae45334455879611523e5c7cd0f952d9e22488da96cb097c1a34b638142027c18d84f916b12d8620080e909c12d7e1d286b096bb1ecc3e24b5b8cb60bda5acc0e1025d2d5e35f865296ab0b0416c4b5387061ac25a8c32505d52d3e35c8b24969b0c8407083249697073c5084b49839e15fa5a3c4f30f5d2d1605280a30d7a16e432a4b438c261a825a0c5ed0af52cfe06682dc967b20d43b1c80f0ec52cee41a8b39901e1f8259bc1cf05b229345094b358802) (ReplayFast.packedGroup 6 0x31ba3b8c771107506be44781af18a12f0e2ff8590835f223c0d78c6b19622f0c625852f12f2265c62b8cb498ef148428e86ec86a70b0c1a94c578cc231da5e1cc4918d632cc5e1852f12f2315c65a4cb989e617143384c57839e14bc47288ad10da158c62b838b0ef620ba659ccb312fe32de2898994996720d4659852f12f232dc4c885c50e3219c427984ef121625ac06685630db132de41a8757109532ce6598a8d196b324c4c84cb390761b74419876d106a1d5c161838b06960cbc5d183bf065a0ef45168133038a072c04c82b5049e1d1c28a86f29963247c289891a995f14bc62547ef8bea016c3f74415878e1052656c4eb0ce132ae47688b513a932a60208ca783460462652c1f703e626fa651c58f0b160a140f34ca18e7a12c264fc10306090d4e1a98c9d83960b62447c4b3035f223c0d78c93189326042898996966b199c59a880896130b0c1948315129231241c5834b106a20ec3ab87630dba2c245d14c9b8432326600c81bb141906be4478c6b035e324c49e898d135a171433884f907160d2c4898c97959e2c5464ac6dd1075324e2ff868e992320d4419883b0eae1db436e8c8f85b60cbc58a83bf02a202ac0b7813901a61c243924c65872e0be257cc49f08491b3e2d985a4835f223c6218c6b035e26a462589ac835f31ac0d7893f12762be449941af8aea310c63582c3035e26ac44088c11252263c333880b10122ac43df87b309b213741e6834b0fee0b6c0e181c501521b3c2b985ff081616441fb8974835f310c63581af189624920d7cc4318d62f0c41a8aa118b220ec36e8c650eda2ac416184c707160d2c58a82db065e0cb45d183bd026604d40d781cb191b0ad463cc0d30e821c125e1cc6b1841243624884b0911f310c2ab8c6b06522f0c63c8921126e26841618c4b133a308441a883b0eae1d8c36e838b06962c545d183bd121a089427c82f7111e19d263ccc4318d631e2645c39b07322752644c74510952be6333838b15f22022643c0d30d961c2a642c5b90ce531e6569893d18f2249a641cad31279320609a89ce98ff1efc6324c7d81a60b6a63dc7090ddd31e654689ac98db11c43eb4c69870a254a62ec4f518a716fc3384c4f813a02642b34bc3989e314c5e186851322247c49a81cf15fa26541a58bb691cf239c009800f00221faa5e1cc5d18d231b4498897f0586199c40587bf17861aba636cc6d0a2631de43688ad11ca247c4ca81cf0cce315c4054c5d98ba31a6634897a98bb31dc48d893113020b0c5cf8c5d178715a45e14c778a26247c49a899705862e7c62e85690c5e264a63ac2c30f7d31663338994989f31646294137989e04da639c6c90e4931c618a867298b331ac62c8c6f926231b6289893498d71a0c342899898b3310c62c898312f62a3448d4c5998b231a6289899098cf1c4437d4c598a263162632c8331841318e60e8c618f7e20ca62fc2c318bb197c3ae884a98b7001c3c84c5998862664546891e98af0b0c55887bf05ba2e8c2b5856d019e031c1a986c10a3a1f5a62ac9350a5a24ca629c9570a26256a628c9830a262662546c38b151a212a627c72313793136559851d13a9312e333880914923082624cc47183d212e1a5884a988f1a0c340895a988b1a0c60f4c43988614bc29989849887263c296899898830b2417b4c3f8a2e265261ec493093a113a61dc38518730d441de4c3784be2f1a61ac18f029930ce28b899898632b8c0378c2f87f21642616c2130b5d30ae12f8bff0bc930a65ff85e2984f024424c85eb04fa0982612c5bb0b49308e24e8428983f307c610c38b0d49307e5668940983b0e5c3524c1b811a157a2adc02b00520baa2abc55b011e155a60cc08b010e157a60bc63f0c86178a60ac67f0cf62592461c193021122fe32d84dd16660bea45dc1930215013e04f804e916f145c4c848b3921603c44a44821915620843458357115f145c49a48ab8cfa19fc4ad48a784ee1792094c0e10251228e28b87ea91170054445489f807e00f42d7489b8ad21efa44bc5e50b22209e0de88269127073c50b488f92960c54486488b81b6222617582e9050607a243fc4f510df16fc33b484b8586210e0e782d8907f13d4418c5cb0ced09f62f1827d0bd5209e13c81e69043145c4ad481f839a284200dc86b00352076433881c9037216c40d481990fe206240bc87b102d203e441880e900f218c403480590ae2012401c84f1005200643b88008fff21cc3ff47fd90a61ff23fac85f0fe91fae43787ea8127212c04947cf90961f3a3e1c8490f8500e60138038805f21040174777803a1dda027c027009d012e013804a809b009c0264045812e0112021c0970085011e04b8046808b00c402240438062010a023c031008d024e42180928027004c04940118022024a007c00f0125006e455801a903b229c00d481b9136006a40cc8bf0035205e45d801a901f230c00d48079146006a402c8970035200e447801a900322dc00d47ff9166006a3fec89300351fd644f801a8fd722bc00d47cf9116006a3e1c88900350226044801a810f021c00d403f807e006a01ec03d003500e601c801a805f00bc00d4777907e006a045c08b003500ee01d801a80b71ddc02d40078eee001a374c7770dd101fe3e1807e8d9f1f0c36746f18fea1bc2368c7f50da11b2e3fa86ca8e9f1fd43a746e78fea))) (q (q (ReplayFast.packedGroup 6 0x1c3c4de8bb301f933ce05480fa991f06dc1274c8d8eae0b6a418c4fb106100060008c8d0716147c3418517191e2b3c6284ccf8b1a16442e583fa98a331444bc4cb78a3e2372646c001191a2e6e25984b51885102630a840917362b82646c4c70d060e2c28b8d128e831fb42f941358f661e4a000c13500f6000435e8926826b000403d81350d7a26043a0852f0a6633cc4cb474187160d2c43e88f50d060b0c3528835106620ec3ab876d0dba0d4c6648ba3065a0ef40e282b50e8121be27d886e826b1a0c16184c7096a32dc4cb852f07160d2c3528835106620ec3ab876d0dba2e8c16d8353065a0cbc69683bd038a04cc09a8c8c90c321841a986ec996f01ec35e800098f31a2435f41518bee162a03ec8270bd1000603e800114b225fc65b800100fa2964492897f0d06333a03ec0011a4e34a449289951a5e1a0c47888b9098e20ec36e88330eda20d43ab82c306a60e2c1a58ccd02a20cbc1968ba305b601f40998135038a31e2698c5b119d134be41d86dd1a5b0e2c695c34b162934a652c80009a4f141426380010d06323a574c34915d10006341800118413406020843099ab11ac2b34cbb99aa199a000c0010a5e32ec25a8994997714bc0008cbb096a247a65dc6670a6e14e42978001098e1a0c25a88ad11ca32ea20ac0410866105421a49c983f219944e48c4086ab0b0c1aa46f98ada15ac23889ce87930b0c16d832f065a031c0bd86f880031a0c00083c91841335640987cb189d0f2629788ad11ca247c4bc899507160f22000c68300023082517c5ff0d290d561aa8bf0800314cc0008cd4835f11c437640018a6e14e434181af0a6628bc00084bb11c128be25d898a8003147429085390a0a1a0c1618d010cce202c558876d145e1f5c390838b0792000409c8ced86960cba1e4c66710162ac434183c8997b071416e486185860d544304cb9858633b2457c683184106be46e88a5197a25fa03dc1af00f632e44574d2586b21a2c134832c9a2b17c440f4c6585923192688c38b146d32e603d81af0a3e12d44984c6f83f2272e4e58664961311cc2584a3786a22c52410c8cf001e004c008880480f706bc6378c3318de06bc03d8517123d01ee6378329035e30541c585250a2e21b445688e51a22199c4ca807b0ea61d74524882d146e1a9203dc51711ca22b4436852519fe0b0c1ab832917460d4c44981c513222c244858d150d4a20cc539876d10420cbc196847100f52c2628b8b09104629245678cb913092c2627c851711ca22b44368525146e2c2433a4cff8a2e31ee28f897898df33fc63d8c6e82ef05dc0578138894f129c20384329a47060429889bc852b0a541274d218e4604e268fc74505b531ee67f81af071631ec25a891a9a3b13e433a4d1b80221ff263dc329182a31ea68cc0ab01a5340e008881698f712d463d407b8de6340c3a3807b049d345e33388b898f7229446e88650a0a31ec2928d131a2b14dc29c82c306ae28dc41488230eae1dac52482db065e0cb435180c30df128de29b853905860d5c3458523146e1bb437989bd0fda3454351883510661d5c3b68d03065d34561618357052e0cb42f9876f0eae224a51bc2c3146d31ee46e886505860d5c6288533159e20d43ab87b706a60b6c2928d0f0a4631ec0694d13991e1a92688c2c306ae202c4048ab10eda2924292832f0d4a148c29c8d029a1f02a426e4d0d894e159a685c4eb09f22422684c021003e08dc08b4d07820604aa682c0af09b9340e161835305b61b440558727027134063a2835299ff147c0d74a3786a609a451b875299fb15a459b4a8f8a8a2a3a67dc48b09b1320e2a28a8315c106be0d78c82952b068c54a4cf987ce275267bc3e508612b1e2dd8ac699b315b42b586c4911f14cc26e41af858606bc4478ad3135a3364489838b19d915962b2843499eb06fc1304cf18d9205dc392813899b31a0c493850519e226a41c58cf51096267c65c898d159e20d4419883b0eda1b746668cd899eb1d4c5248acf19e712ec4c64cf18d0623d445e866710162ac41c583c987921fda677c0cf018e1f5c37786c10dca07cc022822e99db0d2c6694ceb90962682674c5ff0b19337627d8cdc99cf025c04d823299cb09242f2457385260a6c11643c98cce202452486a50a6e14e4351880b156233243b68a51039607140e780230586147463b86f3137a1efc30b82970ae60f2419682d70995338e63b89bc98cf0be45fb8c6701f533861f2858299bf0de43494cdb8976261a667ccdb0736333a66dc50519b533762e586708e8314743a087d699b720d4419876d10761b7466c4c5389f6314a66cc75719920b0c1c5834b077a2e8c16d832f065a0ad415b81c5018e1b3266bc53319ab12ec48e4cd3819a2c5455c82da99a309542f24ccf90761b74666c34b199706741df4cc985860d54663c0cf05b5223e0d7888f0d0631ba662c013001e00f2661c5f7197d33060208434997f16c42c64cbd8cce32ee405881515621db436e815185860e2c1a58150996b073c3a28ba29967073c2c1488f911e06ba658c4b31319323e41d86dd10661db441a875705860e2c1a58c8e99231f04294488f911e31be25a8982911f12d44478c578a66314625d89768df30a5c37c415185b60cbc1de8b15077e02ac0a882b501a61c2437d488f858614141c5834b19221a920d7c88f035e) (ReplayFast.packedGroup 6 0x199c40489c705f203d46ff88150dba2044514880b1562357c424884105b61b9c1de437990b6379c4358d5f109e0b044248841001a002c004838506960de440e8de309f213dc40b88630cce2a9c4058811101220540d0819d156228a44e386dd17460b6c62082f9077a02a411286e797d2034c382870b0dee1b9c70ac043094d378e004800d00160de467ecd5310390de6006800b0012367c6f1837910f60d2c42d82c10d6e33f4338437985a60194031832906f20d2c42d83851bce21ac6af884f0052009c3338aa7101206644e38df7024d378e169806500c60ca41bc800d0016002470a866710f6147c6f188189c2b003400580091c2a367c169806500c60ca41bc8de29c2b216c1a5880b15622e8c6f3886b070a20244e38c4103de37fc16088150dba1ecc26388491082009c006800b003a002401584fd077a0acc1358be9044a338c4298531048213642e184111001384e0328063001a002c004834107021adc6dc4df590b600340058009077e20bc1a48df49c230d04707c6b707013836244859c9b9318e46e44e0b8e660812704c2b10765381e15580929c0b09741d383469c070d841c882c1106a20ec3ab87630dba0b6417b82251c030d841de4dff85820e3c07b82f8998f0d7c6634dfd8a8a101c26c4dfb8332049a6fccb2b0f5120be1c2882e9bef216c26a82c1001a002c00480e90216062c17c8191070a37d61a087f48df32124420801d0b061be42bf4df38052009c004812b025e37c60c2810a9bdf170433b4ded87020d026efc25d068d357e004800b001a216c6ef88170cce20243d98ded10ce357c2898de5003537b6006800b001212d43f584b310d637ae2968b289bbf0024005800d1bbe37a63ba88189a1b14c46864ddf801200340058ddf0036379e2598867001a002c00485131bcb12ec3f54de38d6e1a4a6efc85b0582018c006800b001203c46af881d096a1fac2968b7709ba220c3de86b70ed20be41c183850d661ac43fa8c350bbb0d1c2ee868e9abf216c07881a30582212400e80cd022a1c5c38a8ab1138e1ecc16d82f91aba137426f851d0a420d746af47898f121b8402280cd07d10e7e1cf82f902fe1a92451c6671656137a3bac00d001600246ef88a28b2717dc016802b0b92164a368c6d10ee9378620189be9b2f217c1cb82c90a66365a6efc00d0016002428f8ddd896a20726edc25d012537662d688769baf1ea44004dd581ee13726e9cb2b165137461a48824999b0e246664db181d2040c6d8439b8d060e6c5f94dcf82be37360ac83be9b970d443454dc98c76024a6e3c1d11b8b0d7416c4dc3873a2fdc3514dc184ba17926dfc1a3100536f61c882f696f31a0c5bc4dbb89920b72563c61d158d36e633388169b2b073c58d4d939b2636540d34db780c600a40138da49b6b03a46d9c199024936c626e886a954f2a9c1df4daf8c5a18ac0494dad9b4e16926d5c56b0ada1b025a4c00d001600242dc85d310022d243fe4da9863a19d2683c029004e341a67ec5c519fa21ca6d3c5ab0c660862590c0cd16422ca26d2c12f025606140d34da38bf2178a6c8cd91109d368628f88669b3f147c40c4cfd801a002c00485b90ba6174440087fd19fa218a6cec3e707c2273a6cdc6370125366631b86b09b2f03c417c87670f762ca26cac1870d65364e0c481a69b23069c0924d8f8a6631126c6c1f90ade0bec07a86c89b17038417443bb856a0a742b983bb038636261a482ec9b0f137c5c7cb8f0b4136160fc80f10816010450187b90f7a29e438f8769046204641dc82fc9b071744228442987b212442144d81881e10444df4d7f86ea0ddc0374d7d8ed2197a6bdc28302c60e026bcc0f11229279e17c89e70ec135de0f1858c9aeb0d840e787d50eae35ce2be8d718cba0b626b7c30f143a0c0c05a83a3021135b61d2833e9ad715b416286fc939b07244e64d6983de2e126b3c3670be21a2a6b2c56d058a1efa6b1c30f0605357e01b8d5e9ac312ec4724d5f8dda12240c089bc9abb0be414c82fa9ab7083c18982429ab3030c6abc2c705b535560088013007515062a08ae09aa700a401684d296e30fe45b841d5819a347a0d9c1b303a9354606681169a9f031c3644d4d8232352e38f87bc9a9311c43a0c6f30e81351e4de8d4599b21bd26a1c031006a22c46a0c1cf045d184630786109a7f339c0e788e89a7b00ac0168bc29a7700dc01984de93a7274c3eb4861992a1a9203dc86100f6147c28b8931096a24d269cc5b90ced332e66589bc9a6b149429187d68ff309cc34546198ff2186203dc86100f624f435e8d349a6f068c1e14d3590c224ec49f8667101229241c586830d4a2b3c2978933097624d2699c1f9188133ae2b881f30b3d2b6e2da8ada90c3000467588609a53147c4c14d278b960fdc2c74ceb8a3e260c643c4b518652186000807b135a1af44304baf8346034a430c001125226ac333880b156233ac00089ad13562184333880b156201ec3fb81c30c0e0ca45178baf0b22163431f85c7136e0fea430cb9b000224a44d584c71182220443084b5096631ac4cc898f06960b0c333880b10121bd455887b30fee0b6c28c84d9038a343c1e68c869a27100c26c4861869623e446088810586199c0d1880b1012204c40a8ab10f662aa43e586dd0fee0b6c2b383bf14ae030c2358385070e0e2411488610232)) (q (ReplayFast.packedGroup 6 0x20d440a86a70cce184c43d84d9063a19bc20085a504390de642d820d11060e446af884f058200a4013800d001600242ee808d0322061c092837903de086417b831d0ed2301c40b43798bba061c6af884f004e00a40c88125011a379c435885b041a220c1c8853305820194006800b00120de415f831d047a205c33388091492271c3d986a705ee1364309859b080237621bcc5dd030e357c427802700520644093812502da023c6f3886b10b6083444183910a660b044248841001a002c00e80090952218c0fd84f9063a19b443387fd06f2184c35388350eae1d8c3db8729198e0bdc6fe851d03ea27522eecde7041a357c42780630052009c00481a702160ecc7048127024a024415182ad095207ec336837989520de443141fb90c6216c10688830722379c0fd44a99bce21ac10688830a66216c1c88d5f109e0b041698027001a002c004802b09f6205c1908667048220242e18a49138e1ecc40086a705ee166c26c437990b6083444183911bce357c4278067085612c41bc8853063a07ee0fd84fc86f30b4c11183210cde1952106cde710d6357c42782d30052009c006800b00120de43fa820d09521b9c3b387bb0bba0e9c1d480930216049c09284fb063a19b43378863043236bc357852b093a1ea46ec45dd99b20b4c004800d00160de43fa820d0952357c4278029004e22ec09385dd024922ee66c86e70ed22054004800d00160de43fa8de705a622ec0c58e130d65177603280630cda1ac435985dd031e37b266cc6e70ece1eec1698009001a002c1bc87f5041a12a46f3886b1abe213c01480270216049c09284fb0cda218c35886b31b9214ac6eb46e785a60024006800b06f21fd410684a91bce21ac6af884f10b600a40138dff0dce049c09284f909f619b4337831d10ce218c3fe8cfd0d2620641b08cd90d621acc1a0833f0942063c7034cd985822124420802d003a00ac66c4cfd85a60024006800b06f21fd410684a90052357c42780270dce049409384fb063a1ff443184f910ce19bc336885b1bce21ac6ff82c1109221040328063005a007401583490702327466cc383074e0ea417c82f7012603d40fa8481137a163c4398cd9166d327635886b30942366c2eec18f0bb91b9e10680091bce21ac169806500c6042c45d81911bee383c35944a980ca018c0d38187030638446c9420d80120034005820d19fa0024006800b102e199c40489c7102a1b741068a5d0952382c6f3886b0012003400583790fea205c42d86671012271c40a86dd041a29741c184a91bfe204c3e587b310162ac46af884f0582212442080630052009c00e80e9024e06640d3818317660d044de83490dce31da52ec85b1abe213c16080630052009c17c80e91bc6049a254c85b1abe213c1608029004e0e345f48d5d078603a46fd420d90b6379c435800d0016002440b866710261f2c40487b3138e357c42782c105a612a4433820d04460c8452e8c9d071a07d417b4c9d90b60b046f3886b0cce202c55887291012271c6ff8849108200746714a5d8052009c2988bb31b6a1372394c35d193908366f384a909fa219c42d886b001a002c00488170cce205436e88090f66271c16088530e520e345f482f7077a0804106472990a6216c1608de710d600340058009102e199c4058ab10952219c27e8809138e37fc40a86dd0f661ca417c82f701ea385452e81ad03fe0b64106c87706c22064106852b172d083626c84010419297633388090f662124420801d19c614c426c8d81081a29741024e1586ba0b6463ec26b07791ca66f384a909fa216c160886b001a002c00488170cce219c40489c71bfe1ecc1bc88491082007470580f518fa1364200820d1002360420886d3001a002c00488170cce202c2b887bf1b3e1a6434485130e510836006800b0012170c28f851310321fac5cb85510a9e3724049820d0b5931f633388150dba202c5588849108231f2705c85b0582379c435866710162ac440488150dba1ecc424884109ba31f66918849003a158c63b835d0dcf27e416c44a990b6379c435800d0016002440b86671012271c6ff87b31abe213c1608849108213dc43181fb071a1b9c254800301ea0bec26e84df0a62102c70586fa8953199c40987cb102228a44058ab11092210425486e31c2a26f2254c4c70e0e12a40d083b718f912a638384c710920034005801d00122fc406982db06ba1bb425a84a90fd614b42b346e790b60024006800b03f60e346f3886b102e199c40489c71bfe204c3e587b31abe213c1698849108200a4013822306421b9c69189bd080e34346da84e08dcf0b4c11183210012003400581fb0706131c42d88170cce202c55882c10e0e38743738bf186be2fc270ec009001a002c6f3886b102e386e33388090f66386626e852d1c2f12d43f546e790b6379c435866710162ac4004800d00160de43fa8d5f109e0b040318029004e03a407a812501a6069c0c182db06920d020fdc85b001a002c00488170cce205436e8809138e357c42782c105a6018c014802705f203a437381fb04460c840928de38332069c0c3870b830637d2373c35f03422a9a0fdcde710d6216c16086671012271c17c80f505ee131c6ff87b310922104006800b003a0024373835d096a1fac296851509b21bb43778407080626f40fd86c88dcf379c435885b0582) (q (ReplayFast.packedGroup 6 0xbdc32e82fd0b42167c0b884830916056427841fb833621cc016802b0b62163a0cdc00d001600240fa88170d8e216c0c18857004e00ac3338809102a271c36e8781077a0efc159826b100e07ec435819b0baa0f7c12381ef062e12a20cdc6c7001a002c00481f5102e199c40a86dd0f020efc1de874d04de212400e81a1033611c4377419b801a002c00481f5102e216c333880b14a220244e387b30d8e205436e8781077e1d341de826f04d6201c51a81fb10d61ff415a856510ce06840cd881114f2060c420801d0dca1c2402280d1099615e41f0822f03e21b220cdc85b1092210400e80f103362ca426f848909e31bdc63641fb83f60034005800909e236fa51ac6c710b60034005800903f60b3417c80eb01ea213c278801a91770b343df474d801a0024005826b100e1b1c42d81f5102e07ec33388150dba1e041de82b310162ab424181ef07be1ff411281f90afa21dc32c85bb0c3a20942d48819087a17e4328456583ea07ec0c18857005200ac27b8b5087bf009c01585d5048109ae363800d001600240fa88170cce205436e8781077a202c55683df09060a3c135856507c6160c2bd81ad044a15a410282b90e661d32135c00d001600240fa88170f020f7c24181ef0d8e199c40a86dd077a0acc4058aad004e00ac13582b71422214c43b85bd04811596363800d001600240fa88170cce205436e8781077a0f7c241828f077e2044514880b155a212400e81590dda1d2c45d82b910ce0894670448390b60034005800903ea205c3338809138e1b1c0c1885705ee310432d87f5104a28d21efc00d001600240fa88170d8e216c33388150dba1e041df83bd1012271c4088a2910162ab40c1884910820074137815908e21bbc3eb872d0aca0bf417b81710cba0b3416586c907be15fc0e98229056a10d421884830ded15964248471003a1b1c006800b001207d440b8667102a1b743c083bd04de0efc0ac86ed0e962044514828f11760ae4433822707ca159251ac5dd103122ee0d0828f033a2124420801d0fae1bb437b874b0572089c25984a710d51e060c1870b90ae00a40158d888dcf0f9426546c7801a002c004885b0306215c1c286e683eb0034004800b0306215c014802b05d60c6c40182ed10b61c2c441877510320dbc0fa8d9710d507d60c18857005200ac1768009001600343ba881906de217c341885b05920e44175831b10060c643fe834903f6212442084b309de219c43181a300822c5c3be877b0ef21c643b1876d1492046408d8c41073e0cbc54b86a501d6032c0fa86c68e1707ec014802b0306215c175866d0e160e0c4f2470b801a002400587810e16006a3c0c00d0012002c3c0880110b6060c42b802900560bac18c87fd03f20c6c40180f105fa1d8c603478190b607ec014802b0306215c175866f0c4a1e04435800d0012002c18d880301e219b445d8a35180f1df41768a5d86922c5251ac7630f6e28d245dc38314e91e06006800900161c2e5008de88dcf1fd42ee8de883f70024005800d0306215c42d81fb05921fd42ee88191aa636822eec029005616b61b782ec8953200c106c0f105f907ee0c1885710b600a4006800b001200ac0fd83850fea0bb41b78de883f7060c42b8029001a002c004802b03f61d8c3b4877d102a199c10641fb801a002c00481fb0efa2a846dc885b05ee060c42b8029001a002c004802b05d60c643fe81f910ee003400580090eea0de640c823d8d7a2af2106c87b05d60bb418d8349162a200a0fdc85b05f203a40c188570052009c006800b001200ac1768349077e06640938dbe8307216c10688830722060c0fd823d10761b7452e423d8306357c42780270052216c1608de710d60834441839103f60be40748127033237fc6f9853310922104006800b003a002457786a70d022fdc52e87eb0efa1e0425a87570f6e2a843e588670cce21ec5d9831d137a1ff43948c7683f7060c1bc8de710d60834441853310b60e446af884f00c600a401387670ec61eec3be84dd01d208f409341839bce21ac10688830a66216c1c88d5f109e0b0442488410052009c00e81fb0952199c43d84f909f6219c43181830ec21d9c3b18ab10f761df441a8dcf09ba37f428e8e150d4e03a407b86ed024a26f40cc89e28307216c1608d5f109e07ec106888306f20e440318029004e0be407481250332069c0c185ad10761b746fa45ad80c607ec0148d5f109e009c42d82c11bce21ac106888307220be40748125034e060c0cc80f505ee37fc254866710f613ec43183790a662124420800d001600740048b010d4e1fd45fb83411bea0d243be87570f6e0b646fe84d9035a3782254c37910b6083444183911abe213c16080630052009c4048815138e1b7417c80e9024a08f60cc870b034d07ee6f3886b041a220c299885b07220b04169800d001600242ee85ad102e0c8433388091492271c3d986a705ee184c26c81fb0802166c2548877047a16a22d6c5dd1bce21ac10688830a66216c1c88d5f109e0b04016800d0016002401584f909f60c74337886710c61ff42d682f905ee03d40fc88770b1e21cc1f281cf0b4e184c353883510761f543ab86dd1b9e1ca437c45ad8ece1d8c3dd88350f52136435388770802184c2d645dd9bce21ac10688830a66216c1c88d5f109e0b0400581ef05ee1d9c3b187690f76) (ReplayFast.packedGroup 6 0x205c331881113e620243d98a21102a1b7453c804309b21ea426e840f100e1c2c40e84b50fd60eec42784f71aa50eee0cd8873001a002c00487fd0ad221244208029003a04340d180ef01da0c9c28c8515194a167c37c83bb13a91c2e00680090016205c33188090f66379c43587a9100e136420088130f96204453c880b155a00b401384c70a8a200c28081a317f61122337c043005a009c26c856708021294224866f089514fe077853f09b915160cd8873001a002c00487fd0ad2010c0c18315061a205c40286631b2a073c4058a3f14262ac42a246f9856e07341164229833621cc4248841003a0adc15a822919f21be2234cde710d6066c439800d001600243fe85690cc620444f988090f6628844058aad10262124420801d09be2e3407780ed03ee32944de83e1079e1e742bd846908ad156e20583e51a011516276846f07c21e2408e8c6c89db066c43981cf155a2ac45a58a3f05be0b7413a835f0959138e1a5870a895b066c4398849003a11bc217c3e1023a1f5a20dc107061110660768d808603151457042e5833621cc0e78cb3147e17b443b861d101a169c20081ef085e08b4105c4a50566194208ec841003a0b1c16286c08087047442f800b001200342ad880506960b0c2718817033621cc276886703060c0440382e5008619ac182830310162ac442582db10a603341058c9d109d010e42f800b001200342ad88050696010c2718817033621cc013802b0706199c65a881510a61b7412382b307790b96021800d001600242718817005a009c256844b0802106420d886b1002199c5958cee823b010c0168029004e003400580090056216c1728805023a006c1808807180e2d2425684190895301e006800b0012138c40b84ed10ce060c335830510262aa466f4b4983060e8c1d080928603010c006800b0012138c40b84ed10ce066c4398183004e00ac1f2866b101620545568a5115621b745a488530486083c1238801056615a45098a23019a0b5c4278301180d047642d800b00120034015802905ca201402184e3102e13b44338183004e199c4058809155a294455887b3023a218c5a488530486083c400840b19dd0476276800d0016002427188170cce20243d980430306047420084df19de03a443b8305060e085c20d83a30125047626a8183005a00a4013844b089a12b4280811d024a03a40808db1111e024c29588830c5a0e8435a4cef833621cc0c184df171a2bb60748aec90b70d240c1885b19de220c1d286b9060a1ac435981931b5d33be0058009001a177467788049abf14f426e4cef89da219c006800b0012138c40b8667102a1b744098aa910121ecc67780e919be223c4354cef8306018c0148027060a0e0c1d18b151b21337e0c1800d0016002407481030aca200a42dc0290056019403182eb0701010e014802b0086216a64ec1010125010e006800b0012138c40b866b102228a453c880b15622944556819b10e613b44338c9d10a617542de886310020f942b4857b142609cc0e48a23018e033406784711092210400e86ed0fae1b8c3608043080a10c264ec19b10e62124420800d0016007400481cf1692201c2dd8801169628fc1f383e118da0b1c16286c10d921e2416f835d06be1bba3c4c19b10e60f841f381cf1092210400e80cd0f1233bc137823298db066c43981cf1092210400e82dd0e5203346774b49833621cc0e78849108200741f28a13196619742b6856b08e2132c663872913a5138e0058009001a13b443384e31106367c2ad806500c61adc66f86b703060e9464e4a9583060e0c1d28cb910bd138e0058009001a156c402818309da219c6af88191b2619d43398b491006138c182830707062a5440385d70b7e164a54ac1a3019a2a5436c85d310a52a5638c877d1529138e0d180cd001a002c00480e9022a1c543d9888f09c6006a5a4c009001600346c986730cea156c402819b10e613b44338029004e31b427d811d10d6218c09283e501d2223c3da8aad1691364e004800b001a357c35e88189abf3684276c00d001600242768d5f0d7a37a26afc00d001600243ba8d5b95a62062683c39513a93366340853d0d4913b600680090016205c27688030ab620140c1802d004e068c66c84b310d6199c40488130f661f2c6838819096a1fac29684d90ace10042528d530a060c142258383154e0d2469ec6950c861a4a683c18306c22a9c1c1830499b30024006800b19b233f6259801a99c31ae43594cd981d2002c004800d1c3513b60058009001a00a40138db709da21ac33388090f66047409280e91c31291629684dc823b060c031811d148a069a636c18309e6341a603c19b10e615a40c18305060603a408181ef10d6102c6c34b518306009c01585c11ab528d63c08dda8603060c014802707060c046d983c090b70bac42b47818c6a153c35a417582e605d4352474d8c5e16ba363c6b50c7e1aca2c9c2ad043515e6006800b0012329c020880709ea219c2b2c1a3019a0452278c0630012142c61a44a983de0c22241c34907bf0e0c58a426b858e1efa0fdc103064d07d614c828f0779066e006800900161dd469e88188307066c43981830b26214a0c1c00d0012002c0fd88010306215c014802b05da0d24363885b03ea205c4248841003a19ac4088809102a27cc4e386dd077a0efc15b82b503f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3772033c6331b8100760c18027109e0034004800b00860c5440b819b10e60c443fe866b10162ac418688050052220c0e787f70fea204c3e588091492204453c8849108200740b68101028e0c241a0819703de0d240cc86f9045a2edc16f82b5019e3132032c19b10e6073c4248841003a15f42c1865d0ada15ac25a872905b20b74433835f07ce274a031c009001a002c0cd88730306010c013884f061a201418887fd039e0c5440b866b10162ac43fb87f5018a21dc014888314e6018c03380650682053404784650c3a04762f185ed0bf2304c40c40658012003400587eb0052220c1a4852f033621cc006800b0012060c0218027109e0c5440b830d100a00a444183110ffa073c335880b15620b6432e8d950bda0b7c05687eb0d021fdc4048a490f0a212442080670d4a1a841ca83930c26178c22984650a0e12040ae813680570024006800b033621cc0c18043004e213c186880506221ff40e78315102e19ac4058ab10fee1fd401488831012292403180670a5600ac3f58c350d020d0435083490c260b6432e8d950bda178c24c8464805714ac006800b0012060c0218027109e0c5440b819b10e60c3440283110ffa073c335880b15621fdc3fa88090f66204453c8aad00560d2416f82d9096a19744338d950afe36c406784ad061207bc37c402b89e20d02014c009001a002c0cd88730306010c013884f061a201418887fd039e0c5440b866b10162ac43fb87f5018a21dc0328063074a189453a86b50d720e046b68ad1186a063c0c183a51469009e0d180430306009c42b811d0bba217c271800d0016002418788170cd6205436e83bf0716220c08e802710ae00a401582ed001a002c004804303060c3c40b866b102a1b7406288770c4a120c0cfc6b90d610476006800b001237a2064c68b0cb215f2013c027023900b66b38367176d009e55087b70eae1cec0cd8873005a0744004800d0016009c40e80c510ee13b425a87eb0cce21ec5a884b30ffa21ac15b8a45022208ca016c009001a002c013881d021a031443b802d103204743ea87190e761e5c5508db900120034005881d0346066c439800d001600245a887fd039e12cc4358849108200742dc823d09ea15e443180ef00821b6417284a7045e08cc06483e3051e275208ec77d030604740cf837907be0c221bcc009001600340868027103a00b440c82d3018a21dc021818300ca083c10b8327057e17e430e85b90d7a193a0cfc009001a002c013881d018a21dc086802d103212cc25a80670212023c23285f90c3a178a08ec009001a002c013881d0306031443b810d005a2064259886b106a12d43f582d300860d241a587f5023a0c9c107819f06120d04114c18b0211067e0c18383074a3364441411d80120034005881d0086354c3368692805b0b4c0628877008600b40cf88290239067e02180c510ee0b4c016800d001600245508db9033621cc006800b00122d446ba87fc823b019403182d30d120e040c1800d001600244e18c130cfa19fc44187eb0fea0e945688d6d0f02051c6ed402d830617b430e802d0b7a2a1a016c61d030601940068327096616e440685a7042e0afc3288bbb087a354a013c0cd033621cc006800b0012009c1ae84ed15621dec40582290ffa0adc52b4027819a066c4398849003a067c0e780270f5a1ec44f6875d05ba0b7c32e835f085e066c2bf8872804f033426580cd033621cc0cf81cf0a8a1c5c02182d3021a088c19380c510ee2124420800d0016007400483e707ca0f84403811d05ba1d644f6802710d614843eb802d0cda1dd40d18819022a03b4360868f0ada17b42be402d833e031443b804305a604341118327001a0024005851f06f1009e2df802d004e1074277844c823b212400e811d0a421f5a2a2c19b10e6212400e8a5115620b7416f835f099610be1f3842e833f214c114880b10262aa40cf4229801a002c004818300860c4c6dc419f819a066c4398849003a2944558819f198e151451140c58012003400581830086031418588050626205c18888030452219c0cd88730446198c4058a5110262aa455880cd09da067c6638a23033621cc424801d0a8b0f9c1f286ed0dc6011c573419f819a066c4398849003a132c1f383e507c2047437087d7008e067c08d44ed86ba074416f4229801a002c00481830086031418988170cc620243d984b50fd608a443184b310d611a620583bb8a5a1362114c00d0016002467e8009001a002c25a87eb0086060c06283111006068c18988170cc6204c3e588090f6600b4013852d09b2159c20084a50baa112a062c009001a002c114881d096a1fac0628de710d600b4013852d077613643d48401100e13d42e8844c87770024006800b0452207425a87eb0306010c062830f100a1ff40cd88730f6a2ab45a585ed0a2e354c40c866d0d1d08a600680090016060c02180c5062a200c18788051bce21ac0cd88730ffa15a406684ed0e2e1e543da87c70fbe156c0d18807022a19bc26b852b0a6616744418613152a1ad2065c0e9061103160cd8873001a002c00487fd0ad2379c43588170cc620444f988090f66288440a86dd10262aa453c880b155a010c014802b077614b429a87eb096a219c2a28803064e068c23482ed09ae0d2408a811914ae032c06282288777066c439800d001600242b48de710d6) (ReplayFast.packedGroup 6 0x159a6a9c4b311c535162f689f099fb14f43d44cfb810a018425a84b9096e119450587ce99f31a940be84dc99df38544ea4cdf83de2122662c5f711d5156e2ad840b13be1e4a65ec3b3037e0d1a64ec0ef0a8e1372636c48d19f52a3e3d98a49151d30a635086130bca118c6144c4d8cfe372a61bc363077930d61c889ea87b70f6c23284c30f9d30c652489c70d4a196c4f54c2b8976239a614c25f0f9d30661f28a4298171f4c28e8c0784e61fba5ffc78311f52bd61648af4816b0bac05a84f097f7144c4734bdf84de0ef25e3c14906892e2e1ab82da96eb37e43314b678f4612aa5a8c51711cd20de4f9883716252d2635e89dc952b2cec3514a9398c23362531c51f11bd28d646f89dd8a3e23da235c3611a3d10d6200880c883312dc51a43df858a32f2088c3df11de2a4c2d8811083e30b2c0f88dbc82230f7c47788eb0cc62024524853313ba202c55688db14c629444088a7914521ecc08888df15ce1a94350829d0c2605f45588887012a020c0408847010a37f426c89bd0df61004201843511a610642d78821041e359446586c9039e02a416382dc886b221c42380f505e6351220cc3df11de23ac3318809149214cc4ee880b155a236c5318a51102229e451487b30222237c57386a50706204c55480e906120c140f7820f061a232c4638419008208c406083b90235044607480a1013e0f946fe84cb152a03040ae88cf024e231c07880ef0222234c21a846b1692196433d8683142623dc46b81c30b592d264438095108e1a943508383053a0c244de81ef041e1bb4571c6f911952a4e4ee88db07be23bc5318667101229243d98811145229e44058a5109aa021454988eb0a662b8c46f8ae70d42184c593c5a5096e1092573c0830102021434084b511cd2b8e07488870142027c04a884707ca13642658401080603040ae8d0f024e231c078811111a610d423585ab03de083c465802b045d2a4e1ef88ef0cce202452487b3152623dc33d85330d42184c2998bdf09b12a4e2ff89dd07be23bc53180e90cce2024524881114f2202c52884d501060204042858b07ba2a4c4108a9511be0fc421280830102021425a88e70d0214f45ba4a958142027c26580c1019a2e2a549c58d0386162c1ee80e911b6028404f80611aee07744658a9311be0fec26583d10182049c4638041045e07bc2d54a9387e228d2543c5ed0ca1298e2998b2c93bb0f7c4ee85bb11dd28d625c87ce93bb14cc052809f166a113a3d6c667099f277c40443df814a027c299866310121ecc1ef84cf11b6136420085c7089d133e3d987a887bf14cc33188090f66277446389e10142027c3d687a909ba2d9c46d80e9099e0f7a511c17d0df5277633188090f6627744f04a0f8956159a4f0c06109b22d9c1ea83fe93bb198c40487b31492221c04a80830102211c04284b9096a12dc3d684dd0f9e239c07780ed035633645ca829d1b01106626a89dd118e27844438095010602044238085097212d425b88e70f9e14f466c8d5f035613641ca83930831278626a80830102021447784b9096a12dc59388e70f9e1a0429e8cd9159a0e0c5ad88d293bb028404f8081025e049c18684b90215276e1eb85e293b3174c189867293a70dbc19f4593860e164c18249cf802e03924e6c25f0bd10a1e17582e702d20a1a461c36b06da01ba44fc2eb05ce16342c7816908fa0a1e143806e9107176c14289d90af121ee1d386370d6921de2e08a4e826f141c0bc8155026d10f6349843d0d1d065e0cb845690e71f543ab8d710afd21ae4698011001e004c40d48678ac62a9a431c6a3152e05d414989bc804b00940118582882f169c2d28417042a00fa42fc5771ae1216e17b86131525215e06d80e30299214e25c84b7100502f605e88c2909f231c0088013001e200a424c2c105ed1146181830703220422214c45108521132420c9891a6625623efc2eb017213c2016c1d100591f1e1e384d88f5b020c0408085096a136429688e68f2b1a541a483c4801300246bf478980123552308c0090c211dd60048cc48e2f0024618470b801230aa371c009186d022600480888db3002460c466f801230a2043c009010d00ee004803a81170024045403d801200f201fc009007d1816004889e8bbb0024571457980122f1a2a2c00917fd13c60048a6289c7002450744ad80122782037c00900dd120e00489da88af0024302443d80122772217c095108e0f9e06681a309da046c63b86e3008d0f8e340853d0d410f7e27b8126879f11d4232437982c6052a172c6810a5e292a147c27904c1066e1608a68832f0ddc34941838a8e0e54353411d87ce0f844e640c58c3a16a2049ca21081e115c1e740638ad200ac014804300c5019626f848909b900a6508881f0051018e65289bd045a09bc376404383ee15cc2cf402b839a00a60e389ce804f132c0e7800d07c20b7416f865d058e057c2be86c904ea1bba00ec009007a00ec16082c310362e843fa400d83920b1416e400b81e20452004c02911060024006800b033621cc0c18043004e213c186880506221ff40e78315102e19ac4058ab10fee1fd453980c510ee007417f8b490c6216bc24b811c803b0024006800b033621cc0c18043004e213c186880506221ff40e78315102e19ac4058ab10fee1fd455680c510ee00ac03180650bda302c0338093003a)) (q (ReplayFast.packedGroup 6 0x14cc5ba4b4589c2233e50f8ace885f2d1421788ce9693040c1868306885f009c4758b27085d2d16593802711d61724169802711d6017c2c881e709762e02593c027198929ee0208a7b167d10be2c881dd085d2c3641385e495d319ec5774ae38b9a232a56ac667101629cc4e14a638a6e2b8251ac0e114470c5c17549dd86ae1a2a4dac3511049232e27c88c7863a19da443c3911091211e0de81e88da31b441b447cf84be1792085c4b90966042a3aac2070605156e5568ab11ae5009e013855b11ee020c0408085096a2d42148c3bf078a0a4415c4027804e23ec5a78a348ab7009c5a788fa885f12fc25e87ce87db0b0417d40c986c627e406440bf8ada06b42be40a18c4a26d204fc61718220a643ea40958a661ecc5248887012a211c32d82c7058a2b3c3508a8f09ba1b2414e8a2280bb0b044f540279692009c21786130142231c1f688db00ba232c05f88df013e23bc5a289dc813f14cc2ad405d87da236c21780270c26017405280a3013e1d5418988ef0ad2102c2e98b0d0ca209140e185ed03de2b542be40bf885e0fb446d80a1118e14cc26a80270c26298c4778ae9081623dc4ef87791a2202fa531c0850b722c9a1f6c4d5085e009c309805d14c60fb42df85a7042a1062531c027085e237c28f8ae911ed028602e80270c2610bc05088ef062a2d1447b851f11be140e27c8d388143017421783150a66009c57488f714c6165426a80a1013e020c040808509f22d8c1f68677025e04b441088db0ba6030407483610816232c27081cf0f6a2ac416f442f91e610bc477866310261f2c40487b3102229e434c80270c2636d430b8615110e02545b688e30a6604445c48ae30ace30840868503085612ac3d08c9d0ded30865b688e30a6623cc21788ef0cc6204c3e580270c2a185c34c86131b6a204453c88090f6604445c48ae30ace025442388c709b21ea42cd88db095613dc2ea87a311be232c37c8c7695c7221c04a88470342067437b87d709b2166c20588db0baa2b8a5c4c66310261f2c40487b319aa068c46384d90816236c27b851d11bd2dae137827507892c2e13682b8885f10bc5a449e1872a338a217c8f30222135401386130d3236d42dd84fd0a66009c3098663101229245738c21017f33ec46b402780ba10bc1c1802711e6198c40889f31012292405f47d58ad2167a05fc083010202144f08083010202142998b2d0d422e54074865911ce0c246df81ef16b62c2a013c42f0716235c02e8383110e02540418081108e021405f88df16d620d43ea87ab0eae1edc5a4888f01d229f41828821062a0c4c46388cb019a14740134b6b810602040428b8913c3238c5b584bb13c12e260418081010a14cc58986a111ee1a044738dbf04be0d1c28785f90bd12d265b688e2817f12cc05f49e191ce1f8629786a0817f017404084b5097212dc05f87cf068e06fc1818309062a0422217c7e111de15a45a488f316da238c29986a7106a1f5438c873b0eae1edc59c87a90b3a167c208840f03de236c47188ef085e0fb446f442f91b614cc02e8575110e02540418081108e0214263888f01d214844f08a1d09f620844638c9d01da1474031842e96db020c0408085097612cc473851311bd2dae0418081010a364a5a4c083010202145a447e180ba020c04080850fc2232c3aa88f31693198c4048a491b411f8602e857500be088c6d8883510662a84539866511e61f8447b867b1692270c345851f119e0d241a888df061e34e417382e911ae2d8c27581e9037635ba5a4c5b91711234e0dd81e88fc336c441a8aa10cca2dac479405d91a62d24465805d0fc223bc5b68db28fc30e442b481f90fc2167a5b6cb6b1b7101766dc805d106a2a8433288f315d31af45b6405d91a6020c040808515e6239c02e86591aa5017602e88ef0c262ba45a28db895d323cc4698b49119636e40418081010a30ac41081cf1b2a2ba40cd4c2b98561a0c46b8dcb86de37262fc8694985702040418085185501760408083010a234c57988e71b72184c5a488cb07221a641d981f916da17e435e85e30bca23cc231866700ba20244e388491882233c54488d698572bcc5778c2a9b7323dc6dbc0810106021428b88e70a3e12d446f4d5395de367a5a4c8d3014a028c0418081010a2d243098db711e6174c32a86510d7a17b447b8d53119e0c646dc851711ce36fe26184c10f9d354e1c88d531052304a6dcc0a3013e091c0dd82449b6f2d2430988d30d32198433388091492271c3d98db70a662bbc32d84d91b7a166c6da85bd11dd36de0408083010a234c333880914922bcc615405d810201746db801504be052a6dbc08300be1f3c0a4826095e714bc5794db5814a028c32a86510bf21afa5a4cb491b6723cc52c88d3072236c60418081010a368635186a70d0214cc6154d9f8976238a5a4c8d307222d24351867b11ee365e35e8ad29693174c46983910146027c04188351b62354c4678319048e09140ec82211692367c4714d538ec6365c6d08d5311bd36c60418081010a36be299852f185730ac4714da18146027c160884913d607bc463831d0489367e3db85d31b3710d426c4b498ba6234c25988df1b2e233c5a48aa49b2f1d8c3ab80a3013e0b0442481ef048209140e1831d167e231a6c9c681185536465bb8b290cb635fe3db883515dd35560d18c310f8a) (ReplayFast.packedGroup 6 0x77417546398c7218ec3c44e19874a1ad2700cbb50d6218ac3c441af86de2b9417480dd08ad05661b0867b0efa20a441a8e01077e304c137886302b206ba709c7630dfa15bc4fb4e118bd609f420c48018982130c4004df7862a0c4c0254bfd86e22ff26fac5d709ea0c4c33b4caf88a2081c01e4a7789ea17445ce484183b6163a33ac38b096612d470584b30d3212d44c2868506ee262c4208675099a342c62186a510761b74696893305d21af46574675908212cc1bb898b0d7a19d2430c4750bd12106259832906ee262c25a898510c224cc18d830f063224244a3891d14ee2102657c68f0c1a0022420caf3106a1d8c11e884094ef12cc1bb898b096a2614336869306922c5c64a8af290c312cc34c84b5130a1a141bb898b06961af453b8d0b1886218458b4a77858612cc25a89850d0a0ddc4c586710b8a174c2dc8987123a2624425856914ed2be62d38af90b5530be0ee859086ef12cc1bb8df513191d1612d80108c231d143fb43778bf212cc25a89851bee25643428783195e263a1bac61106ea0ddc61746119c1e184434a4e0f81c60bb2705cded1319382634a8e0786e60dc40374dfb8d261a3c1b98610985f01bc3088c2e9bef37dc3328809149212cc4c784b5130a1a0425c84b70036310c5378df98d420e0c30986e29bef12cc6fb8de91319275e4eb82f69bef12cc6fac4b51bd937ce1ee84d29bdb145c4c24de98d7210f25a6c2e7169a0bb263ec25f03811e663518a970f312f7e13a8bde850f09c463e4027804e0a1a21ec0270879227e013889e8013009c0044611804e184238bc0270e2d1c2e013870a8dc7009c371466f804e19ba008c0270021003e013800e8027009c00945dd804e17725dcc027177115e601385788a8b009c2a244e3804e138a025c02700950136013804c940f009c503406f804e01ba241c0270905115e01384569bcf0b6416e857f02b611bc3774de383a2284413a82d89bc3009c040800f0026004401f85a89bbb12dc25c82eb03b200ea6edc1671b1537661888c9e9a07009c0098d029753009c2a7855117512e9e3628ba70dd9375e3588b21061111f601381e31aee163c23e828685f7197417d48c3804e230a68dc02708ae179219cc02706e60dc419c806f08ba1442600c0270026346a5b6c027060e16ac5b685a68fb70654600473f83f215a40e7857f0fa21f6c4e3873f0eba0bdc11683b505b12cee59d87d49b7f0e443534db99b6a130c26088190cf6203a6dbc65b0a662dda6dacdb3135a19f44cc4db38cf61a044cb4db18bd2178c15582609b5f009c008800f00261fd26d0c38513ed367e013861f0cdd364e1548260832f009c0cb868e9b03125c1eb8464820b04141844d73802e04226b7c63b0d690cf619e85e89aa715a43e94d2585620aa42f24cfb8b62169a67ac5b50b4d33160a08344948f291c3ea4cab891e2c22652c277057d323e1048242988b0a0c19f4883804e118c22e8141029201bc44180889857118c2124c29925a0b244954c2792ba073c48c4c21870a28da3c4c027001e1e2260ec51f12f92ffe2b4857a977b0c4c1a381bf0435197e3f8865f0822103c3b489f697470eac6cc4b898aa62a024f5c2c101e203340d189eb0ebe04525c0c0270022004c007881896fb1134227847907fd2dc665c891296db06445034b2780920912590c2af0103009c0404abf84462afa000c2d300012bb61608b2095cf009c0b0806e957f1a6403d4a8d8d062a32015c02300550476011811c93bb00dc6c048fb8cfe3492000c699000123de01a8ca491e721d465548ef86523112475c60916e1238e2508c2691b719fc4ee45418d0215023bac68318391b563418bbc84d309a46474419854e33d2147c1bd051d0f6e0138011001e004c40042298daa028a052c0bb0451028e013800f002600443024085804e2afa040c0110ee9017e4d6888f1319009e02f88db004e23ac2e380808107079c2c84081804e23ac6db88f701022df4479408187b6196c3338809149236dc47b80a50146020c0408085164e195c32886b90c2623ec6d786a087b702140418081083220841ed8a691b6e23dc1a48b8887b7009c1ed88ea91bf0c5441848d78cb21a821edc1c307b5161e5588ba2885f0e5c6204419885e106446f442f885e009c47580830102021428988e71b7e07741ed442f804e23ac02f85c711b5106601388eb00be236c1fb8b27083216421eac01503ba13c204ac7190e760464576822e80c30d845aa405f9b722c9c5ff802711d62df44798b2700be10ac03086631012292404a869506de235c1c58683159e0f5204ac02711d62df4479805f0856020c040808500c2208404a85b111de2d3c1eac8e307aa12cc1fd4095804e23ac5be88f3164e02940518083010202142c686510386184c5ca88e71b3e009c4758b7d11e6198c40487b310162ac459385331a26025458f82d887b72c9c2c6411185b20b7c16380d280bf017c01388eb164e162a02fc02711d6017c2e288f280bf10bc471842b004e23ac041808100be02143308b6d0b6e30842c383db11f614cc08884fd083220840f386670002005440488d7149227345c08ae71851106601388eb03ba10621edc08500c218bc2f285e3037a0f6a610c02711d62c9c2c84b89804e28bc4754b6d964e10bc47188ef169e23ec6db878311ed2d8e2968b74969f))) (q (q (ReplayFast.packedGroup 6 0xf401d87ff0116021c40087fd06121cfc43544458b8a039a190c5b30b7e0ff2073c0e71ce212d4073837d09863af419e41659cda249a073c4bb096a039c22284fc824f0e444a640e7896a1624261816507f601ac07383dd0642205c01c881d100a00ec0438a61019a069c0938802864312d419e8e5102cb12d42e784470986162419b83dd0a1e205c40e8805007a00ec1848a61019a200c19081648a1f0cf419b89cd0a1e2d922c4c4b5067a2b9419b85891d7d3b0e732899e9d83027c4ea4ebf89863af64e68e7c9cab187c723433b8a220cec2f4458988ea0df44618589067e0d0472a825715cd306e0488c1a867b12d419e8ebd0ba20ff275ec5c506793aee751898c9d73147c4d24eb792362514430c1f916450cf6430833d0d1e171c60b84b51d093ad61c589549d67030417642118986084205dc0bb007531a663489649d2f0e2c4af4e959ca626aa19ec4b506793a2e13b85e4999f2de46678962867b21842e485b10b8e3a542c483dd1d0a0fec74585e3002a184c25d8e5f067a01ec7578e969d632de461386a29d5f14cc4ac4eab9cc226a2199c9630a3e255a0bcc333065a05e409c4e958f063a52108c3090102084401e429586660a541974e959d56154474a4a2d945a2152755c4b51d553ab619081249d570cdc26187811d5218dc0a28e729d530044753ce7b1701084610883089d4b25f44bb87a912cd3a3e0088e8f17013a8e28f897683a71cb40e94ea1870a251274fc15d14c13a76164894e8c0b028c61686049d37080407a89dc96ef0b245bb4e998bc60aac2f44e93930224f442c891290c32184738c4b515a60df460b4c2787222502430c3dd096a130c1ff83fd06fa01b42dd85d50bc617a46d8861f037a184c6138e5f067b01ac73882ed10c2030419e896114c2255a19ecb7907160cf441a47718ee20cb20a2c7450bc904f609e81451d2601ba07fc309060603fc01d4e9780f625844b18965182a2aba613c07b12c22574613895f0cca27ec51f4e95866e1b1a749ccd1010d052e0a582ec985326344d287a912e52ec65d88c28817b0c24181830d01792d0e5248b429be304bc4458df102553a461c5895c9d130e2c4b14e6d839e24f21f7c96312a20e141f74e69874e153c0094e2d92a624fc1608e6c80bb263449e895100ba244a604c54f0c6a3022699c61f0bc9333e5898958939301ec6d749b780f62592430c2ed05ce0c3407246ad86160baa221c30d05d50fbe4b18951134a26a44e48926867b1d8c550866512c224944d18d33129d0cde73489b7066e12d419e4337945e0dc41b9833710c201ba19ec9b708860e0c356833d0986333c2e583ef101e206433d8e88999f0cf40ca89b71a4a1ab422183831d0a178c2508e2d00262e0433d85c51d210cf64db8e69067a171c74246ad999e1ab4743c5090bc5333e73483a9074a26dc692858908860e0c1ee84c109860cf440e808b007a00fc40d845d1d0a1d3466785cf07b6340c3fe8c6f14c2007406088211cab230c17649b7896a39a4221838306fa3954261833d136e178c3568e2d0942004c74385e9066e1a52743c52b07fa206433d85d11d0d26de15889b701110cf619e85109d23003c7444e69896a39a2747c00f002639ea734ce69088613042e38e8a9d1b130c0434e8b9d0a3a2c1fd4e69888612d41be8e551cd239d41be801307fe3a2e0368db09d13203c2958a4b102d3a1e40b8a4b101d3a1623a83d307f53a0e4b0893b05860cba426cd0910993a062608e7f898639f640c8e7b8a3e2072676c2c319d939e604883ae984f309c496443b887639da735ce6b115d39de1e884249ceb1304261808a829702dc0a54e738982130c0444e7180d601b41bf4443896a110a735cc951a21399e1d383a90021110e2218e670b8e39aa737cc150d06258a736c929134e26ac63789529cd7110c1be8e55002239a615885e29ccf00641fe83fb0b1211d40e08e55832a063428841c18022021415481c08e370eb41d58010888712d4221414b82c2052a251c2c30e35110e230844282cb04ac096816501cd110e72a808f01220ec472a808f003200542a78e63029601ac1fd843b088618d42514e658a3e25ea731c54f0a21398628f897e9cbf34a44d64e5d983a269272dc9a31246266c0e78a4296af0afc5ab473f85821cfa72cc9ad0a6626324c3c533130d395e29989889cab11844e64e538a66262a728c01907f611d44e64e4f858231ba726c37300dd11e623c83fa9c9705040b483449c93270417b4e4780de391622e866e9c8717942fd8545198b230c6624e418322062c1a34e3f934e291e52386649c57004471542778ca6193414f82770b920afa647c1d9191d38f62e4847c9c770b4437a4c818aa6155443544e58b6e169a099c13319010c9e35c819681ff03fc193441b842e0c2420d84e5185938e63a882909c6f068c1b082909c5f0724360463987560eb4009441b88360c2408286391c5e00ea20dc3ad083538d61b083be9c67108c5dc83a10746028a716ce291c5938c659085aa9c5f10842d74e2d832a12841588e2b801e004c4074e298942065415880109c4b0c1c71285ae9c4f12fc25e880e9c4b18cc3188788850319543268281057d1cb639686ee9c47118c6d84e2186162efa70fc013001e004400d4e1d80d207a2535c04114d508a62d382170451124624884249c37) (ReplayFast.packedGroup 6 0x9bc49884470ad23654332880b155a2ac416c8729147e0d7c23787ee84df17e440f40438bf2198c40987cb189e198c40889f303ee15a4716880b0a3a2ab456e86830d12010c290826f0706335a683cde71a0e1994625880912ae2924352838316ad341e2b48665101620444048813155a27cc52487cb15ba38b46278d069bcf17e462b4d078d4a0e0c2b485f90d12312c0218c5719af207c4968b57996e2ff472646e586023b0c0e68b57124e246c464889110a219ec3328aaf1016202430a861714e6292476c86e50d49322e2928c8a99971e842554b578ad2073418085d90cca202c408880910262ab453989f314921f2c56e8d071c5a07dc6278b57130219ec76c8e5115c21a941ca8cea96af199440889f303ee15a4716880b155a2b745ab867b008624f4290851d04de3b542fd8c5788ba2e66257847e84df202452488af102a1b74353826f0c2a332a5abc6bf0cca2abc5cc861300da17ec22e84af16ae194c14f85e6973315a440889f31c5a202c5568add101229243528c571a2a2e6265bc341067e05047674c57902227cc0fb85691c5a202c5568add1012292457086a50dca2e6676a804312791b9672886e4839b0c042ec8de7196e073425d8e56839b335c33281cd18ad207e0048694839b205436e85f9039a02643cac09b0f2907362158b9910162ab440f8569102227cc7168add102a1b7453c81cd17bd32de72e8cb71236147c4934ed98be20d8c5f64cb78cc6379c1808cb70bb12e6640889f303ee15a4716880b155a2b7429b8b98996f20444f981f70ad238b44058aad15ba205436e8a79085632dc47a89810a6e07341378b98996f32dc4058aad1a2a394440889f303ee15a47168add1daf14dc29c8ceb99d626f20fbc1f70c2e1f5276ac3831d12230c19f8bd50682095c0f48ae705d909be40a86dd10162ab41374ed388e215ea767c25700dd3b2e40a86dd06ca3732728caad0bde11b45ff4e2d806e00d42d04de78602261e25d89869a9f185c1c986a29a93117423f4c37856e30da6a2c05b0dda1e944de84ab02ea159a683c3dd1682039a675c5250dd9332e37686d1199509e613c88468dcb149c683426f97be207a0e6c5390a6e0e4c5cc86fb103e073413782750dca08cc52b8044973314e467146c387063a5c544814108ae2b921efc5f50fd21fb437980cf07be1b0c16e4043839e19944058aad0afe0f846ca846f102227cc53c8043102a1b744048a4915622e6430a8d45072a2f7c67585f50cb61fb466386f29a8b1bdc3f485f500ae378c163806299d72f7c2fa87e90fda1bdc379817506be0efa5ccc1cf0cca202c556857f07c220444f98ab11b2a33ac5cc865b0e52379c6a782dc9733199440889f30b3a167c4048a4910162abc3518489030209ac47b478d86be0b7a1f4c78d07d129ee26482de94d328bc14185ff03ba002422e8db086872de44ab430186021614303834314d216440f281dd1b6228bc22e800894d30c042c286071c5a164244bc0e9060d205e2b7859c88d72ac453988db1a8a285a180cecb0b0a17dc180846b0b2207940ee8db108c629ea235c9ad12ca17dc2c2893f05860d5c2c889ab127e070c53443018bee3b2c2c283010b2207940ee8db108c6205c2c283010bee16440f28ecb03ba36c423185c708d612ec2fb81dd0cca0e2c72886130bca39cc147446b89861fd2180cecb1cde17dc2c28301135224ec4b082c306ae0e2c44b846a93e305746a448978eae27c450b446b8ede20d419686a304922e62180cecb0bee171c2e485851cde3b3c1808663112e11aa768c35705860cb2235c38b1ca10c0642e88d512c625544af8919125a256444b86651012292418087b3102227cc2058ac316e62abc2d1865d0ade05fc47b80a908d53b3e03d84b30665225e30988968b0b16140734ecd8a22177c1a24ecb8bee0d0a222c44513553ab672789729a070ea41d283a7001e340a727c51f12cd340e1c183a7075221ac1ed8d031802393c4104a818a9e2a02725c973081626321a1c0e7068616445728e2d8d1e172431f8b0c969f0e8c1d0801094f7130c40748178986205a1a1c0e70b9229ec7628dc11c56392c7628dc11c56051c5a78b6506852d3e1c183a31c590d0e2c888270686079a320ce4708ba190423f4a7b9b823b142e385c901ce2d3c7638a7b1c9716440ee8ec894f73b146e08ec70b22051c0e188270bd23b2c22e81e700de2d9472584b51c820e8c0c38ead14f53b2e14183449d8f003c6814b4f8b8e039c763859103ba12ec5a78ec989823a325a7cdc11d8a0f6c009800f1c3e2d3c4034ec79b823b142e385c901ce12ec3318591104e17943098e5107060cdc7634e519012292440889f30d46304432c8e509d8f209c0088c449b83188c6e04c45988a079a762c4610c42178a0e2c1c5058a07cc0dc4a7b934625fc49289711276253c48882c103f229ea75fca8f11e50d0e14183428e7f268c492873f13393af61c58c689d5b013c7564e71923607e44a24e6d8ad22b0a728c98d12e62b0c4d2473f8e7e253a6bacd751051162628f894486f3153c1be801282970de40a540e78982039a287c38512b9111e49881cf123511161c8894e87fb124c250865286fb1aec5da433d83420a4219bc147068d0c8624e84a10b5d039e19e8589066e0f7425a84c301ce0c8422283fd06fa175c4e68e99100a)) (q (ReplayFast.packedGroup 6 0xd247568eb90992102c7618bff15ae15a45ef81f516e5288e2658ead07ca3b0a508c0dd04c20764511426180d239cc13049d18086187c2f28ec503be2c6c0348cc501ce211c4e88a11002a05142a884f10d8e1c6c1924a11809617640348d931421274658d80690086187c2f2884703be0c9c06e84430cca20244e389d112fa3adc4ab4b738cc6204c554884d10121ecc40889f314523ae47568ebb1a2a38b45b98ac30f5205fc2468ce29423010c36386b117a6308c3248a109637010c72a832706d7187c668836b0bc5274628f83ee83bf010c193861f03be01ac03489bb0bc6097c1b5c4c308c639f20efc04312da077c1b5496d8c3e01bc22e85e286d7039c2ec8c5700de010c193861f19a2095c1b5896d13a239f2584c3a91cce004c56ec00f10392a3622e8d9e942314042244987818e04722bdc569142204742bd496d84ae2f1a48bc68318e920062998dbe8d8715a458d469b8f7e202a347c4bb0982130c657460d8ca62c242f3409381261b0223fce3b0d810c062fd8a7a8087010c18089a1134e15a423f868f0c1a25941a489ab0d3624fc65a8929096a199440585d512ea2ab4344888111f225b44c1469b8d8611fa306c68f08fe010c703860d0982130c53d880e8d1f34f423f4641896a397a23fc4b50086397a04fc29f0ca5010e04f83010d36010c4d1899d0ad219044b0868308fe20d4361868f12751b0e2fc80e7103e065c3248d488d1f0b0c37e447f8c82341a021c69b013e010c180880108fe335c320c5f901ce245c035806d0c8111fe2ea868f12de11fc361895e88ff21d447686890cc6202c4048aad149211fc4c384b512f9261e32c896d8a3a25b2347c4b50ad21a242ea868f130e1a0c42e88d512aa255c33183e51832202c74f8aad1815261e2ea868f0cc62024524898715191a3e331880b1012204c5568a490f661f2c627868f09763a92347cadd0ad21a2428e896d0d1e1a9c1c18bfd0c7e2b4a5fecb5717fa01ac723468f8c261a3c0358e448d1f17e45ab85e3032a118c0a2868e92db1f4c5098521180d1a3e261880688ff17e407386a507062d5c22e847f0c921a3a34bce070d2d200634d809f008617541808801133625b433188090f661ea466d48019b76198c4048a491aa617e4400868f04be18fc2f24dbb8baa12d434485690cc6202c4048813155a1ecc3e58add189e39343418e2312aa36ec4ab4e238baa17e434786950c7e0ce47114e4d8cc620243d98a49101615a42fc86a10d4a184c1c18e230976178c34a8ea50f7e117475a80090f520f9460c893305aa29824c3c6631012292435286a10c2e2b8440987cb0ad220444f98e2d10162ab456e88af12aa1f4c60c8273130d388e26084c30dc612ec00d89e18f52201a4c3cc4f13c2255a34dc69b0976394a34dc301013e010c4c384b50976395c331881113e628a44058aad0d1217542b48add1c463454726869b1cda36ec4bb4e4d8ad2198c40585f90d1e1a543df863f182e179422e827b103e01bc1b9853312b20b0c4994e238a6625a26ddc3e518321f4c74f8471180d027e25a809e9aa722bc4af4d45915e24b268ac09d012e23842058432813f027c7554d07915e2582675c2d50995335e361895c9917335c6454a8d915e255a361ca59115d027e18080430baa027c4b98981151a267a04fc3011cca397433d809f0ad233ac2048663101620444048813155a29cc7288a490f961a944f986a1053a313c56e8e2d0d8533ae02185d51d59027e25a809e85331f5414c86a2813f027c75541df8bfa077a66bc5f106b22fb204fc4b5013e0c04761409f8086175425a809f130225cc546c9a50ad23064331880b155a2a3413983e511ea21f428e8e9f0fdd027e331851f12fa229446e8865013d051676281450021331600c8e22828b188c0a24cb78c460042625c99f151b26944b98d53130129ee22e89cc9377331403742899b8200420efc36b057a095c0ef82888087010c2fc89ba8e7f12d47554043896a010c18085d9137629ec0738de7124a267439f8961151a207c49d473f808626ec18085d901ce379c40f893b0e7e2d5c1d083a31d8a3b1a39fc925133a073c4bf89a3129e111439f81f9058221243b08ab11b7529ee25d8e94937712d44dd4a658c2a10442ce49bb80863aaa42fc3a307423b1a3f6cd1513763b62372c92d1b2a2462361c3951db233aa257ca5701a50f7e4618cb684eb0d44433409f901620444048a731ca227cc5248ed9013e3b5a0e6c09901360f0a021c4b5060217640e6804311da22d443a8923133625f425786890bf2039c6f38663101620245588a490d861a9432c851d04de24e40e78d951cb62edc1f0827507bd1b0e1c186c300f62d5c4af44af8dca17ec22e84af01ce11fa372c9a512fa19ec3328c4b101620244af8aad14e62ac452486a5070632dc1a488c317da24e442f81cf14f615fa021c1cd0602176437285f901ce379c0218663101229243f6868312ba245e7038dc88fdb1a941c18b571d21010e2fc80e71bce10ac021891b0cc620244098a490f96299432d851d04de1fb448b4851801e30023f6c66310162ac455688c9112221442fc86890a42378c37987ed0bea2ffc508811d018e2c7c16d4a659192224442886a115c2185c28e8521103e351403d82631232299403740438bf2039c6f386891a0e196c02188dd10ca) (q (ReplayFast.packedGroup 6 0x245c164893d061e25424f0cc0b0a3e2782605c30f06320c6c19986498a3e19224ddcc8d02b113c625d8e5d137613c44b1899f135a396449e8569181322bc48b883293c334a460a895712f625dc49882c3071615a46308ace88a311444ab49bb9cba12ec28284f112c621f445e88f51302267c4d6898d1cb23a242b48e6f115e20d441987b70dfa1db428e805f09b20b2416782d10a4203a4207841112a229f450e86cb0d920ab439386ef076205dc1a6816d0662093437d44f1804e0ccc28f867708a3260c75d8533115e20d43db8ea509f62782072c4c3098211444dd84f0816f02dc0b080e4980f0a3c2f44b71935a3a245b846499302260c75089070c922a8c6884b7796ee244a4f0c981130625dc4f089069803255c4bd89770ad2211a5fece5918512f4e35b8c92942b28545aa4bc78d6e065a4b6c56918bd009e0138d9712d92e2e34188ec96e71af40cb4b1b839205ba27ec9571262246c27e8944951b258c4c089ad122624f4533ce89197129361f2897490f729f4074887a86f7003c1bd496d896a397425a802715fa25b472f4a238a3e26b24b6c96d004e17444b98afd1cde3a2425d88ed131925b625a896c93cf2a8c43049e18a6639aa4e8c0e1063613e46f849bb837600f249bc5d11cde24dc199496d804e174425d833315fa39bc49bce4f07163a8c476c40b153520de41b8ac290f7361c0f783028513258c4b9892705122542423c967128a0a2448d4843870a32e23c1c0f5018e279a356c1e30d591b360478e78851b0eac35a416f877a0efc146816f0d991cfe2368ed28dcb24dc2b489388d2f15a44dc45858c6a30320e0c011038114262b785710d8a277469184d884fb118413e437f859236821b5c48304f60dfa06cc187032204b2013c0270086143406c873e8513102c0d4c86113ea2a7a06cc027008606a41b5852b0a9e15442a5866310121ecc2e385f70a120a2406c450d8c0e1e0a1b5c0270352010c1b585c70b92187c2fb887b09821794762825f09763a3470f800f07b621ac33187c3005e201c3fe8777081607e44088809114627cc4e387b30f5205fc54f85a30cba15c46c68bf7091a1bea0d4c043004e171c286813d8c3e17dc09e81a91d15143628686430c7e3a1a286c0430d8e009c2c2850d008519264ab8e7118822512286c61f0bee1432322c51f1261176633f8ed08a1b34942f2828f0b2114266e086431769009e02180270a031ae456944fd85920d5c5264027804e1cfa224c3510cfe29cc3b68c4d065a17b4672442785921efa1ffc8ed07df345446c43df874a38046eb437b8022004c3ff436b874a1b1a17ac5a105ea1bd2073c951131a039c489425392be25643d489548477184c31683db0022003c0098e1f100e39b43ff40e78346002a013c04301ce190c0138bb50c3e17e425a86af0a9e154426180131d51077e1d386e30111009e07380430c3e190c13085f90bda009c331880b14e62a04357852b0aa208ec2ea8253189a077c1f7425392ba257c2b486e48477198c40487b31852202c5398c4d12aa20243d9895f0f5225620efcba31701039e25a80e68353299c2a784b0827b01ac54640e780861e0c021861f01ce06a42ea8a670a9e15440a284c11cfa003c15d86530c1a12c4129806b1ca9039e0ef81a90baa009c02186b90cc6202c404881314e62ac43d987cb1d5a039c363852b0aa2152c62781451d76344c26e80330b02130473e80a7027a0ccc7328351108e17c428f8931142e38bc69a413d8f522692073c02703521754021866310162ac452881df0d720dec32480e70c3e3524260823b028a334409e8187075a39540b58bb10182288c4c089311716255a11dc0430d723a020efc0430f06010c30f81df0dc6179412e86c70a9e1544261836a83bf0ea40a28e808353010c3c18043004e077c335880b035233143b6861f098639f40a285510bca1b1c1248383075a0fbc5d8833306a219fc19641df8bb2039c02181df0d72379c34b41df804e19ac4058ab10352010c30f896d02820ffc0ef854f0476010c1ff81df098615442a7861f07be0d242f2825d0026208460087ff003a210a1ffc14507522d921efc04303be153c2a884c30d560cfc12e836b80263a9a11dcd030d61077e02186c71cea340a0d4c0430f0606a20e0c00f1cf906a61b58042804f12d401340d9801e004c1ff402780860c9c30f81df0c86098433188090f66202c5398aad0bf617f42a286450bda009c2ea84fd07be312c423834901b200640ec842718121ac435785510381036606c82611d761ac43578d930a56154426e80e9047606a40b5850d0bd508ee18b823b0255036606c84c11cf908ee11d82ee87bf175430f814107be26ec702825f075209843578a810a5639a400783ff9c3e27841ed402780860c9c30f81df0c860984331880b14e617ec2fe85450c8a17b42ec802713a200641ff871b07de211c1a48509009614042248c230d5d142606e850905d91c6e3588a810e35211e345867f0665142642385eb0a121aba508cc4d0665274673f84630bd6364c35842618a961aba013c5fb0bfa15141b6814113762b44423802705da037419241df80860c9c30f81df163617944e885d50cc6205436e8a11097609840ec81450aa21b1c1c18b731302255c51b890696e7198c4058ebb102a1b7440889f314a22ab451180c105da) (ReplayFast.packedGroup 6 0x1964681851f10fa23d445e89ad12a222bc4418e13106919264988cd118ea1b92287c0270a56153c2a88c7f0c92195435d8aa50a1e1b6c38d8e1e8db71aec2e28af70e3621ac0db884e8a1f15a432e899f12962484287861f10c211243b046498dca1c6c41040b5804e14ac09e80b51312257c49c86491836269c5d68683115e20d441987b7111e03a453e8427129919264be89390a3e2f1c4d240b5827a02d4144c92d16e60cca05ac13d016a19220dbc6db165102d6013852b051202d45b986bd127e1a0c6a2807b106a27645d886fc816b306c5d6852b19a206dc53e80e903261e2424984a1016a26344d68e8900be1a0c46740b594fa358c1878ea3016a3ab4205887a816b03a42e8867709f6137405a87b5037629cc10d8c4d046a2a1a0dbc52b0dfe06dc18d882d8ba22f620dbcd03036e26344d68b8b12e506de33f8ea3036e0b242c446ff8a3e26344d68b7712a10a2635d8ad30d76009c2a8854f0a56334455282890cab0ebc3c4808114390ebe1d58c0085130ebc28f828913190ebe35d86390ba2187c3588383075e0a8c32785ed0caa263443e88f5117a249c4a88913059207e407888bf0cbd1956626867f105220b437e86dd122d192609e89310caa2dcc228c9811306114432489370ced195632a8bc71301195601385510a9e18344bb86bb18022a941d58c570c72211a27ec9c70f6637fc42484d903fe277209ec13d12fe258428282d319b6147c28089a883c3175c33841b78dfe1efc3dd88330f5222bc4ba413d959614ac28284fd0cb2197409e88b512fa21d44c4895f03c20d2c63f89a71d2e22bc290883510661edc3b6888f09b20cbc19683cd1a0a05dc0db8c7283c3397409ec569027a257463a8332827b04f42b486591b2e0b4c32a807b0ba6243c5ee81e11d85243e1698caf16e119564ab8977130601ec646838b17ba23b44b3413d921e15442a7852b18fe0ccc35d856912de04f43168c01054619544cdc51f133d19562e28cdd08f7195423d864e827b1aec0078013002204f43ff496f924630041d5851f131a244c4a8834b15d9248e28f8b80921f15442a7856912f6183438dcadd180113f656584fd12be14ac38d8c09134d1c6e4c485510a9e0f6c4af834b058625f428f89a512fa30041c183ab129a27ac4878c750e3618e44cd8923166e25ba306c00f00261832600c6bb1b311a3e189868e97bb13ec02485d7187a157c0c9818917b9201e00780130022201a5a0c31d17991836008881c89fb2b2c27e860d1b2e258a56ec5f71a49183656584fd0a5618346cb8c09135918365658add09fa153c2a886bb0c1a171463a8b9d0ce6263460084fb063a0c54144460d959613f456e8c830c7214ac27e8add0a9e154435d8c7f131a2e044cf89730c5a0f943d486b10f6a0a8c1548aad16821832641c6bb0aa2153c6008c7f8d762b4a600c2c312262e041a58cd30c5a2d4a56ec4fd1b2e260238dc6bd0ba632d231cc5d109f62e7227ec689066613f428f867f058614ac63f898289fb153c2a882d30a3e1aec30f86b10c72315c1d782a309fa04f666e813c89fb25ec27e85d30ba2300227ec64f0caa17b423d867909f918e630f8ba30e3618e456e47f1881e1fc2565c02712fe147c01382d313521414013896116d2336a549c6811525039625d80e488370eac20d42618c5e098453a8acb0d5e155404285af01460aa42f58d2508ee36021e4c2f901ee03d47244029891a0f22012c025005103262f880c890c7026c4314bc1804a2f02441c4111905106e31d841a8bbf177c4414abf85a62afa108c4c1042129be3408a6e9a230ca46c741df8c6e077a0e2c5710389128e33f84a29a0f13541bb4d0386523af2678c6991cdd0f3e1e983ce930f0e240ce8aa68f3f026404d83c48127031c28e8de30392261c02d87d70f3e024a672c3930c2e1a9a66dc8791172268c4bf898b127626ac74a82c306961a0c1c588af106a20cc3db86fd0eda223c2b785711d0614840bb8d0518e5335e2fb8ec4852b02ac14a4cd18a3e24f2662c51f122532e62ff858b198a1632534c5ff14d21632013cd97004d31d635e8c9293ef195c24a84b0913f27d42d140278976009a278c1dd113d07860f0807d8bee162c2c68e8500f9009e0138963134a263457e89ad1cb23a2445788350ec61edc26c840f082213c44fb895089e3009c57e89a5131a26b47378e8911da25cc65c8c7509e127de47a88bd10fa0b244fb4cb9804e26044d288bd10fa258c282893d05862bf44d68e591cde3a24457883510661edc37e876d0a42017c2b7857119da02bc67841e18bee162c2c68e8503c2076c6d84c23973a1aec63884fe804f147c61184f1004e32e426184c1103a07745064cb9984613c4013893112ae19fc2608a0d197220a44e185ed0b1633167428c079d32301a65cc1c30eae285a65ac31d0ce5308e0138cb50a3e32e427d8c229973255c62b830f01c932d61998afd004e01ec65784fb118d32be60a851f191b25dc4c18931120e0e2c6968c95159d20c618d883098eb0c3c41880e498bf0c744184c579d4225dc4a28907146e312e5518afe98470c6c33b4c0d861e19ca57fc2c915fd302e1648d7d10c1245e1648a37120113c657e84f08c930c3c18c831b0c9113c625d84f1122e39724f0c6fd02b1245e4f08963133e26b472c85691cde22bc41a88330dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c1ff859f0582147c2058783124e36140fc89130b461f943f385c5173a0df435d87bb0ed22a0433987a905ee2e0408f81230a560e0c5e7459f8a3e10ac2cf895087ff1984013814500fa1e0c0c1875f07fe147c17889730b961aec31c831f0ce50ffe0a2807d0ebe1984013851f07fd167e2e28c2287ff1e0c4a883a50d762a04359855107bd01f603e8835028a198401383ff127e14cc58986a7127a0e0c2ff84c316ae130453d880487ff05143af807d106a167c3af807d106a0514330802707ea1b8441a83ff144614cc58986a712a2244c1c185f719ae370437f8b8101d224da1ffc87b16260ffa1facc7502890fae2e5858b07ea38220c1c75f00fa20d40a28661004e060c34786e5125e0fac49f468f83061d7c0a28661004e1b940c1807d106a24fc29986a707221924347892a830705142e6875f00fa20d40c1842b0eba13fc5ce859e8ebb22fc2cfc3eb0b3d1b8628f87aa8b3f147c63a89ac87d714cc46b8b9283071d7c0a2822300fa20d43e48661004e1b84086875d07d61e9c3ee87b3102e34ec299888f030613643508c4f19ca1a9c2088659072220021f5c661004e05143af807d0f9220d4370875d063a1ec443d85330d421a9c32c838307d61ee44f9859f03de0c0c62f894287ff254446f897287d71984013875d10f614cc6728183021a15d469d88590fca1e6c1ff888f09b2104420786f10df61c4c3c580f9018e132c28e83ea90b334ec08682230f6221ec299888f030613643508c4f19ca104432c880180fe1bc42cf87350e26080c00180f88f63317c40089748f5726b472c8dbe8ebb1e0c62f8eac8dc3088c44187ab019a068c42c87a70f621f743d9871f0eba072c69d8d090aca046c07680470dc21b042b882c50b3e06b459f48598f56248442c47ab922a14cc6df87aa91071e0c1be86bb1502147c4838b8090f725d446f8952902f317c4ba41cb881e205a022c6e10fae01140e5823287ff0ffc46f88d08f571a3c48046e58f063342073c3dd086101f63af814511061d7c03e81450dca1d7c0a2851f18ea1eac4908e9280fb1984013890f028a21ec07385c50c7201f2073c661004e05143af87830e32147c489837d0d7603342b28a8101ce03a45c083a5126f051c27e492187ba245e2e2815090f71d7c0a2887b110731d4668487b910605143af887b0dcb31d43d58a850f6e1d8c28f88f5135a39645fe84d911be104420786e512a121ee3af814518ea147c2e687ab10f63a4a441c75f028a198401387831106243e1be86bb15022084483c551119f0ea43594883910622fe35d8b4091071c6428f89130d7603344ec80e690f70f740a8475f828a1984013875f12f91146228865f0c191e0e35b8dfa8ebf24c463a89810ebe260c33d85330f0620d426083c1098639ea3c1c7830c2617dc66b8dc10bc61794306884789860a223c1c75f130631d44c08361162620cc41d8a730dba304c29285230f06246c70189450f6e14cc46e88650aea1ea43a08967056e237c52b89068f0731d44c0875f13062c4c4198a73182617142f684c1098616340ed881c8ebf0df435d8a8108a218342a886b280371304261801a8e4b06742b3471b9a7e232237fc5651a961372372c2c107220f2236dc3a90cbd077e0ef81491c09197e0a38b651d91192627d85d7118d077e31b825d03be118c2f5450f88c218d40e04451874e2c220a2c661004e05141bcc6bd08790cc623086210982282c0454145828a198401384610c4207065058e74828b114433080270382051460d855f031e064c0ca84fd06f226b44d2899f0ad20cc45b28db889fb0c145de830886f334a428f897d12f615a45b28379060a0c24189821a86f3229446e886506f225120a2c14508a333444984145838219840138145131a26b44d28981133e3964287865b09fa254426084c310322d3c371845116c913f629088f5117a21f41c8851d0986130440c81ab04be19243be883519ca1a9c30986150e1617940a08ecd06921e0c1df84fd033a1d4c67746559c2a1f5a324c7630f6e37fc42482f91d361362287c9811cb214844d28569135a198401383310986143c41a83c109822062287c4c3130214742b4898d11ea22f443e87ab0eae1edc6b586fd00be136416380e9081e1b043eb84c110322d3c182831509da132474941458a3e0512228c147196d0f066fc86a486f319ec160839113c105160e08d290cf61984013897712fa25ec2b4837909820f044198a73138617b42618e7b028a097c1d18336878319ec5678b130706184c26186e310390de64bb867b128a0b046308ae883831984013837d0d762a0457e855106f20702198c98d134a254443e88bd11ea39641c882c10cbd0a26231825f010d093607b80f5137d04f633f8683135902d634182c918c5009e013813d127625844d1897f016a010c12685690a3e267453489a8849b262c4d58e95134625fc341838b115e20cc41a87b709b2223c290883b0dba1414207876d12fe22e447888790a3a1efc16882cf0d821b243eb8725069a05dc1988265049a0f040ce89dc8443078c278824704860a8411040b5804e04f449d80b5064e26a2005c1a315fe1d7c00540b59cc2009e09e8027127225f45b98eb8804f04f414480b5027a15a4013852b0a1e306c5d6864916e611444cd85c51d7619541878d6309e211f410d46558cba) (ReplayFast.packedGroup 6 0x1a24042854f06521a6428281830cbe14d60e58a51150a21ac007801300220dec14585090f8615a43ea8201138226f434388ba88a3075435a81d506730ce46e441c1810a12d40e0863508a107060ea8085096a14d430684610381153e5eb862f0752028c40b8e7480cb1bbc3eb86c900ca03d46ae4411801e00ea145c4110515152e16089b88a6b0ea435a44e5841e13921e4c10112dd0a3601b803309be22a2032c6f70d8203d4032428b8a621362108c0370066228c45441df87ca2982042c3c9096a021425d8eba810b12d426a80850422077c0134211810a12d41e481d50a0a077c29a862d051a397428f84d5051623d443e88bd12c6254416483850cce202c40488150eda271c3d986dd163a0be42848dcf03fe03d44ee89e10a6205de37b86f10a3a1c9c3eb8177042114d626a898112ae18b41468ea106a2219c19745098a6a3752042c4d503aa35bc156808d0122210405080848793075431689fc865718dc1464211869a0ef4132832a83ab12d42a7855104222404040800f002200fc0ea874d00f90dfe2d9879a83ab15442a782110022240400784b51d4e08442a7855110020f6c5d480111202003c3e18777005e152c70f84b50c1a14ac1bf82f1023e36bc19388210586199c1a5880b101220544c381d515621ecc36e82db09ba13640638411174a03e41c3870f1c2a31da1bfc54f0aa2152c70f80111202003c3e18777005e14ac33388090f66137426c8411081e12d4306886b064e20843338809138e0b041e480f701ea202c29088150dba1ecc34486990a0a0dfc1c685090ca92006108854f0aa20044480800f100127ee040874c855300cc5d2421184220aa460045bf88921dea154c4b500fa18dc2a8854f0a960ab415487dd0e9a17ac2df8c2a842312d42a585011d7612d42a589fb03be009c33384b50a56152c0ef89fb004e14042a785510a0a281c1d588090f6613740748210940f0cbc75d83331cba278401b8411081e199c4058809102629444e387cb150a313c503432f92ee26044ab894506a219fc750866705923b2c4058809102a29cc3b689c70f661b7447d832d065e31040da8d0502dd281e1bf860893f712d42808eab13f61004280854b0a5612d44f0c9e10ccd27ee31b85510a9e152c4068c25010927ae4ab8c571301278640487b309b23aea3c3c9610f5a256232acab10f7e1e1c381807f02fa147432a40938126347a420c08d01221f745eb471b82322312120c04904810c8e38d88cc847f0c8c11f45cf8b9e2102372c5b50dc9266e1118b4c8db71b6c76347f18ade1fc20bcc24902f125be186830492cf013c09249438cc627ec5ff4937933e24f46ca8926810b18bc49b8463084a1d3404282a714ea190c2f249378c66305c1548a7492431aec642490f8c4a2812483c0a5061124062a785510025235e27a8a98917f312c610488396ba159a43dc4f91b5121be17c8aa31c69078627a81e08a1716e42854859884a1e6a1fdca0d1946079c03683fa8c77083c1898b6d177d18ce31985ea842701f412c82130aa20ea45eb450b8c4a3782109c25900fa142c2a5854f042616fc31d885910dd18ee00c8011084a18ec616486f84b2142c03e854f03be004c400c081007e1d32109c2590a16153c03e8213100221660ef800e908f0c6c43742138022399c31d821290030964285854f00fa077c00987aa8a17096403e875d0a1601f412c875d1cea18bc051475d874e35ba36cc41f0b49142e40b801086030e444a842b1893a12842d24259860201f43ae82b1003212ec28582588563130c18084c109761b6212cc801002209641a387dd056216fc2128c2c900306545b242a1854a0a842d342ab854e0aac2d3475d860201f41908091011e39d4285821519790cde0358c0e860320041bc807d0b720cdc1c183010c3a203412f870b102e169c20085e502822d3c0f785ed068a0d2425d8e5f1d76211c299875c908f39644a8893d09b22ccc4244801866e01f42dc8e751001205e23086311415201624d84971631200603e8ec90fb91f9e26084c30f551f763cd8085140e169a3d8ce59131a25446bf84d88f5700f401f85aa866f12ec19b807d098618c426086e301150cde19d84c300fa197c26083370b7e181401f86e30c660042302ce310c090cde21286050c663a3a109c5a7042606fc19b8de086772d5c301845d06761a523d3c313177d1e6e2d58b210b491e0e24d84970b49127e2d3849f0b55175e2eb831d164d1d7e1608c608ebb19ec3528adf17d91bfe00c8ca28dcb163c142858a8dc326344d289731226249c6c289508d1f21c445888e913a918e632b864d054a0afa304c58912a108862e683190441167e50e808514f912b61898bcc80fb12ec03e43ff820629b201dc03b007a0c1a198c6bb154901f6330802700fa0cc4180c25f07fe390c3108011028e0d1418088c28663130c330802700fa2dcc19843ff8c460974721433189820cc404480871d1d0fd63048bc887d7077463e41e580d2079427141458b9a0c6423e41238bfe2b9203ec07d07ea3aea03ec14500fa048a0c1c65f07b5048e63a8e5c823f02043c48ba110d501f63af851f0cc2009c0a2807d023e184c2fb8cd71b82178c2f288471701047e30985ff023e178c2f28e8504ae097c256411f8bfe0faa03ec661004e01f44878661004e051403e87830306)) (q (ReplayFast.packedGroup 6 0x3ae00d830f024a02cc072888b0b722bac27585030212167c1838627042a1b6401e40e58a9e006a059c01b061e2a2c2dc8aeb0b0a02cc279884709821f9c10a8af88167006c1878a8b01ca161200dc5b901660c645278a8b003613ac06bc4bb0b09006e0598319151616e4527801b108e13e42c284c109861eac1048af8803702cc18c8a8b003625442c4851701ad006e2dc80b306620c6454580eb0036084c2c2401b8632235c0268c8f003606dc48985171216130426188028037263428b801b130906de08a8449028b14cc5ed8ae8822b26b472c8d9081d716e4059833106322a2c08a88d701d6013464741159d7627ac199851f122639640db40eb86322a2c19880eb135a263c48a88bf12c903ae4298cf101d625642998bdb15dd03ae678867515de2cf457f40b38b72105c5b980b3004e248435d8b9d0c4a29dc18d8cad01d6009c330851716622524485891f130a01040d180f102321c543d98a050a562ca2075c913124e25444cb8973131a068c6f5804101e23532059c41716e602cc69c831b01d6244c4938951096626b40d183911cb2263461880f11b6e2b3c3bc8715106a0f0c08c8763044e0bf2075c0b31a720c6c5b9851701d604546da8c43133225244c2890b02962f6c3524115896a105a075c4b3082d02ce20b8b7309f213ac27a814503d20a0c27a84f9098e02cc4a989290dae24544ba860b0346010408c8715138e2bfc4b2811505d902ce28b85950166035e25a89488167148c29284f509d613e426382d3072202cc47088a910d2247468589690082035c2b0853701d61df461b8d37056a3b5a075c04103461c643b18797023207c42198cc1082a03ac1e38c5a81af068c33d86a5106a1c64759811a81670e4433d8aef0a6620d441c883b0e321d8c3db87cb0dba21346278b2911fa223448281f1186e344c37787090d92035c16680f51a0a02ca141c913124e25444d68e59131a25cc1c881a3008203c46188bd083d3105c27584f50b72049414180191b5a07a420f806d050a12c430e865685072be446981bb04fe0a145dd8dac828b105c27a84eb024a16e40a2866d086a0b8c141888911a610e600c8af8886b105c0a2866d099a0baa218c01907a236b20a2c5b9082e13d427584b7028a203220bc417004e1aec5698584882f365c09ac585097604d411ec21306f2161209acb73026a211c4f58cc513d60f9475d8a2319e214cc56788350f6e2ca430441358b7204d418d8a8b1cbe3aec67883e50a662b3c41a87b71b3504d609285b909fe08f421a89eb0a3e25cc489892712a226044c682170082280c09a8430828b1094248809102890f966348d03184d0a864598984842f25cc1f2899e82970e444a441458c4e0a02092c12503ba330a092c5b9028a005c21c82a115d60c3c31d861d0d9e33ec20b842107a2107c10b84ff009e162c0a581250bb90a860a282a10b72021432f86da887305141f8891685430f4448b41a59a0631020a2c5b9028a06943548c0d0ce21b6c15084f508710a8624884250542086424f44398b7205143548c0d0db619c457b81a509fe10e448b42a185421b7a36dcda701091aa635e85b90f5612e426185848d0f024415f437f810a189c1bf41a58b7212fc3d541258202069406e81248cbf2a9431e8d768caf169c32882a10431195670383408c1b181c5bf460b898e13e46bc86d68b0b33fc624455f8a2626022acc361137515462e086728a9f170431d453583261422287c6d30f22137426c8ba5000a104a284c559004e157a24ac1d9040e090a228c2b5070e34da224c4b70972203a220c9990677145c4d6412f81c60c6c27c8ddb025d0a96206858b01220a9419d864c881b162c24a865706771104650432f863a37ba13ec51313050456060827d022a352c522427d933212d412c4205840a1cc439a86c500fe14c420684d884eb0e4461a81738ec605620b8c17302e20be20eac983149a26820c1c5fd114e193a0bbcbd707561142013c4b5004e0754487807c8297004c42c409387ae1092047c60b0ca102162d885a4804f12ec0ea84b50306023c013862f0d5e09d40c181d5096a023c0138bd709820e0c31786af12c20214228894f05922da44d4844902961d84581408f830612d404281d50a0a0cec0bb86350d5e335c13a8585011e17b4333880b14e63aec508898111ea21f445e89a512c6267c49e866310121ecc40889f310162ac455688130ad20b0c1a5809284eb1184504827d182e10642d3417783aa02140bb84b5067607041d68e8e82ef12d419d81830a0a143c75d8e5d04ea0ccc333880b10122054528876d138e1ecc36e8a850c120a34145850905920e1458e81cd1b9e0be4100817684eb260419789571d4209d2287c4b50676060c04281d517ae18bc35783830982052c2d381ef0666199c40489c7188218220a5c62f0b7616f432184250bca1d340df82188127148404987f6811f118431a808f0bd6130c147814b1cc511465eb862f075a028a19dc1d516d1060e04281830a1e1b6a0c1c50f06760ea425a8183010a3a3a19dc1d50383187c35a4183810a07540e0850f0306387c1d4833a83830bc41d2878116ae047c22e81470a21060e0ea8451030637ec354833a8307114431a86130382075434480850a9e0ca434c85050cc608444058811101227cc3d98183075214d41ed418383aa) (ReplayFast.packedGroup 6 0x15542a9802e810300cc01a83ed1131010e350829d0d4900fe1d6800e80771b3435884a10d65004e57c83d90b55004629788ae801f00ec71580110026003c01f801d13f60f6a01dc23b1012292401d861304ce0a1201dc01d01460f6a00ec0130022003c3c48081005e206c52f8013001e004400e8e2b00761a043f580430022004c00784d5003a38ac01d802f0d061fd434087eb0cf6206440d87890102142419c8308807700e4763801d1c5619ac4048a4904f100be01c8ec70076214400e8e2b0cd6205436e8809138e292440889f30022004c007803f0f861ddc017878903f20e440f882fd1b7a196c32e82cd159a047c35185a10a56135c0bf86171c3e26f437884e70d8a1c4c20280fb100e13a440e8d37056e31da08fcae10c2a12242d1401d80723b1c334880b066a2ac40098011001e09643ff856900723b1c01388e70076214415a8821003a19a40e782d90f7e2044404868514f2271c3fa811f03f221241da822c856b17e401c8ec70cca205436e8809138e165415a801100761e242c9830d109e0204184838314ba1a4215ac03b10a2003c009801110d6218457287f484b30044009800f04b20ad440e425984b20cd61bc8b8084b300e4763866b10121ecc3068807004e239c105c46906ed00ee01d8e2b004e239c10585171701082e01d85011c55031629e813708aa136201dc0391d8e199c40489c706f6196c19a869d00760bdc007801100261a043f582670f6600fc04080c507b6166c26c80438976387a01dc37b001e004400986810fd60cd434e80390d32099c12c88150dba204c3e58613007e020440d85af008617e401d8311109e068c1e1820b0acd0dee4048a4904ce0dea12cc0130022003c5c082590cf62024524837b80260044007878901022b343528a5f10350cd61338285106a2a8411d42858f12004c0088081001e1a9c1c183910612206a133c0130022003c12cc5330a5e0962127c3350daa099c12740c58b7a031211dc0390cce3b1a113c4b500f900e601c84b3082100e60088013001e0dec70b80130022003c1bd8227100e174401c803f09ea11341fb8a771c56387c11d828510d62bcc41a87b71bd6145c427881913a21af421e89c886f70a144358e1f0022004c0078227100e20741bf84fb06f6213a1bfc0110026003c40e803f0072089c40385d116fa0dfc03e8bfa8477089c40385d10022004c007803f0072020411d84111c3e0ec442784fb0cf2175c325844e8823089c40385d10022004c007803f0f12020450d84ef00fa139c5ce855c87630044009800f04762074142886b06f7093471582b5804e2fea126c0f11b6e35fc447423b8022004c007803f0072089c40385d1050a21ac27a8a770966113c7158e1f094a0e4429986491aaa213a113c0130022003c15a822706f60ec4427823b15c61ff211dc2b5001e004400984b31c3e00fc113837b06fe0f6c20585c5050a21ac11d8e2b049a2a7c3f287bb19fa385a126c1f90816004c008800f0f861ddc017865d0ae215bc6de87650ece17dc53c89f30f7616342d184df1bfa070c2b9824c87630ad425983b11c3d089e15a84b31c3e089c42783b18026004400783b11b2e20621d8c23b1c560a140a2886a84eb0b0413a42278aea08ec71582b5050a21ac27c84b31c3e0ec435e8b8115d2089c007801100260ad4259823b1c560a14435803910a22744701882087630ad427c8abd07b615a415a84f90966387c55e83db08160a14435823b1c560e4443d87af10a220840fc8a9f13ea212211dc2b5050a21ac0098011001e142c35d84b307b6387c205837910321a4c0cb834910420b045e987ff0ad208ec427887b10a22a7c0e78a14847710ac50180f10f721ef44f9876904762d4c17c4379804e2d4215ac0130022003c40e82b50b7201f4473851b0822004c008800f07621ffc15a85b907b615a42e98851050a21ac40c8a011c3e102c0d483790fe910460088013001e207415a85b900fa239c1d887ff07b615a4142886b0ba6214471586810a36206435e843d18161fd215ac411056a239a208c0110026003c01f880d00f90ad60098011001e0ad21d8c0110026003c01f837f00fa239c40e851b18ea2062171c5c5090d0a1617184b30a122bf4142884f0346003c008801305c612cc70f8789010228744108e2b082a10441d88818882319ec20844159c560a1442781a305c61e240408a1d10421af45c084b30cf6387c208c30907062b3c64a8e3485c7004c008800f103a0b8c35e892285c70044009800f007e0b8c2dc860487630c2421e83b085c701f447380110026003c40e851b1ab50a1618a8284856b144c40e428580260044208428387220b042ac427b80d2095c68d4279802600440078acf14de09666f28e1e844f174c4634135844e161403e8259151a21dc113858504b22a3409a807c844f12cc01e41e98ba619da01ec03d131902ce23d80b3050106de6d386ce822b239401388f881cb19f407240eb8a6614b4072c953004e2522059c4b100da0afa01ec913022a254200dc0b3096a006c18781250166039444580eb0b722bac2758503151624846da8c431c1611040db8b6d0746085401e888901c6203430e854507ae179c13c841904f60b9a0dbc30f1ac629f410a80e9111203040db871514921ecc3508be109c106de0db85171622244a0dbcb111215))) (q (q (ReplayFast.packedGroup 6 0x227a0aaca73182611c43b6838b0946055416188fb04d20d5c33f8ab105b60084379872f142e2afc0d987be8aef145c08a426984d2145c472426984d212d446e41b38aee06ca134ca730a36045446d807300e201443b68ab10cfe0d5c161838b05b6176425180c702721efc3938a1904d113262b682cf0de9047629084c91aae04720fbc1f70c2e0e4c54a47bb9b6a084c09e47b9851e02441e747b18f9e069a3d7c735134d1eae3d58d9707d91eae6cb8e5e8d271c7c65340b9861e1a4c05c47a78bca17a424d8464866f12dc0d389cd04be0eb423283370f370cfc1d183a1001d1e4607780ed137d1e263c48cf48ebb024404685090eb9182e5cf855d0c151e261fb81a70376163a3c0c3150cbd1dde24e8b9e8ecf34bc00847658c52287c64e45599a9a357a097c31b09f204bc2ac475f89d6161239ec4eb097633fa39ac61d0bc90d9e1f0857e852b0d9c3fc8d7081a7034c001829485570aac65286508e4b328c2c7858b037618f45c1460f87e21642041c06d0c1e020a1d3c6af0d620e9c142470f8a2e24f205cc8890fbe02e470e89ce8dff326c1da46f1921603344bc462b8c560ea61d486b28dbf0e545f945a18b420a6c2ce4553861a362a017c6bb06fa2e2401742858aa60a1236dc4f9157916a62de820f0b511b6659e8b0081770c4405d46d793660ce205dc1031361005e2a38cf8802b005c0c58014802f02ec0c580168d9f2b8430a8e0c8a870e440ac42618a860e54352403b84c200ea20bc499082d1b362dc8a388d7b07bc51c46a98386349a0c8c30f060628740c88d728d270c3c10a8303143a04260c881088cdb1a4c4ab8d9712c6145c33641e78376079a349c4c71b2e0cca33cc5390e4919de35d89d88ceb20a476c88351a6a18a437b466f91da35a430441e9862607a2336c4b512b5197e27c86768caf35d44e1464d92c604f401388aa8c97196439f4641891a0a4c37b437586ea07740d3462d9ca23b02314c3950fc5189e16380c705b9182e35b86b08c1315a422a4029999200a2302c6990f61175e3448a108b9f0b044374145828a30ca0d2c2f1034909e63418278829b187433740db8c5e178a043c0db010d04fe09f80868287050c04341498292021a05cc0b9010d029e0538086802f005c0a64015802a0532084c015021116fe4938a6b12e515562fb83ac873315542a98398865702440468509065516de4cb852d1319142e28b8c2886030c044d640398a1624aa017c02f119e00e22d9c1a31225167e1d286e28b131ea44b545738966161225cc585034f12e40d3413d827a30544b1456f96ca38a4505444384f6022215dc39d17ee1a9a0c2ccd5141d042e02782bb063613e45ac81850215069e25b808682e70384221412d82e6212206fc2c10add0366182812d0256036406f81a68adf073c2b041b78b6631c45158b410b66337427c8af7036e32641da456182b20d84602455d832a1f722acc0e11b49154627a83d88a170e4449f40eb81d6251a281c4f9065d13ee18c89ae884310842d244ef896a084a274c31d0aa10ea61d4800e89cf159c5ae8b28899b0ab410f44c39af60d1a25fc4b301ad12464898951127a2604421896287330ce43a28398891318d431b800e890f098425d84b30d6e161223cc0c10d590416082808688ef070c674403b94ea18bc5b781950a1200ec471849d163111562058b8f0f51113e2fc85e4885b1d944f98a790ec22ab42b481f9153e073c6a0842d147d11364258ab91a5911261c5895a8883003c284862d140910364b282c3127d0a9620682a50b190fd62e383f4886f14f4457443597122e8c5d5800e883f24cc62a8533004e24fa20bc1950a110a96152827f057d0fee39e8638863f10dc23c41b7994619cc18f8c53036e0fec20f8e76882b128428444118a6603a45a24405893a064c00743ed990e26b21edc25f0b160eb41e789cc87b3174433b40d58232046c05480d4876b127c2d58af91cee1bfa1d8c6210c46003a11fc5d5047d0eb62f2849b0bd10e6625e84bb06ff17942f5847708c90dee12f833886f31d7c5664339897e12f404343358d5e1ac45da8195001d0af61d08dde857713e418d80e102550a261c187a6850b1554007427b84be0d1213cc61707321a8a11cc4b9096e021c1fb85ce8433003c10c8320830f16dc23e408b88ee36040c3408989861304043c0870116022400741878bb61692035c06b0bf226b43208c3280d701ac13385bd0c3a193432782b3047226b413c818708e6178a13cc95312ca0f9416485bf1875061e30e85bd00d6193c15e806f047226b44d582bb056619342f285e3091e32ac007813b0cce205436e818706820d240b483c50346147c48a898309ee12e42698289079d061e1c18191030e0ef41e18361034624fc48a831701ba2f9211cc61d0b7a01ac32782bd0bca28e421e841880d716f430e86bf0bf2178c51c85a50f0608241eb806b04f601b413c82391c4e0a14212427b8b7a1afc2fc861d0bc628e42d2820900d607bc1338953135601bc13d8965056b0b245198b1c80d701ac3f38d80850b263c2fc85e3135601bc723847508e6310c59a844a84f3187403585fb0ca211cc3374267841e16f451c42598c52189c00742418a7a265a11fc241047d08ee52c877483e32564164894682ff0c3464f411f99b2287c6af40a38a7a2a0c66c402f9902) (ReplayFast.packedGroup 6 0xffc19c424196722b5a115c48304be0daa0ebc1d703e7365c45e41d7827622a428b81cd897622b20aac51f1179050e28b88ac827f329c446413b827622b409f8517117904fe08a8d97117104ee09d88b9004e230401b80330a661fea09dc595044d04563348b2b1a75044e02887b309ba03d45248a8f0d4a010c1798d4681e313644c2409d91561a144cb409b84be095c0a1813b08b601ba04ccd971329025e120898c80e7170431780730b4e082401384b880e716943bb860a80ab014400f803113a90146028809b11ea145c359405180a2015437388f080a30154478805100362332028c05511e20144464809911a202744708097013623d433d828900e5026604b809d11c2026c47a805511e201444648099072238d42e7877b0ef203c40aa8a49118a235466c850306a9027604d88f50a2e358204dc0551b2e23c2039c099013a01cc5628ace812f0144464805511e2170404c809d11f204542bb88f50d6e13a433988c5062618f44688cad11c201cc27340758d4a1a9c32d8bf880ab199c02a811511f2026c04c8813102a1f2c36e83c30706313c28b852b19c223d202ac05511a20e443328a9d039901c609f806e80ab015446680511192026c04b80990cce32ec409881500e62aa436e88e107860e0c6ec88c50236033425988dc80ab0154333809b0132027440988150f961b742b3879f07860d241c1855302fe2374470851300e101ce29680718a66045202ac8c500a2232418580970132198c4098aa9023603041ab82e880a728d40ec81a680a3044c478809b01320b9c47a8665102a1b740eb86130f3e0f0c1a8838311aa1b8c028833911c1014614f807100e6014c03a805100aa08ac479811311e2199440a86dd03ae026404d83c30d3e025c4088a790462166c3d641d780e201cc029807500a2015411588f30136025c08988f1053e0b9c47a8665102229e411881f911a207bc40a86dd1012292460881d7118a0e0c15388cd061a0c0a0ebc07100e6014c03a805100aa08ac479811311e20a7c17388f50cca20444f982ed039619ec557809b012e29e411881f310262aa42ec88850132211415f81190152135c360859d0e561fa42b485f303ae0b5c41242ed853e01c4039805300ea014402a822b11e6044c47882e711ea19944048a4918220e0c04d8097102229e411881f911a207bc40a86dd11c20c8c17688c486472d2415388cc85db01c4039805300ea014402a822b11e6026c04b811311e219944088a79046207e446881ef10262aa404c80cb02310b9e08988f1144e044c4788323119a0d5c038807300a601d40288055045623cc04d8097022623c411881f911a2339c0e1809905ce0bb418680c115562312191c22301320b4c20a8811102a29e436e83230c0e1e5220ac1130cca23c214fc11311e2199438d88f9082a23d41118811102a29e436e83230c0e0a7c348471b91f2105419388f4882b044c4788663082a233440a86dd10262aa44088a7900e201cc029807500a2015411588f30136025c04c823103de07e446883c307060c0c184830d01d21c6a20ac41510291c262fb8bc3145e178c23a80088dcf237403e851311c91ace25a88e48d1f013c097463d8a262372089c1131b2e23d220ac6dd054f0d843cf41138c7a2334038807300a601d40288055045623cc11181130f3e07341a483510706235415388d1072223e401786bb0d661ac43ed8414854f2c3c6b181bb04360244153879a822718f4089877c87df009c2c241138f2e1cec38c88cd00e201cc029807500a2015411588f30136025c04c8ce70462070c0f781f911a20c3c50e82eb01d2030408988c5105a2d241f7463d84460b4c1b0879f0efa1cec19183610f3e1df439d82e30386339a261c07d0b09127e2da8c5d0f1218f456d43558426239215fcab7012e026408d429f86921e7a115c09b045623c404b8355053d08ae00d849f0456330c474422b919a0afc47a8355147207bc115836114f21dfc3cf422b839e026c04b822a893f088c41381c3057e23d446683550136025c04c83610bb20f14478877d0ef61cec3ab855d0456018446a81ef11a2169c24f85ab0f362ee426145e78bee1cd22ecc665147a339a235cce90bfe162c6038475103d0afe6cb88f106aa026c04b829f8cca204453c86bd0461060e2f2864f03060a7c15f435586aa16e4478435580a60154038807300ea01442d8868f044619944088a790646339c0e1835706aa0bb21abc3490cca2a743cf43558182025c04c86691016204c5288aa90236231407088dd0dce16ec46c435382f2296a134c5f70b1a076c0d341b388161ecc501417981a605540bc8ab106ae0b0c16d8afb12520d4c449802304d229cc4f888da82f306cc111817915f506ce558835482f3008c53988db0cfe11c413482c303661efa069c51714e619fc013852510da1a241ab85850bb222dc26388db08e217b4134876d15620b0c50b82db04e61bcc37787d70e8e1c2439080d31ab211ac1fc83f102f21e9a2ecc0270aba09a43b68ab114e619fc1ab82c30a2e265443688930a4a236c6b384710a3e1bb437986ef0e961d1c38482db01a6199454e8e368abb157453988db0eda1c9c2f68440836709cc39681b288831aec57e861f0d620e0c0ca85d90492179c24c84b308811c9e67f80270abb05543d542b185621572251c9e903f2)) (q (ReplayFast.packedGroup 6 0x2524436827507ff12cc4c2428385ae265c4368649082e24d4256894902960b0414183ff0d521bc2256c2d7132e37d463d441785ae235c2c242a58cc20264256890b054a105c4cb8509028a2612284c5c5132e1cf433844fd849a2612256c4ad09fa264a256cb41123e105c3d582a5072221b40fc82d7132e04b449a85c515ed0b5e3308098854b19841528099132d0a964a484ad0b8a31c4606890b126a1714338891f082e1eac330886d0a3e25e45988cad130a310c16b8c130bda0a9216bc67b06c2068c29285231052208c41587570f6e29243e58d591a26010c36f8d0d05ae05521bec66d06fa18ac35744fd945613cc0db445588aa2612250cb3112f10f7e1d286b109420ebc1ef8193031e13f220bcc930ae6105a158c2b116dd105e57e85f70c3e1ac420b85e285630ac453a409180c224d2046c091011a14222bdc1430e66080a214c3f7085102ce35d8a050166124c140457783f227a46de8383164a1eaa22ac1f908a9146e18d851a8ac320b4347412187ee20fc2e5842909a608e4090455383f211f22a1c3a5120e2b4228dc0e11c36069a287c6310bd5138e048808d10b102ee49580bb126504ae070831709ee01246ee812a8027069c2598215002512c631c89f70d0e12c2047c08f034d134603f875105710486090804a88fb2bcc59e8dbc88732e7409a408f841210e2034c069011e09fc27141e383c621dc18c8b7b09a20baa1d5c30b08f900fe1d5803e89d330bc0d344e79252004448c44e1878609b417344df89ee134a26dc93513a6256a26bc9ab1c7e2682251c98b1d2a14b4013899485eb20243d9881113e60bd426f44838b12264a23fc35f1b9911e65f5897c88b707340734113827e039a018c031022501460288740823b00c4028811c886b00c40288542886700c40288790884701440188640883b01440188674882b0144018862c81bf014401880de825b00c4028812c87ff01440188560818b014401880c487cf00c4028850e874300c40288d9c840b00c40288204850700c4028828284eb0144018827483a701440e940658062014403242a980a20aa21cfc0510fdd0116028804486d700c423f435780a200c4645435580a200c42bd432380a20f9a183c05100623b5a17dc05100621e62099c03100a204ca0acc05100620562176c0311b550b9e02886d085af01440188ba6826f00c40288136857f00c4431402b80620144015406380a200c4031402580a200c401242a780a22772146c05118ed00a602880310051093e028803119c508c6018805118cd001e0188006842300c436541f380621b120ebc0310d91073601886c082ab00c402889bc828700c402886fa827f014401886f6827700c402886d280ff00c4028807e822f0144379405b80a2016a08ac0510ddd042602886ec81cf01443eb40e580a223da05dc24d11fd02be4938951134a392c251409d860e042418140819d3a258203cc5eb09320dfa03bc09d0c9900de02880310eda0b244e28775072e31946e1839f091a319c03f80af0e8e093a019c67b01c900c60198030806b2ad41dd403380ee22e408a8376806301dc45c8081116a00c401988a5027e224403c888d0cce2044404881314521ecc554828d022e050c0608895006a226410786ad0616294c4588107006e228420e8e24806b01dc45c80e71182199c40489c7006a04ea03cc155027e224407388c1010222d401a80331012271c3d9828d017601e201bc031006e33da0aac0771a2d04fe03b88b9042201dc45c8665114a020445a80350062204453c822f038604fc44a8d431a6205520a1c0310066354209fc0e7118204fc44e8683101229241c586a50a5e073209fc143113200c44098aa90066075c0bf813e83af020445a83a10746003c211825916320ce20a1c0351012271c07388c1027700cc53f41238b86107436b40e7914a009c28988ac80f329fc44c40778246039c4548081116a00c4019803700ee230401386bb115a1b6c296888d09b61a4c3de407780a2039c4548081116a365c45e807900ee00cc41e80370a6619ec27087b50f6e29cc41a8523162604ec458801b0a4a22546b386ea8277365c45e8081116a049444a855d0cda13bc0a1412382462292073c1cd0a26039a091c51f03e5039e25988a48103075c45c813b1152039c46080810cce048c21a8898824700d401982d681cf00d4073889900660b9a073c13b1152039c19c812306220ffa073c0e7024722440408035006200dc334881114f228a44f9823115ae168c15988b10c2617dc32786530b8e2284252843281cf22340918895006a00c40198037171a199c4588811102628a45548117019a17242fb88a516fe228407381508247199c4098aa9006a00c40198037171a045c23c88b08103020444a82a7117a0afc45882ed02462272176c2bf1162020444a813b11520a9c45e832908d60ce431f81dd0e110afe0eb88b9006a00dc5c642a7854e229415f81d718f10b9e1c88a3305f90b5e408880913e6271c17d8e2c857f009c28d88ac854f075c45c813b06ed020604088c1004e22b409d88a90966229428d86b9117902060eb88b9054e28cc04042a783ae22e409d82a706ee2292153c69903ae00dc01a88b9171a22c435f82d3027622a401986671022204c4f98aa90aca2234144807b113a168c14fc6130672097c5e242898622) (q (ReplayFast.packedGroup 6 0x1af44d240af836e12d402e8099015e16cc25f803d1226263405989730b8a26b40f083ab061e13c400d89270b260104074855883c3017404c89ad097e02bc489893d0ece258c0db8509007906de02e84bf015e00f448985c5016613fc5758125927a07842c240af80ba171405789510f02130c00d863b048902be02e85c5097e39644d6898d016625cc1788391024a24f4057892711961eec566860511da20d420089a50ec6337c2d5412580ba12fc4c680b312e626b428d87bb024a23b44d240af84460bc42e284bf016601744d6893d058202bc4d281b7076a1c940f7843108fa138c4cb84b50dfd02be49e82c1044601744d6839105e212fc0598595015e184c2fb8b0d05c5088605482a883c301744d681e11301035e30e8cfa816702cc06b84b3016702cc092827f04ea088402e8c5f007909fe24f80b2844302cc24f8221061e0c4c13ac05d048b01ec120c5850426258a110c05d0166237c48989ad10fe2604092893d0b0a07861098a670cd902ce05984f500fa3122059c1e10b960f646fb842900fa02ca0f0c9a500ba26b44a881210c9220c4493893d03f20b0423e8227132d048602e803c8167161427a812080bb01740138a770b090236259898080e706ec10d405d8442263401385b70d76090404681e10662267c03989a51852392c2b486730cee1ef45c8831d0ed2184c5a9805c80e701cc046c2410442023412286e1075e187c05942458d7619c401384f90b090236312890f011a02ca120c9730442263401385b70d76174c2e285b9124e267c4d28c290ad2392c30487bd172207bc0fc871f0c26254450283df0cda01dc4b6893d061e28740748ca9122634742c242218c3e121c4d286bb004e28145c486b1074e0a1401f866d00ee0a8c4a8847b0ba61714493899f0ad2302a0f1c0270ae5078601384ad0b09071e1e9858a81d703ac017852d01d637b20d9c0c7019e116a075c0270f5613bc33681b301d6071c2e982270036107c2ae87610d7a221a0e3c4ef0cda009c03d801b044d06ce01387ab09de19b40d982270036000420f41b3896a06a6133807c832331ac6238964828b03046f940078cba0b14163857f000e0fa2097c1170ea102560e78a5480c3090c13f824480ab0d8c5b58824809f3164017c055123e00bc49a81e31322073c6cb899701321aec30f8afd0d62013c3368bb5066a0e94249894905020b0403085b90ea6264c4e38576809f19fc44986570ea633fc2f6876b088100be00d899303c626446cb899701321aec02a891f10da00bc2e8896b032219b40a2894915760c3c027890b012a1d7c4c2409583460d442918525012a1df43e483bf078a11446868389056e044a04ac40b0082068c2b487190f2e2ce404a8ca7094e2c142d081c70865013e02a802f0ba2013c6cb812f0b0905160c8866d005e17444b581e31322006c4c985691b2e265c04c86bb00aa247c0a281a91216102c5a38984832300bc2e8896b03c6264400d89930ad2026435d8055123e0ca45da837d0a560a141ef8455129100be0f189910036264c2b48d97132e026435d8055123e198457b8c0d0ce2242c4a481450cda0df4017852b08aa147c250414593ce308206fc1630579026633080df013236d206fc05501be19b403d822112f201540a2890b063615820a2c7ab03c626443308099132e006c4c980df0cda015448f886d1cd61fb40fb81198a6e14e429185250225037e3d586610132265c08c8935028a078c4c88055123e21b44a4814b01bd05163308099023208844bc8055123e24d40f18991132e195c2f6833682331eac1108979003605141878551023105163d5822112f225240a28551063612cc27e890a828b1eac00d822112f204662598b9b034e26141e08a1f0905015633080990b0a015448580c98ba6232a02ac145154a05144ec8935083a264c4a481e3132205140f0896b021a365c2e98997195a148c29289850542068c0d985cf0fa2208c3e287790e2a0e341c780c91a1a015408c414584ea24d400d8275126a051427d81a6828b264c13a8935021a235c02683190b460514259898505ae265c20581e3132215a443685d30d7612543d58c431b6a021c41b84090322185c120414587fe09d449a894905ae265c198814484eb09d44c9841d8a9e12cc4c28949049a173213ac4b3130a078c4c8856910da365c35d89970f56310c6da827506c2252464b831307060e4c2d1830308161024120c1ef048210722e6c0730f55168e330896b16622f2a152cb3b0d45078e15281e30d761eaa256c5cd04d1105e37181a6850712cc4bc41e390da1a6416b8db5132e078c48f84170b8a17641418125126a12b42d18948895b380c09686a303de184c67d428393260a0c2e2841703c6247c16b89970a361e0425689348bb3052c2d1c78118f5105e0f184170bee049465f88270bcd105e14182d70d32242c0f1891f132e264c20b893500f619b428484ac8b3b209c62245098bee0cda256c86d1292052c0fc812c882f0b5c34c85c50346078c4cb8417129205141ff44179326247c34c8661061e2bac53884f10b262cc44c28c4301d20104205811913be1c520f1c1e3050725e4110c2d70a3e265a0f1c5cd05ae265c34c8db515c6242c0f18313075629c449a898506c2325c1c18755034d078e1418ae3009a0b5c4cb8417126a078c11044179216) (ReplayFast.packedGroup 6 0x643718a0b04be399c03c85e51592190c3c1405d8132161402e895b074a18bc20b405d82ae0ca404b809902ae017425c8b5b042a0c8429a409981321ae453a40998132055e5cb8157042a12e20abc15712b62e5c4cb804f101629cc62685ed02ee1d3424b80da830305f40c084dc83ef00fc49a41e989da132c23683e101ce075c1638cc6835b0b0434d417b91860fe4274416995ce05a4071827b021d055e3178e18827704ec30c41538952052a09ac30d151202dc2d6410f926a00fc4ad40fb9d9e1e9a04dc2c11b8501c612e82570136003c22c845f00e102ae2f78108815315a43678414808302fc16582f6802b0cfc1a38373002900fe1a582c3065200bc4ca803f133206442248a5916f222bc54b8041077e0ef40ba84230e0a013c4058ab10eda0b6c0148ced0342068c68c404186960b0c3be877b0eae1db416d832d19da0a5c0bd80ab02a6010201fc329015214ac01f40a986960b0c1948157035a25241c2804f1016202440a8135024a2ac44e386dd0fee0b6c5918af51c2a0ef40fa82250152043c07d41ad805e26540f48353132d055e01789950cce202c40a81790dba265c41781e9129104d64ad880b02f2265c40a86dd1012271c558834b005e2654161803f0a5604d40f48b971292264c1c28125025a31bc2988e1509a20ef209ac95b05860d2c4058ab105b6205436e880914921db44cc81910892151c1de83bf19da055c15f80ab1a4100fe4ad802f132a06b409a8667101620240bc8a49132e22bc01f8998835b00bc4ca84d5035a199a0f5c123132506b64ad834b0586202c4048815156205e452489c70dba1fdc16d8997115e33344cc803f12920e145918af51c2a0ef4695822503ea02a407dc0fb05721d3c3894135805e26541a582d312920e14164886d130a199c4c3880b1012205455889c70f661b743fb82db16460ef40e18d0f03de06b411281f50566247c102823f0b1100fe35c89e50d7200fc0cb8934807f00fc1c1802f132a1ae44ad834b0cce205436e83bd056617e409a41e999c227fc01f41c5899625e20d4c23907ee1b942da858f0352079c30e8cf483530fdc0d381dd0b1d05c62f685dd104a038c6c441458ad22b5c2d0857a8273145c4a8413587fa27fa096c201071a0bda092c8150dba20244e3838f02e20efa090c5e70c3a0aaa00fc01f004608ca08dc39114b2219c566410b8a2e2692080cbdf050e1b0a077c391025903961308541027d024e3c18092819302a417c40c38bca329432940b9843a087c26682af0dc502be5da8b89050a0ea204cc3a5012f1aac01d405d88360a12025cb5b0671010609c872302a9001e02080971226192402e89ad000e012c00d893d0002090204bc0070096006c092407d84c2010c0aa4061840e31f2020c061015e267c02e8007008206a4493809702ca084c336893d058601f44c082170f7626b4744834b109621cc3ac876f13da0cb465982490bda1cd204bc041061e001c03e805d0f7602bc4d6854f097602244c680b9042a0c0c50e838302022a6c2008e248083001c030807d0036001c03082130cda010402e807a80c3001c2c24041800e161400380410096084c00d84908083001c261804109e61704003805d135a1eec40684010c090106020804b00c20cbc493406180ba001c4c080610426144c04c406180c2012c4a8866d015e267c02e89ad10961d4c4e3842f03de1b32030c04b003624f2026c5050b09012e02e800700fa157c04c404180ba04d2003c041012e13ac02e80070269010600380970241001e02e89ad018632c400389a5015e267c02584f512e601744d685330ad2102426a8e4b012e0134489887d0082249c2e9806103de0322030c31309aa0274030824303d628746b183830821032600389a5015e267c02584f512e601744d685330c1101060d185330082277c3e287370e2a1e4c66a8ca902362c1407680ef02ba0394015822e809701744d6853309aa02bc4cf8007134a15a404b887d0b6607a449381f70192012c3e487c50e762ce452489df14ca2b3c31486a11c96166c0aa85d10df21d0c575893d1d12292419483c1096e029c12881c5054d012e04b891300ba07a44938007134a16cc4d6853309aa159c252804b12e6392c02089df0e2a1e4c08d81451a01012e04b804b000e2694057899f0ba2360c57583dd02ca28fa064c5330fa21f6452489df0f9618a42058274800f032400389268193153c0644007896601744d68097018616cc72c810b0856001c3e887d914921f2c02186df04eb159c66a81e0818712d46d9400790fa02bc4cf80971226088c025805d135a16cc00d893d02ca39644c6810b09ea131c00380c3149211344b182458782069a0f0c485036d030e3e287530ace335439482d905ba12941af80c31b06039c1ee82ed0afd001e215865b0cba1d940f0857f0afa0f742378d83000e129444187c683c31f443ec8a49151e1f2c021856719aa06de09f8cca8217042c4a885b90025042e17880c98b72025c02e843909d600f2059c6d918c9025e06484b5021602cc18a8781096601746da89a5015e267c4d6898d012e17443378972821702cc2dc8780816706dc05981e10ba2042a0f0c92712a226940fc805d135a02bc4cf893d110e17442168972836f16e4059c9510cbe0c6c49e82c100ba249c4d680b3096a265a059c55308fa))))) (q (q (q (ReplayFast.packedGroup 6 0x24d4027880914921b7c4058ab114a221b404b8b2d151e359409f814303d21c4406380cd01f1012e04c806d02960e0c04d890b0206012a04dc4d5013201b41c88393006e24d4027880914921b7c40987cb1552202c558886d03462acc0aa81430e22025c2b2828d01fa0d746ac406d813200dc49a804f1012292436f88150dba04a44ad8acf0d462a5c4c2861300da2524052890b001621b404d8978814b040c19c8b5b1c662c6204dc1a3162a0f0c1ae8293049d01b604c8037126a013c4048a49152e205436e86df138e202c558886d0582026c70a815500160a344bc4037805e265451880371216068c0178995013221b452486df00da0e4c05289970cce204c40a87cb0dba2acc02a813f0232149466a80e6814b0264524806d070600dc094895b151203243508613016e02941c1812912b60b4c26d836f0132052c1848be3151201c46d140b780da0e0c094895b15120b4c26d8037016e03442d640b7801602da064ca4900da0e0c094895b15120b4c26d836f0132052c01b86990192046c00581348237310c068c1bd067103261748305016e062c42b406d81321b7c01b890b02521a9435180c900da265a064c1a3005e265404c886d0cce219c40a83630dba0f0c149811880db068c017899505a61a2433388150dba0f0c1df842304da1dcc0af8368806f0b4c04c80371292052c0368689001600bc4ca8129013221b44bc86671012205452486dd159a14842b1851d09c2046a056c1530e0a02b4068815b1b9902b605680c882a71c3409f8cf305360bf2036c585005e265404c80370296341c0364037801600dc63d8996806f0c3409481af12b5000e54b82c9006e000c1184129805e265404c838b149600bc4ca8129069a0e2c34c886d188614e429b85630cce202440a8a490dba2de41e1829302aa0a3414141298716296443388ae821f002c2c24099801625e404c89350a3e265c193899881f70c9c4cb40d3833a06041df409980f2265c01f895b1bd2266204bc00b12f1024602d8c9080f3002c67f405d858e075a005c00b034d007619c825f075900566b68e1904ba0a12005c00b003a00541938934802b002c00e803f1bd2256a005c01d002a002c4c9802f132a199c02e8809138e202c5588997005e26541c1865b00ee0e944a48c6f05ee247c0f78c7d03860764048405d902a1b7440487b3132e00bc4ca80150706002c4c9837700f226442b4805d1372256c16182c9126a25241a88a37077e219c485819909ba120c27b830d01d204a203cc8150dba202c4cb801d002a0e0c04b895b01a601e449a81dd02e628dc485409784be15547334079929220244e3880b005e265400e80150706002c4c980d3059224d463782f903ba247c2598a350541017601789950016264c40a86dd101629cc00e8015070606ac436825f1cce0e9431a85e51d9604042f6868b0d86270c29183490386074c4cd8934803b00541c1800b132600bc4ca886d1332007412f805d132e36d4027880b1022202453989f3149230441e08a970c2614e438585e5029e17b42fb8bed1322105413886c280db00bc4ca8a911309017600e825f133200541c1800b132600bc4ca804f101229244e387b300ba25241bb8b9b00ea136202ec3a30762113a00ec02f132a296400a8383133206440178995159e0dda00ac01d038200bc4ca806d1322002c4c98015132e19944048a49101629cc43689991b6a3944531837717362b3c1e0835712b500560398b9b009e017403989990016264c0368991102220244f98a490bf21794457861312b61a9c3ea801502a50176039825f00ba256a039c6b9087a065c087406d803a00bc4ca806d00e6256c01f893503ba01e44cb807702e21b1c2c640798bfe01e2039c06d0016006401789950dc6097c5ea8b650c6e12241a481631c82177407d83f902f6164449a81c303b601cc0cd8309129101b600c805d12b61b8c5ea8b6502c6177407d806d07f205ec0a8863f1bf60e0202ec99918d6017203cc1dd103e0fe45e1405d805e2654194866510122924259898508922b3a00ec01d0c3e017200ec01900f206f4371895b003a12642f1805d0d62025c22b868d1c1e07da04bc5ed12b600bc4ca899700ee26d200ec01d00bb12cc2ab401d8dc6256c00c8079037e096c0058993003a064c18489490592063c0c4816d037a14ac14286b1130a01742f183cf033e002c4c9802f132a01dc333880b0b22226c4c8405d92b60b240058993035600bc4ca886d0bda01744cb80770cce20943f8880906b60d644e387b30a46019202ec2550c06115c346816902d5002e00c81570c5e01745eb8079037e096c3a685a706420a14212843b001501760ab862f003202641c181570c5e2dbc259805d012e282c7088c170b4d025e0ab862f0032125c1bf8425079e06fc2d3800b801610fc269405d82ae01744a4802f132a1d340f7866b1012271c620809712b5055e0ab8383005e26544cc8667101229244e387b302ee25241bb8b9b09b22b3c35384010cb6216a0bbc3771736136435384010c262c620abc99902ae2524017817712b626543338809005e26545248b0106ed05de30e86e282af2d6c074802f132a0ddc5cd8b2c818314e44048a49138e370c17d409980f206540df83210e89002e04b895b00ba2524060802f132a00fc49a80e11216002c1bb40978c5e) (ReplayFast.packedGroup 6 0x37e14286ab17cd005670c801501be0a12075c10b01d622dc4cf40eb806615a44dc82c1027102162d0861a80cb15ac2b680648107187c2fb80830f9e069c0418de907dd020e30f85f70bc603ac01380830b8e16343dc81508107187c2fb85e30106021465580fd01d609dc35c81030cc620243d980270a1601ca081c02700e6145c2db40838bee187c041861f02061ad456e85f70bc603ac147858d0b22171c2598e848207187c1cc40fd8c3e17dc2f1802701fa11cc2478cab08ca171c0e340fd81fa03ac2fb861f0d7209da07ec0070127009c03b4085810a16c404940eb8bee34ca03bcc3f135100ce0198db50c3e01da038c5e500e2178a03bc03300ee12e206ac007135224dc4618ad11ada00540b0825d05d2086c186854281a3196c4e54077806600bc33e80771b6a167c4a886e30f9e17dc003803300ee00bc33e89a9070617b432d8659133e19944058809155a271c2be82f7038607bc63e4033804e04f401981470982052412f80d10bd615e43e785df08c22d3c1d940d1804e04f40198147076100ce013813d08860344013813d01d6009c09e80d1069202245b280d5070600ca075c36d0456022206aca0b16ca11845a74033804e04f412f803281a3009c09e80d108ba11842f085db068e0d1469283830692230c00783a30067001c013865b011200cc4d4893d01aa2542019c65b0cf600cc01f893f01ab199c4048bb7138e275a068c511004e04f42b78088817716cc0c24047800e26a41118913131a21f401380730b6616dc33388091026205428c85150a261ecc55487cb0dba14fc26e8bb30776159c0768401017626943d4840f00da12ac4fc87a10f461e9409f81cd0e0e1ba42b881fd049606e402382c501a902ee31285a8816f001c28b89a88133199c01f401b804e144c0394007816e16e400386bb0561001e04c866d003601ec3d58d97000e147c04c866d003602ec49881791066145c457802f097603aa05dc0b70a9e02dc28187ab1b2e02ec00340b79b2e02da05dc4b30036026433680eb0176034447740fb804e01ca00dcd97003503c625a802e8037006c05bc227016d01f625d807c812f12ec04b40d182f220ca066c25d00ce022c319400b896a145c00540c9804e145c03940b7812e001a04cc23d096a025c6cb8006812f145c017407d8a2600ba03cc54100f9016e0ce8395077d013e3368960807f1eac4d540378cce202452481cf09ce00dc13383e514de01aa01bc80914921bd42b489a71d2e29ba017c037013224d401f895b005e264402d825f00f2265c027880b1562196c04b83491c0e0b641fa81a7038633a45e18e85182e37ea04bc02f132201e4517899680b701e44cb80370bfe026449a804f10162ac432d85e90bca126c1e78bc30b16070c16c83490c7e2892017c0370cb6026449a8079132e013c4058ab11b8e00fc4ad85f9005e119c704402f812e25ac0178995006e026449a8079009e202c55888130f9601cc4cc80b7155220243d9865910da0e7c073811700b636543a887c1123e0324078890b019a03441ca814b076e04fc1448bb3130903c6191852881a300dc04c8935009e202c55888130f9601cc4cc80b710da039c4b580cd01a201b433c813e81a301cc4cc804f10121ecc52485370d4e31b430a81eb130903360398999009e202452480cd1292099c144899318863392066c0731332013c40489c7149200dc32d82bb025a07ac62140c9923e175404c8935009e205436e8809138e202c55880370cb60b6414881c30346242c02480c9077a0acc15c824717d20c444a440c98346242c0ce803700e62664027881113e619640a5839304ce0a2409f899314ca261205bc65b17e1025e01b8079009e202c556802f132a21b404b80a58cb2148428e87d3183209cc1cf407380f201cc4cb409980f2265c01b80991b96064204cc07901f501b60848b66806f00dc087404b8bee17945bf85e3195609da01bc037126a04a404c804f101620245568ab114921b7c025899314c6353c0aa874300da15a405280b7058a07240dc8de304a102de04c802f132a00dc49a804f10120294436880b14921b7c02589931a9e01b42b48b8d016e2614531815514a22ab437a82c703e60f1c2bf84b305aa071205bc26b054d029601789950096264c0368099006e24d4027880914921ecc4058ab1155a1a2443680b70d4a1a842cd800d014a03c2006c569058a00340e480bf1bc60574521846f073d02de0368037126a013c4058d6501321a64621802f132a012c4c9806d0ad200dc49a804f1012292436f8d4f14c6055409f88150dba20444f9880b15622ab4436809b014a11fc39f80e6814b07bc01b804f1012292401780990096264c6a78a630dbe0e0c0a583910af60c24181822303f5026e2b48de302020744163869f148607cc1e38ad880db02640278809149204a44ad8699132201b4621809b0d460e0c2ff84bd0672007437183db139a18fc39c409b813226440368699188604a414f895a81070dec2f2406d806e013c4048a490252256c04c86a50d420e0c30983c10bf217946d180710682381c23a8c030b92020a025c037009e20243d98a490252256c04c869900da0e0c0a5804b18861a84309809b1322139400584c501e2167420085a50bfe16d45e18e850bc5026e04c86990096310c4c2806d07220e4c0178995006e)) (q (ReplayFast.packedGroup 6 0x3d441a883b08061d5c36e81d71c2a145423f8114808b03c43408b9b008a069a003c685000d03b652c801081d314bc3408a59183d024666a80908103199c1a586851016001c2c3402f805e051c1d840658d020912022ca59078100261938dc9001202040228d07026603841b7834900ca0c343338809102a29243d986dd01e204941c180b3060a03a452280ec824b29bc1df8975131e06642348a45134e03a4133896681db263c457895880cb372400480811a0e0dd4233836f06920f9407886671016202440a876d1492271c3d986dd14de0ef444089a112a625944c782c9024a1a141968519137209940324045864e03c46e4800902fa12cc215846706de0d24040866710162024409817b0f0a29243d987cb01da01144b2898f070e261c05981a3176606dc2b3417d89663724004846706de0d2404081a7035603c433388090f662924405878502f603b40be80458d021f841c5804509162fbc4ac417d92ca25d44c783870a5a0eec5228d13080e040a0bdc809102a292436e8b1501db24244818437122901161ca8393071605544ac879d1abe03b402241779482160a0b7c8050a1d02ce296852f131d02060408dc906920dbc059413381c205da059c327009e00fc1c586830966018c06d8acf106a20ec3db86dd162e011c0b9830d034e13740dd889681030c9c2fc803f019205ec070808515ca207c34a84b30102013c0bb834900c6036c3418d11016620d4419883b01ea1d8c3db876d0dba0bdc36a832d077e0ef40da81a104ca04cc0b7417b864e00fc0238085049a12cc031417787e6137a030c2d3007e347c16f8b2f081a0b040e1892900c2254a04ec215013905c605085e482d704a42f4402f828204d4385802e82d306340754135826a178a0b3c39d0c2e0804152416383b6082463e416184f602220afc18b061101a60348651046a079a0abc3f10b1504ce039808b00c6344c28a8132810f183c043413d8dbe2a5c0aa4139827a04e40074037810a0e5c1948037183d054e1df81138342067408941198232244a0a7c98d0f5a01da0a5cb49055a05fa090c5b1024101c63e7807082931414232402f829200ba0a0c141005d051e0a3802e827b153401741398a9200ba09ac463005d04a622e802e8113022401740c5897600ba032c65d00c9011634080c4803f007c0224035806a01da090c5f70241046e32c829480f31a0403c40e58d02039208cc5bf00ed043e3318052821724dc03b4021804206ca081c237086503fe34082608047008c0e9408f8966023a07ecb07011501ae00a806a81f30f4418f40eb8a2200ba06fc6830d4900de1a58770800f001c01b40dd800e135a06dc00709450206003808081b3001c3c3406b800e01aa06ac00710bd03260038444815f001c07f40a1800e1d6a049c0070649023600389248117001c43c4085800e253a041c0070d7d01de00389a880e7001c4b84063800e262a029c00712fd0126003893a808f001c4884041800e268a013c007133900960038eaa802b009c2808585000e023400a85010106009c039810b008201dc333880b155a2bc401380731c1603240124041804e1404046804101260324023898c8083001c013850100ee010401380730106140400a808d0216199c40487b31c161c3c0648035148a03ac02484f701d20c4406c40418106140400a808d0082014c03140359c9600d2031c02700e61404041808d002a01040498e0b0a2e011e01385b7008e244c3318dd312a10106003802700ee009c039810b0cc6202c5568af11c16145c012403b881e02140e540258cc620243d9853b102a1b7440889f314f2202c5568033133e249c28c8515077629142b4840f137202c4031802502fa2f7c1cf402b800e26a44b1899f1912249a00ac0150c3e17942808027005606fc25c402b802a036c28080a10e9a0f5c24b81e30849005601385fd002a00ac01d8643011628e420c8a08805700542a2814f0bda14040418033004e01cc0468041015e024c28b8963133e26342db89a5008e15a43318943124e1b0c4dc88090a2a0b443d987c7005502be003802700e6020c28085ed002a02342a280af00ed033607c840f04221c4a057c0410a2e053c0198963133e26342db89a50cc6250c2b488090d8626e43d981c305860b4452287c7185211b449e80e900560c3406e892717ca059c17740418082024e0038076811b14040f140418066199c405851712c6267c4d289510ad2109a00ac02700e6145c06a80af0c86187c2a2801513de024c0a785fb0bda14040418027133e254402080cd1349010643e80330ad219944058809102a2ab44e386dd0afa2ffc07e893d1186037c35a838300820a1c3df82cd0742023207ec665101615a416087be81ab024c2a2814f0bda14040418033004e01cc07e80d50a2e21f44cf898d12a226944a185690cc60bd436189b91012205420781b1059a1ecc36e81cd148a11b4179810101cd035607e80930a02009c039810f0a2e14042f680930c3e38642cf832b02062d7c32386430bf61514041899f134a250c2b48e4b07ba03542258049008d043e28b803482070e940198405093a0c24182800f04360c443ed8dd1008d03f630f80270eba03f40458a0b0a0212e201ac035131903f630f85bd0c862d7c35783350d62065424c8a0b0431024e0038501012503360668701001d) (ReplayFast.packedGroup 6 0x1ce309811e80cb002400389570d06292c2998c50804717e430e82670bc603f403d40098bf200bc0048129139a0222004ce0702c1000e0038689000622044c189a112a6199c4058809102a2ab455889c70dba00244d3856900ca0f944b28101034a21840ff8069004606b41a587f70c9604741cf894280471474011406983420d3c1df402380460e7c36140658cce202c5588aad11021a241948dcb127e0b042908de300ca1c0c325811680cb0b04333880b155a2ac46f185210ad222ec01cc35508e20e7a004c06b024a044c4db4003800e1a24065806500120f940018bb10cce205436e8809138e29244058aad010200e4341894112ba24b44af82f913d2040428e8521025a028c1cf86a706aa185403940399762199c4048a4910163ac4060810f02661efa004c065000e032c333880b15622ab4040868900d2196432d80090d3a049c1c98391007225144a585211bc614745238109073e02fc03ac73101350026034865b0bf201940658667102a1b744058ab1155a02043448075001202944a5892b0a3a040429080a7873e2ffc3618b1f023902962fc8667102a1b7440489c7149227a409680a3014a1a9a051c5370a72024603f87510ac60182004c66710121ecc4e38a49129a0024062898880eb01a432d86590bf2019400380cb0cce205436e88130f9620243d989c714920204344897b128a25f449889e9020204b423f80a3012201d4353819d034613643098615046204d43e780a68147205436e880b155a1cfc051406980ca001c06586671012292440580810dbe01a4068812707260e4401c8a630286252c2b4824f0f7e0744059805c81a317e435180a58c260342034c94508f2152c4984065800e032c33388150dba20243d989c71492202c3b68aad0bf21a242ca861d0bca0924089806507ca01a404086831282257400480a512b22b1c4aa406997623ac436f82fb17ee0a4c0344065928a24c41c882c112ae1a0c03241138bf21874068c7cf0111032e6e583e5000e049400182d30d1204c432c865b0d0625044ae885d12be199c637880b101220540688aad14921b74100873f0202028c35385210c2a044c06540a38a6e14e405141319b96199c40588091492307c00381251b96000c1f280c1021e3ac4099853302621efa099c5690b320ad44a54131818a07c2087c94112ba21743338809102a059c52486dd027a03ce080828c818325344af86670592030411d4003928a25f408783911016202440a8a49138e1b744ab83430d061dd44308b0104f20e6c2468003027e03ca092c5f90c3a047e6d180fd8252207a07bc0ed12ad03d6579894481e7068c3a48060801314cc56780090d4e1eb432d8c6d17ee01d409d40d3963e034a074c14b0271032e17381171c7102ce1f08a4281631b7c3df81e10162159c0d182a8814701fc089875100c1028628980528137365410140998bfe17942f188271d0a2f0a047c52f0189020607e885480e701cc079813e80e7148428e80e6800b050c0aa878515622ab43408d651b8e026c0a2800500b901a61de892b06962502032c957147624c2030c3c316160efa014c02916f1004e5568a510f7e33ac50940098a8e03dc5964007800e1434003860d00c200fc0048049000e17fc6498013009e0b0c1a58683071603c400888330eda0cb412485e90bca0eb431f81570b160fe40a44061802a001c3038b7f00ca01a40038061001203c40398965136e1724334880b156211dc3fb4073946229243d9801112be082c4aa4065800e181c5bf80f100c2002400384b30166199c4048a490f66019403986070d021a943f0869507820e0c30983711c0e0dcc38b8c030b921672032c667101229240598065134d01ce4ba8469131d0176162805c80d3001c004860700c203c40348b7f125d01a649c866b10121ecc10540618012001c0d4860711d634c40e1806100e603c430885b112ca1a0429786671012292435086130b4e1694486806880e7001c30388eb1c110186003860711d6002449f8e09125a0e2c17280f0800f0054004806100e624fc01f840d12ca268404c880b15621fdc00380f080e70184039842b001203c425981a701020124013804f00c60e2c161807b152615a402085c3041228e2040c0f10d022e6c0d38377011e199c03d880914921ecc3528c1f09ba0e0c10380ca80c3002407884b3034e2e6c0d58081127e00fc44089a1131e199c4058809102a2ac43d986dd077617e434a87cf0692184c30e83b100c203744d3816d1a1e07d415340819736069c078832900e610ac0048681011e012401383c104be20cc2fc80810f0a27341d6808508a62d3c283813116c9023e0788681034e06ac1bb8667101620243c28a490f662a3c02186a50d42005c5f784dd02aa050c002858103e61e3c05884130b2e1efa040c5f906f202843d84005800a0f2c09b4073801203c40098073127e00fc206896501022682039c4b301e21a04051807300c6013c1c5807b11da01042de808e814703c434081a706ee199c074880914921ecc3f08a6f17de184c75a840108162c6474b401389662e6c0d38013007e25d44c7866710121ecc12f85f90f521eba009c0450966018c004804900e6069c0d58b9b01e2028c21e80f5106a1edc5f787a908020104009863f163103d603280f08147022c34080c9010a2b3c08f80a30582))) (q (q (ReplayFast.packedGroup 6 0x8403585170042199c0008809149200ac4c680010b7a2bcc5378b9512a20e0c309820f08422e1c082402b80021ecc524853d07c6336430983830602083c2d48b610611008601080010a2e267a010c0210053000419d4021801a00a40158ad5000200ac0148595000e131c43e892702ca042c33281770cba202c4048095155a2ac42ad815b08da371c08a878b178200841bb402b8a2e000401481650cca00ac4058811102a2ac453c86dd08e200c4016802e806300045ef83010002249c2f6826317be1be40f6838303de31f430e85af13b602ba017c00110fa0e7a016c15d0f1900a600380f100021c3a010c00d0f66292466c83e3002e37f414e813a803f147c0294013801a02a2003c001004a0004006800712622604335880b02f2255c5398aa110ca00544c189c30a2e05642f68383005e2d94044400780023b0c00380290a3e0004006866710162ac44b982171aca077c28e80130cba15ac6e38020801f000400689ad14922fd443e8e5900622632003c001001a001c4c0897b12622194333880b10122a8400a8a731492260c01685230a4a042428b84350dbe05644a28393001e0c1c0aa8ae112f9001e0008ec3002a00a4003851f000200343338809149221f44d689a51a9e1b7c04040078a3e00042ca8029085621f4019801f0246001a019c66710261f2c405880908561974160851d158e000400689ad0f66292472c898d00be010c54780b0800f000400689ad0cce20243d98a49101639644c6805f029e010c6b287bf000e2a3c00b83cd02060f9a00fc001001a199c4058ab1145a204453c892702ca359404a82d90f7e2cfc31380cf0ad61474176801f04da0082014c00119a1009e00686170531008e0a08545005d004e0068012802300044c0886504ce10d44a2400f8b7628e410a8088801b000401940098a661eb4333840110122d0c2d2400794922fd4018400588ea0522000c0150001000e18581868003001c00080a10002001c13e80070012199c4048a49000600042fc8681000a14bc53786a10706184c006800f0a2603da007c0710ca900361fa8c030b920262002c5150a32199c4048a490022144c4ab897b1262219407f86810a5e1a840218a6f102a1b7440889f310162ac4178800d12fa11e42a0807913721c1c08482c709da0d7400282b7095d00361c1866710261f2c4048a49102229e42ca826700ce04ec48d844709022a3c559800f12ee0ee408384a904590026000800701420004003827d000217e400386670a262024524801115ca255a001c001000e028413e86671012292428980f48003000c004800d004601ec000804e804717e40134001800e000c0008009001a031433388150dba20243d98a4910162ac42fc8965125a3abc4ac80b301a6257c67289570a42257c42e895901b2094c28e828b081e171c0aa814300ba33a408481c31b89000600185f9001200340118049007e013c0138000804717e40018009001a008c03d80278b922b04044402397620f940038965128221744ab892d0cce202c4048813102a2ac452489c70f961b7470a8cc71b7a07bc06b895f18de04b448c80230b921a9c65c861508561474127806d0cf1008e33388150dba028a006c5f9032e11ac07e8c168007000c0138037001a01240148009009e0b0c01f838b0d06008c02080df0ad23182011c0090046013a006c003004e00dc09280410ad200fc004804f07160bc42fc800d01be20ec36e826f0d2a0d2458b805b008e029407480df106a1edc02086830116018c37e8a9b09ba0b4416780cc806f000c013800700a600fc2fc80c9010a00e402482c10052002402786830696037c01b8835106620ec12487570eda1b740b88b55198e385436a88bb163500e6001803f1b96013c0138125008215a404280b50053000c006c0c501b5000e0018009000e1a240068881130626844b280230cc6269c4058aad156200a4206893f1b8e331c1a582db018e00e2014c00d000e000c0048965004601941c1802900d2184c31180dd027207bc05e40698bf2047a014c5f9023e00a430981ef01b901964d08663102a1b744058aad134e00244b280690202268444085f90d12207c2338129073e2ffc1ee8b9903a900a62fc881f00e6047c094816907610036001800905e2001c344802907163a441c9839510ba255c032892d0cce02cc405895f155a2ac42b485210102196c34e864b1b8e291c084839f001a01d2040c5690cce2024524881113e6202c55686cf0d2e050c127805d03a20d9a032c38b001204944af83830bf20304032869d148e07bc039811f0c4604e405e40738bf2207c08f81290762057c07540658bf201cc5574029801217e403280290102199c404881514921b7404d868300f622bc1cd8279152e088c048409b8cce205436e88091492202c5588aad0d122574496885d020211fc04d864b014d02060148065001217e434486671012292404088150dba2024524880b155a0b4c4ae885d020202fc32580c119ca1a9c290861505ce054a060c0c51d5d02fe40a86dd020221744048a4901372a5c36f8d4f049d00a603280030012026c333880b10122ac43b68a49016624e44af834b0d0600a445740b38012187401180c501123abc06c84011631026e00485f9024a026c4af40a5825217e408f80eb076206341e4409b8cce2024524808196f2) (ReplayFast.packedGroup 6 0x3e02b8a490152016c02987b3021a0bc406280470132017c0ef808100860882003c03f007219944048057000e028403182e5001d001e01f801300b6199440987cb10121ecc524880b00ae002400380590022012a009c03f002619944048a4900ae00ac05080711a0e011a015c00101c219944048a4900ae0c340b9888903762d240238b8500e1001e00085bb000e0e8c1e44013800200fc02b803b062e00ac172838301422efc0bf8012805700fc02b803b00560284172403f8a2e00ea007c0c5001d00ae000812b00b6015c015828900b2026433180bd10162024409839314921ecc3e580488057000418b802a8077000400480230112097c13d88c30bf605aa019c087000100ae2de820f16da3882004c015001200ac33288091492015c457808f013100be03283fb0961002628b8009006619944058a7301e203ec032802f0bad00ce00480fb04ce16f407880c5006500de0f280008067199c4058a730bae17b44048a490066205436e83e500ca002430e864f056630e2019c9651d5e01ca014c011004300041fb80e109bd002600a8008801738f400040098016002402b80ed0055002e004802b00ae19944048a49115e031404c40098a2e002c004809e802f1c7400040098012002c03280c50002199c405880914e629242eb80950bda184c38e85e50bc6060c13b85c71955002e004800b134e2594332880b1012205453987b30dba3134062898f0bda149429188810aea01445bf805512ea158c3d4400b8012019406286671012292400b40098052002401580570cca20245248099115d00260148009134e22044c78965134215a4332880b102220245568a7313e61ecc39f8c4d0066002c4c180b50a4e288401080e70fe600ec04d40098012199c748887112ba202c40a803f14e61b746268bdf08e20142004c00910ea257c74b83510cce2a9c03c8809102a00fc0108a490dba01fc1de40098cca20245248569102227cc4058aad14e600cc5788009006d00fe1c58eca806f19944048a490ad220444f9880b155a29cc0198af10052256405280368053341c014806b00b200ac02b803900b6198c404881514921b7413c839b0156055404880f28053341c332880b155a2bc460e8e65013e202c53985d70be22024524881113e6002404b402585a6000200fc02500160182009c099008e01645ba8052801314941cd801280030054000400784b208a2000c0070002001c03080f1003d001e003800900990046289805a8013001c0228028800f013c078809f01e2001c01f85b1002203140048046802319143338aa10a3e0042027c007007e179c4138cc28097029c020c0c5009100fe01f8025007e027c003803f0aea010428f80590cce202c4048a490f66204c3e580a700fa012605580470132017c03684d90f5201a428e85970161010633388150dba2024524880b156229cc498805b10ca25f403b852501560d8405380a90a4604fc028870500aa09cc0d18110807f001c05b80610116012401f8041001a023403d804f00ca030404280610096188406a851700462d940d340c183f203ba05bc007008a269c02b893f0cca202c40885250a4629cc55889f30966263c02b80770bda22040328575009601445bf861302362b0c4ba4045816e01ec022800b005502de0068006802f0254309804a801b17241344007800e005c0304009801a0022058c00d0161000600080b6817f000408c40bd801a292a012c001004900d600080348177000405d404d8002013202ac00d00a902d600684c88167000472540af801a1b3a055c00d14c502a600686de814f00346a740a5801a18a2051c0010b6500f6000803c814300041804043801a010a04fc0011cbd026e006836a8133000472c409780020cca04ac001199d02460008e888107003417d405f8002017a040c00d151d01fe00682be80f300344124077801a270a03ac00d152d01ce0068c1e80e30034567406d801a2bba035c00110f901a600686a080cf003435140658002020a031c00112a10186000807680bb0004489405b8002260202cc0011349015e00089ac80a700044b940478002263201cc001133d00b60008926805700044b140218be202aa003c001000e267c00bc5170055001e00a80010042001c4d28939134e005c00080971349001e0008021000e19944058aad15e20fb4000800d0cca2024524881113e6202c5398aad0ad200b449e80330dbe00de2928012805b00b401b800d0cca2024524881113e6009c2b486cf0dbe04fc3a481550f9a205436e880b155a015c02c835f03420a442fa8b4a806f00343328809149220444f980270ad21b3c36f81550e0e205436e880b15622ab4263803706ba07446f184ed0ab60b1c5d78b6a806f00343328809149220444f980270ad21b3c36f815510162ab439f8108805b00e4332880b156200dc0e7802c807319944058a730ad22ab40198809149220444f98aa100260e540ac4017801a395c4c48667101620245398a490a4a148c6b38043001a1ecc52480171d7d00de00686651012292440889f3004e202c7288569155a29cc01988150dba00dc0ba83951d9604bc0304037801a15a43678027002601fc1b28751067900ce00685f10d1609c42be4021802a0082018c53d165100be2f6861d0bca178c0c185bb1956027c0614021804200ae07880068043)) (q (ReplayFast.packedGroup 4 0x4e01d803f0016016402b85f7000a2dfc02380b30cd614f42674011800600242d8800d11d600dc049802100de004c0084001800216c430e812102a203e42d2400f8012000c19c84b3000a058c0498024800b000c00484b3000a180419c8021004a00a417f8bd4800b031419c801d003200bc00289cc801700fc005805b0036002401f800b00b6000c33388150dba202452480570146144c0548023004e01640188383068200840078129029900c603389e30105009e01f80570016016c33388130f96202452485130f6620444f9880b0072009c020400b800600fc02e801500ae03c400580070966018c0238ab50061002e078803f002a015c01c80590ad219944088809102627cc52487cb004e02bc07287a1002a01640788057000614bc05d842b096600d2003c0090966000c0d3825f042a02740b78c7d00161e6a001c015000d00060018000805f30bc000402b85d60002014c3eb000100961ea80008043230c000401381c60002008c2e90001003e1b6800080170b840004007807e001c005803b002201642d88037001e00fc00380290075004600880210966014c5b18046801f17dc017400b80020c5c0054007807e00e43328809102a1b740098007004a016c02989c71492015c086804d0152003c050806300e201d403380ad03bd) (q (ReplayFast.packedGroup 2 0x20244e38a4900c6016402b800b0012028403386130bee005c3e7802d03f2083419c8046800b00fc005800700b2015c33388091492029c40987cb0f66202c002805b0092015a003c00b001a0044003800d807e002c001800d0026024c02c8009001a00b403181f9000617dc05c8b7f005202fc0e180330055) (ReplayFast.packedGroup 1 0x7c00a800b000600fc0028001001e00f2000c005000e00040054005800600fc02e80050cd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h52 h58 h59 h64 h105 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,Z916,Z1746,(R u117 Z2785 117)⟩,⟨⟨(R u71 Z301 71),Z3937,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1099 70),Z1958,(R u57 Z3117 57)⟩,⟨⟨Z506,Z4017,Z506,Z506⟩,Z1365,(R Z2272 u112 112),Z3390⟩,⟨⟨(R u7 Z706 7),Z4121,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1533 u96 96),(R Z2566 u58 58),Z3618⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3872,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z950,Z1786,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3955,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1142 71),(R u71 Z2004 71),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z567,Z4041,Z567,Z567⟩,(R Z1423 u96 96),(R u48 (R u46 Z2342 46) 48),Z3441⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4152,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1571,(R (R Z2618 u52 52) u59 59),Z3689⟩⟩,⟨⟨⟨Z161,Z3897,Z161,Z161⟩,Z1000,Z1836,(R u120 Z2891 120)⟩,⟨⟨Z421,Z3977,Z421,Z421⟩,(R u57 Z1220 57),(R u121 (R u105 Z2107 105) 121),Z3317⟩,⟨⟨Z616,Z4063,Z616,Z616⟩,(R (R Z1477 u89 89) u125 125),Z2396,Z3517⟩,⟨(R (R Z840 u89 89) u113 113),(R (R u32 Z1611 32) u64 64),Z2682,Z3749⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3915,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1051 u69 69),(R u117 Z1892 117),Z3052⟩,⟨⟨Z463,Z3995,Z463,Z463⟩,Z1306,(R (R Z2195 u44 44) u59 59),Z3351⟩,⟨⟨(R u70 Z664 70),Z4087,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1494 32),(R u48 (R u46 Z2437 46) 48),Z3574⟩,⟨Z884,Z1701,(R u117 Z2742 117),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,Z1752,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z309 71),Z3941,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1105,(R u7 Z1976 7),Z3158⟩,⟨⟨Z522,Z4022,Z522,Z522⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2313 105),Z3415⟩,⟨⟨(R u71 Z721 71),Z4126,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1537 32),Z2583,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3876,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z963,Z1798,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z370 1),Z3959,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R u48 Z2022 48),Z3246⟩,⟨⟨Z576,Z4047,Z576,Z576⟩,Z1428,(R u46 Z2354 46),Z3477⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4165,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1576,(R Z2643 u113 113),Z3708⟩⟩,⟨⟨⟨Z187,Z3901,Z187,Z187⟩,Z1004,Z1847,(R u120 Z2902 120)⟩,⟨⟨Z433,Z3981,Z433,Z433⟩,(R u57 Z1229 57),(R u46 Z2135 46),Z3321⟩,⟨⟨Z625,Z4068,Z625,Z625⟩,Z1481,Z2419,Z3545⟩,⟨Z854,(R u1 Z1650 1),(R u120 Z2686 120),Z3760⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3919,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),(R u6 Z1915 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z474,Z4001,Z474,Z474⟩,(R (R Z1318 u89 89) u122 122),Z2251,Z3359⟩,⟨⟨(R u70 Z676 70),Z4103,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1506,(R u57 Z2490 57),Z3579⟩,⟨Z894,Z1715,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,Z1763,Z2797⟩,⟨⟨(R u71 Z313 71),Z3945,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R u71 Z1991 71),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z529,Z4029,Z529,Z529⟩,Z1409,(R (R Z2326 u110 110) u125 125),Z3425⟩,⟨⟨(R u71 Z729 71),Z4133,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1541 32),(R (R Z2592 u113 113) u122 122),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z976 u28 28) u52 52),(R (R Z1823 u44 44) u52 52),(R u117 Z2844 117)⟩,⟨⟨(R u1 Z382 1),Z3965,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1156 71),(R Z2059 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z580,Z4052,Z580,Z580⟩,Z1452,(R u48 Z2387 48),Z3500⟩,⟨(R u1 Z800 1),(R Z1584 u96 96),(R u120 Z2674 120),Z3715⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3905,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1028 u5 5) u53 53),Z1851,(R u120 Z2908 120)⟩,⟨⟨Z442,Z3985,Z442,Z442⟩,(R u57 Z1235 57),Z2158,Z3327⟩,⟨⟨(R u6 Z635 6),Z4075,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1485 32),Z2424,Z3550⟩,⟨Z863,(R u65 Z1670 65),(R u120 Z2690 120),Z3775⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3925,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1074 6),(R u46 (R u6 Z1925 6) 46),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z484,Z4009,Z484,Z484⟩,Z1322,Z2258,Z3376⟩,⟨⟨(R u7 Z691 7),Z4110,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,(R u57 Z2503 57),Z3596⟩,⟨Z900,Z1727,Z2771,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z945,Z1777,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3949,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),(R u71 Z1999 71),Z3211⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4034,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1416,(R u48 (R u46 Z2333 46) 48),Z3434⟩,⟨⟨Z739,Z4139,Z739,Z739⟩,Z1549,Z2607,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z983,Z1827,Z2849⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3973,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1186 u56 56),(R u121 (R u105 Z2100 105) 121),(R u120 Z3292 120)⟩,⟨⟨(R Z602 u5 5),Z4057,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1457,(R u48 Z2392 48),Z3509⟩,⟨Z814,(R u32 Z1595 32),(R u120 Z2678 120),Z3721⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3909,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1041,(R u117 Z1881 117),(R u57 Z2923 57)⟩,⟨⟨Z453,Z3991,Z453,Z453⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3335⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4080,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1490,(R Z2430 u112 112),Z3568⟩,⟨Z873,(R u105 (R u65 Z1681 65) 105),Z2697,Z3782⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3933,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R Z3103 u123 123)⟩,⟨⟨Z495,Z4013,Z495,Z495⟩,(R (R Z1345 u28 28) u59 59),Z2265,Z3384⟩,⟨⟨(R u7 Z700 7),Z4114,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1528 u96 96),Z2560,Z3614⟩,⟨Z907,Z1736,(R u120 (R u117 Z2781 117) 120),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,Z919,Z1748,(R u117 Z2787 117)⟩,⟨⟨(R u71 Z302 71),Z3938,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1100 70),(R u7 Z1965 7),(R u57 Z3118 57)⟩,⟨⟨Z510,Z4018,Z510,Z510⟩,(R (R Z1370 u89 89) u123 123),(R Z2274 u112 112),Z3405⟩,⟨⟨(R u71 Z714 71),Z4122,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,(R (R Z2567 u52 52) u58 58),Z3619⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3873,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z951,Z1789,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3956,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1144 71),Z2005,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z572,Z4042,Z572,Z572⟩,(R Z1424 u96 96),(R u48 (R u46 Z2343 46) 48),Z3443⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4155,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1572,(R (R Z2619 u52 52) u59 59),Z3690⟩⟩,⟨⟨⟨Z162,Z3898,Z162,Z162⟩,Z1001,Z1837,(R u120 Z2896 120)⟩,⟨⟨Z424,Z3978,Z424,Z424⟩,(R u57 Z1223 57),(R u121 (R u105 Z2109 105) 121),Z3318⟩,⟨⟨Z618,Z4065,Z618,Z618⟩,(R Z1478 u125 125),Z2398,Z3519⟩,⟨Z845,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2683,Z3756⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3916,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,(R u117 Z1895 117),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z466,Z3996,Z466,Z466⟩,Z1312,(R u105 Z2200 105),Z3352⟩,⟨⟨(R u70 Z667 70),Z4088,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2439 46) 48),Z3575⟩,⟨Z886,Z1705,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,Z929,Z1754,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z310 71),Z3942,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1110,(R u7 Z1977 7),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z526,Z4023,Z526,Z526⟩,Z1403,(R u105 Z2315 105),Z3417⟩,⟨⟨(R u71 Z723 71),Z4129,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1538 32),(R (R Z2588 u113 113) u122 122),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3878,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z972 u28 28),Z1799,(R u120 Z2840 120)⟩,⟨⟨(R u1 Z373 1),Z3960,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R Z2034 u56 56),Z3247⟩,⟨⟨Z577,Z4048,Z577,Z577⟩,Z1449,Z2382,Z3488⟩,⟨⟨Z792,Z4166,Z792,Z792⟩,Z1578,(R (R Z2644 u113 113) u123 123),Z3710⟩⟩,⟨⟨⟨Z188,Z3902,Z188,Z188⟩,Z1005,Z1848,(R u120 Z2905 120)⟩,⟨⟨Z434,Z3982,Z434,Z434⟩,(R u57 Z1231 57),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3323⟩,⟨⟨(R Z627 u69 69),Z4070,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1482 32),Z2420,Z3546⟩,⟨Z856,(R u1 Z1653 1),Z2687,Z3762⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3920,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R u46 (R u6 Z1920 6) 46),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z477,Z4002,Z477,Z477⟩,(R (R Z1319 u89 89) u122 122),Z2252,Z3372⟩,⟨⟨(R Z682 u110 110),Z4104,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1512,(R u57 Z2496 57),Z3589⟩,⟨Z896,Z1716,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,Z937,Z1769,Z2806⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3946,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1120 7),(R u71 Z1993 71),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z548 u28 28),Z4030,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1410,(R u48 (R u46 Z2330 46) 48),Z3427⟩,⟨⟨(R u71 Z730 71),Z4134,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1543 32),(R Z2593 u122 122),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z977 u28 28) u52 52),(R (R Z1824 u44 44) u52 52),(R u117 Z2845 117)⟩,⟨⟨(R Z391 u41 41),Z3966,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1163,(R u121 (R u105 Z2093 105) 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z590,Z4053,Z590,Z590⟩,Z1453,(R u48 Z2388 48),Z3501⟩,⟨(R u1 Z802 1),(R Z1585 u96 96),Z2675,Z3716⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3906,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u117 Z1034 117),Z1852,(R u120 Z2909 120)⟩,⟨⟨Z443,Z3986,Z443,Z443⟩,Z1269,(R (R Z2169 u110 110) u122 122),Z3328⟩,⟨⟨(R u6 Z638 6),Z4076,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1486,Z2425,Z3563⟩,⟨Z866,(R u65 Z1673 65),(R u120 Z2691 120),Z3776⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3926,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1076 6),(R u70 Z1935 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z486,Z4010,Z486,Z486⟩,Z1334,Z2259,Z3378⟩,⟨⟨(R u7 Z694 7),Z4111,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,(R Z2511 u53 53),Z3598⟩,⟨Z902,Z1730,(R (R Z2776 u53 53) u56 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3867,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z947,Z1778,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3950,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1129 7),(R u71 Z2000 71),Z3225⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4037,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1417,(R u46 Z2335 46),Z3436⟩,⟨⟨(R u32 Z745 32),Z4147,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1550,Z2613,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z993,Z1828,Z2850⟩,⟨⟨(R u65 Z405 65),Z3974,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1196 120),(R u121 (R u105 Z2102 105) 121),(R u120 Z3295 120)⟩,⟨⟨Z609,Z4060,Z609,Z609⟩,Z1462,Z2393,Z3510⟩,⟨(R u65 Z821 65),(R u32 (R Z1608 u28 28) 32),(R u120 Z2679 120),Z3722⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3910,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u117 Z1043 117),(R u117 Z1884 117),(R u57 Z2925 57)⟩,⟨⟨Z457,Z3992,Z457,Z457⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2192 u41 41) u44 44),Z3337⟩,⟨⟨(R u6 Z650 6),Z4081,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,(R Z2431 u112 112),Z3569⟩,⟨Z875,(R u105 (R u65 Z1684 65) 105),(R u117 Z2729 117),Z3783⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3934,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),(R u70 Z1947 70),(R u57 Z3106 57)⟩,⟨⟨Z496,Z4014,Z496,Z496⟩,(R (R Z1346 u28 28) u59 59),Z2269,Z3385⟩,⟨⟨(R u7 Z701 7),Z4116,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1529 u96 96),(R (R Z2562 u52 52) u58 58),Z3615⟩,⟨Z909,Z1741,(R u120 (R u117 Z2782 117) 120),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,Z921,Z1749,(R u117 Z2788 117)⟩,⟨⟨(R u71 Z303 71),Z3939,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1102 70),(R u7 Z1967 7),(R u57 Z3124 57)⟩,⟨⟨Z516,Z4020,Z516,Z516⟩,(R (R Z1371 u89 89) u123 123),Z2276,Z3412⟩,⟨⟨(R u71 Z717 71),Z4123,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1535 32),Z2579,Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3874,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z952,Z1794,(R u120 Z2837 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3957,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1146 71),Z2011,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z574,Z4045,Z574,Z574⟩,(R Z1426 u96 96),(R u48 (R u46 Z2345 46) 48),Z3445⟩,⟨⟨Z766,Z4156,Z766,Z766⟩,Z1573,(R (R Z2641 u113 113) u123 123),Z3696⟩⟩,⟨⟨⟨Z163,Z3899,Z163,Z163⟩,Z1002,Z1839,(R u120 Z2897 120)⟩,⟨⟨Z425,Z3979,Z425,Z425⟩,(R u57 Z1225 57),(R u105 Z2112 105),Z3319⟩,⟨⟨Z619,Z4066,Z619,Z619⟩,(R (R Z1479 u89 89) u125 125),Z2399,Z3522⟩,⟨Z847,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u120 Z2684 120),Z3758⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3917,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1060 6),(R Z1900 u69 69),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z469,Z3997,Z469,Z469⟩,(R Z1316 u89 89),Z2214,Z3353⟩,⟨⟨(R u70 Z670 70),Z4089,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2450 46) 48),Z3577⟩,⟨Z889,Z1707,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,Z931,Z1757,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z311 71),Z3943,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1113 7),(R u7 Z1978 7),Z3199⟩,⟨⟨Z527,Z4025,Z527,Z527⟩,Z1404,Z2317,Z3422⟩,⟨⟨(R u71 Z726 71),Z4130,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1539 32),(R (R Z2589 u113 113) u122 122),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3879,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z973 u28 28) u52 52),Z1803,(R u120 Z2841 120)⟩,⟨⟨(R u1 Z376 1),Z3961,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R u120 Z2043 120),Z3257⟩,⟨⟨Z578,Z4049,Z578,Z578⟩,Z1450,(R u48 Z2383 48),Z3491⟩,⟨⟨(R u1 Z795 1),Z4167,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1579,(R Z2645 u123 123),Z3712⟩⟩,⟨⟨⟨Z189,Z3903,Z189,Z189⟩,Z1006,Z1849,(R u120 Z2906 120)⟩,⟨⟨Z437,Z3983,Z437,Z437⟩,(R u57 Z1232 57),(R u105 Z2147 105),Z3324⟩,⟨⟨(R Z628 u69 69),Z4071,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1483 32),Z2421,Z3547⟩,⟨Z858,(R u1 Z1656 1),Z2688,Z3763⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3921,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R u46 (R u6 Z1923 6) 46),Z3097⟩,⟨⟨Z478,Z4003,Z478,Z478⟩,(R (R Z1320 u89 89) u122 122),Z2253,Z3373⟩,⟨⟨Z686,Z4106,Z686,Z686⟩,Z1513,(R u57 Z2497 57),Z3591⟩,⟨Z897,Z1721,Z2753,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,Z939,Z1772,Z2823⟩,⟨⟨Z315,Z3947,Z315,Z315⟩,(R u7 Z1124 7),(R u71 Z1994 71),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4031,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1411,(R u48 (R u46 Z2331 46) 48),Z3432⟩,⟨⟨(R u71 Z732 71),Z4137,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1544 32),Z2594,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z978,(R (R Z1825 u44 44) u52 52),(R u117 Z2846 117)⟩,⟨⟨(R u65 Z396 65),Z3967,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1168 32),(R u121 (R u105 Z2096 105) 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z599,Z4054,Z599,Z599⟩,Z1454,(R u48 Z2389 48),Z3505⟩,⟨(R u1 Z804 1),(R u32 Z1589 32),Z2676,Z3718⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3907,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u117 Z1037 117),(R (R Z1875 u5 5) u53 53),(R u120 Z2910 120)⟩,⟨⟨Z446,Z3987,Z446,Z446⟩,Z1277,Z2170,Z3331⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4078,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1487,Z2427,Z3564⟩,⟨Z868,(R u105 (R u65 Z1675 65) 105),(R u120 Z2692 120),Z3778⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3927,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1077 6),(R u70 Z1938 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z490,Z4011,Z490,Z490⟩,Z1336,Z2263,Z3380⟩,⟨⟨(R u7 Z695 7),Z4112,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1525,Z2541,Z3602⟩,⟨Z903,Z1731,(R (R Z2777 u53 53) u56 56),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z948,Z1780,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3951,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1130 7),(R u71 Z2002 71),Z3226⟩,⟨⟨Z560,Z4038,Z560,Z560⟩,Z1421,(R u48 (R u46 Z2340 46) 48),Z3437⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4150,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1552,(R (R Z2615 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z995,Z1830,(R u120 Z2887 120)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3975,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u120 Z1202 120),(R u121 (R u105 Z2104 105) 121),(R u120 Z3301 120)⟩,⟨⟨Z610,Z4061,Z610,Z610⟩,Z1468,Z2394,Z3512⟩,⟨(R u65 Z824 65),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u120 Z2680 120),Z3724⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3911,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u117 Z1045 117),(R u117 Z1886 117),(R u57 Z2927 57)⟩,⟨⟨Z459,Z3993,Z459,Z459⟩,(R (R Z1293 u28 28) u58 58),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3339⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4083,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u32 Z1492 32),(R Z2432 u112 112),Z3570⟩,⟨Z880,Z1693,(R u117 Z2730 117),Z3784⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3935,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),(R u70 Z1950 70),(R u57 Z3111 57)⟩,⟨⟨Z500,Z4015,Z500,Z500⟩,(R (R Z1347 u28 28) u59 59),(R Z2270 u112 112),Z3386⟩,⟨⟨(R u7 Z703 7),Z4117,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1530 u96 96),(R (R Z2563 u52 52) u58 58),Z3616⟩,⟨Z911,Z1743,(R u120 (R u117 Z2783 117) 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z1751,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z308 71),Z3940,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1103 70),(R u7 Z1968 7),(R Z3129 u53 53)⟩,⟨⟨Z519,Z4021,Z519,Z519⟩,(R (R Z1372 u89 89) u123 123),(R Z2302 u41 41),Z3413⟩,⟨⟨(R u71 Z720 71),Z4125,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1536 32),Z2580,Z3629⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3875,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z957,Z1796,(R u120 Z2838 120)⟩,⟨⟨Z368,Z3958,Z368,Z368⟩,(R u71 Z1148 71),(R u48 Z2016 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z575,Z4046,Z575,Z575⟩,(R Z1427 u96 96),(R u46 Z2348 46),Z3446⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4157,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1575,(R (R Z2642 u113 113) u123 123),Z3707⟩⟩,⟨⟨⟨Z164,Z3900,Z164,Z164⟩,Z1003,Z1841,(R u120 Z2899 120)⟩,⟨⟨Z431,Z3980,Z431,Z431⟩,(R u57 Z1226 57),Z2117,Z3320⟩,⟨⟨Z622,Z4067,Z622,Z622⟩,(R (R Z1480 u89 89) u125 125),Z2401,Z3524⟩,⟨Z849,(R u1 Z1644 1),(R u120 Z2685 120),Z3759⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3918,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1065 6),Z1905,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,(R (R Z1317 u89 89) u122 122),(R Z2221 u123 123),Z3355⟩,⟨⟨(R u70 Z673 70),Z4102,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1499,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3578⟩,⟨Z892,Z1710,(R (R u117 Z2750 117) u125 125),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,Z933,Z1760,Z2796⟩,⟨⟨(R u71 Z312 71),Z3944,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),(R u71 Z1988 71),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z528,Z4026,Z528,Z528⟩,Z1405,(R u105 Z2320 105),Z3424⟩,⟨⟨(R u71 Z727 71),Z4131,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1540 32),(R (R Z2591 u113 113) u122 122),Z3645⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,(R (R Z975 u28 28) u52 52),(R (R Z1820 u44 44) u52 52),(R u117 Z2843 117)⟩,⟨⟨(R u1 Z379 1),Z3962,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),(R u120 Z2049 120),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z579,Z4051,Z579,Z579⟩,Z1451,(R u48 Z2385 48),Z3495⟩,⟨(R u1 Z798 1),(R Z1581 u96 96),(R (R Z2646 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨Z190,Z3904,Z190,Z190⟩,(R (R Z1027 u5 5) u53 53),Z1850,(R u120 Z2907 120)⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,(R u57 Z1234 57),(R u105 Z2152 105),Z3325⟩,⟨⟨Z633,Z4074,Z633,Z633⟩,(R u32 Z1484 32),Z2422,Z3548⟩,⟨Z860,(R Z1661 u41 41),Z2689,Z3773⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3922,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),(R u6 Z1924 6),Z3098⟩,⟨⟨Z481,Z4004,Z481,Z481⟩,(R Z1321 u122 122),Z2257,Z3375⟩,⟨⟨(R u7 Z688 7),Z4107,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1514,(R u57 Z2502 57),Z3593⟩,⟨Z898,Z1722,Z2770,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3865,(R u65 Z32 65),(R u65 Z32 65)⟩,Z942,Z1775,Z2824⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3948,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1126 7),(R u71 Z1997 71),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4032,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1415,(R u48 (R u46 Z2332 46) 48),Z3433⟩,⟨⟨Z735,Z4138,Z735,Z735⟩,Z1547,Z2606,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z981,Z1826,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z399 65),Z3968,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1174 32),(R u121 (R u105 Z2098 105) 121),Z3291⟩,⟨⟨(R Z601 u5 5),Z4056,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1456,(R u48 Z2390 48),Z3508⟩,⟨(R u1 Z811 1),(R u32 Z1590 32),Z2677,Z3719⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u117 Z1039 117),(R (R Z1876 u5 5) u53 53),(R u120 Z2911 120)⟩,⟨⟨Z447,Z3988,Z447,Z447⟩,Z1286,Z2188,Z3333⟩,⟨⟨(R u6 Z644 6),Z4079,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1488,(R Z2429 u112 112),Z3566⟩,⟨Z870,(R u65 Z1679 65),Z2693,Z3780⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3928,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1086 70),(R u70 Z1941 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,(R (R Z1344 u28 28) u59 59),Z2264,Z3382⟩,⟨⟨(R u7 Z697 7),Z4113,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,Z2548,Z3613⟩,⟨Z905,Z1733,(R u120 (R u117 Z2780 117) 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3871,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z949,Z1784,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3952,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1139 71),(R u71 Z2003 71),Z3231⟩,⟨⟨Z563,Z4039,Z563,Z563⟩,(R Z1422 u96 96),(R u48 (R u46 Z2341 46) 48),Z3439⟩,⟨⟨(R u32 Z751 32),Z4151,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1553,(R (R Z2616 u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z999,Z1833,(R u120 Z2890 120)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3976,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1210 u96 96),(R u121 (R u105 Z2106 105) 121),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z612,Z4062,Z612,Z612⟩,(R (R Z1476 u89 89) u125 125),Z2395,Z3515⟩,⟨(R u65 Z830 65),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2681,Z3735⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3912,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u117 Z1048 117),(R u117 Z1890 117),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z460,Z3994,Z460,Z460⟩,(R (R Z1295 u28 28) u58 58),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3341⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4084,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1493 32),(R Z2433 u112 112),Z3572⟩,⟨Z882,Z1696,(R u117 Z2736 117),Z3786⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),(R Z1952 u110 110),(R u57 Z3112 57)⟩,⟨⟨Z503,Z4016,Z503,Z503⟩,Z1353,(R Z2271 u112 112),Z3388⟩,⟨⟨(R u7 Z704 7),Z4120,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1531 u96 96),(R (R Z2565 u52 52) u58 58),Z3617⟩,⟨Z913,Z1744,(R u117 Z2784 117),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
