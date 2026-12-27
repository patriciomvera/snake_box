import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9298226494919463764140) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 3178845) (lf 15235113123) (lf 15235113123)) (node (lf 34638576115739) (lf 128658162139236) (lf 34638576115739) (lf 34638576115739)) (lf 6510157849)) (node (node (lf 1302673) (lf 16712007864) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 3506559) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148527) (lf 9298167940976811278492)) (node (node (lf 10256524826167014998022) (lf 3326211) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3154468903) (lf 15704580202) (lf 3154468903) (lf 3154468903)) (lf 43435608825923) (lf 15504007363)) (node (node (lf 14832345243) (lf 3178801) (lf 14832345243) (lf 14832345243)) (node (lf 846776247694688404) (lf 100067638165556) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989323) (lf 15638257893))) (node (node (node (lf 1089541) (lf 16040911055) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 3506533) (lf 99517413499043) (lf 99517413499043)) (lf 105015911276699) (lf 12765570287955624935450)) (node (node (lf 1319057) (lf 1153060608667254972) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 12482723845) (lf 58827831877675) (lf 58827831877675)) (lf 1144019321196298414) (lf 15101321423)) (node (node (lf 3825410069) (lf 3211535) (lf 3825410069) (lf 3825410069)) (node (lf 8781505959783715651750) (lf 12483436602) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754491495030974873608) (lf 128108474425541)) (node (node (lf 4228112407) (lf 3522871) (lf 4228112407) (lf 4228112407)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (lf 8781650092566125297862) (lf 59930565173291))) (node (node (node (lf 1368199) (lf 16040927409) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 3285391) (lf 56628003282983) (lf 56628003282983)) (lf 68723570860085) (lf 53332555816989)) (node (node (lf 10403111059) (lf 140754602934462) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 16643981317) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 6510338081)) (node (node (lf 50031738740763) (lf 3424537) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 16644186232) (lf 3691405347) (lf 3691405347)) (lf 129206509461699) (lf 61029808365607)) (node (node (lf 2214846493) (lf 3490115) (lf 2214846493) (lf 2214846493)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (lf 12470404363979179180050) (lf 1071986469458690250))) (node (node (node (lf 1417361) (lf 1071986469257216176) (lf 1417361) (lf 1417361)) (node (lf 6715398561535624495238) (lf 3506553) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100905971869) (lf 123709890977949)) (node (node (lf 99516071190675) (lf 141304359002337) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 12214919222) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 1859683)) (node (node (lf 981886983952629915) (lf 3162407) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661834789) (lf 136349643374616) (lf 33538661834789) (lf 33538661834789)) (lf 14027432139) (lf 1071984270166999206)) (node (node (lf 3422855203) (lf 3162451) (lf 3422855203) (lf 3422855203)) (node (lf 136901614297241) (lf 138552693194836) (lf 136901614297241) (lf 136901614297241)) (lf 120960574849172) (lf 15906726117)))) (node (node (node (node (lf 548899) (lf 61030076833839) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 3277151) (lf 55528088969251) (lf 55528088969251)) (node (lf 11584834534455804051498) (lf 128658296356966) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1794139)) (node (node (lf 1433735) (lf 1711438235534458972) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 1106053) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705567) (lf 53332690034767)) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468967) (lf 16912539772) (lf 7449468967) (lf 7449468967)) (lf 12027628456416746422278) (lf 8634112179769926238370)) (node (node (lf 12684861589) (lf 3309873) (lf 12684861589) (lf 12684861589)) (node (lf 93694038668630720082395158) (lf 119858847760436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7449862223) (lf 15638257833))) (node (node (node (lf 565253) (lf 140203773485287) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 3424615) (lf 125905692598437) (lf 125905692598437)) (lf 855787295844221098) (lf 122610379350171)) (node (node (lf 1543675923) (lf 69826438225983) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 14227767301) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371806279240076607646) (lf 140202833862815)) (node (node (lf 101715631349911) (lf 3326223) (lf 101715631349911) (lf 101715631349911)) (node (lf 3288703017) (lf 14228267092) (lf 3288703017) (lf 3288703017)) (lf 58829174300739) (lf 130307766132933)) (node (node (lf 10805829787) (lf 3522875) (lf 10805829787) (lf 10805829787)) (node (lf 855785096552431766) (lf 136351656640566) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750395977) (lf 13355938164705535475754))) (node (node (node (lf 684626317392527492) (lf 17248919785) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 3359091) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4094074909) (lf 68725718605901)) (node (node (lf 1220629) (lf 70927023841401) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 17046683653) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 141302345490653)) (node (node (lf 87421711769747) (lf 3277083) (lf 87421711769747) (lf 87421711769747)) (node (lf 92484965266054652776169490) (lf 17046839422) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1053955576194228418) (lf 13208337187768711561254)) (node (node (lf 6509830173) (lf 3457353) (lf 6509830173) (lf 6509830173)) (node (lf 31339638497305) (lf 15301640264) (lf 31339638497305) (lf 31339638497305)) (lf 51132995625029) (lf 1071985919098699946))) (node (node (node (lf 1417373) (lf 811091) (lf 1417373) (lf 1417373)) (node (lf 8486322024707295297670) (lf 3375485) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1135011022429847708) (lf 139103053766861)) (node (node (lf 117110136283283) (lf 17249050873) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 1105992) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 6778806307)) (node (node (lf 1946378261) (lf 3375401) (lf 1946378261) (lf 1946378261)) (node (lf 11363446580124630417428) (lf 100066832859176) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 1071983720075411622)) (node (node (lf 6644097059) (lf 3375445) (lf 6644097059) (lf 6644097059)) (node (lf 136901614182553) (lf 126458467762266) (lf 136901614182553) (lf 136901614182553)) (lf 14899789974) (lf 139104127639781)))) (node (node (node (node (lf 1597573) (lf 69826438291503) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3408225) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584834533905444192282) (lf 136355146301546) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51133398278219)) (node (node (lf 1695919) (lf 1711436585126035516) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 10200743941) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309487) (lf 69825498701855)) (node (node (lf 12282159251) (lf 3211529) (lf 12282159251) (lf 12282159251)) (node (lf 12819243183) (lf 10201735192) (lf 12819243183) (lf 12819243183)) (lf 15503843527) (lf 59930430971941)) (node (node (lf 1302559) (lf 3391797) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835849238) (lf 128654940913716) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966989007) (lf 136904835899561))) (node (node (node (lf 1613957) (lf 140203773485231) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 3391851) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 855786745484361882) (lf 122060556427418)) (node (node (lf 1812127763) (lf 14093889002892771967038) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 15033171973) (lf 102815948431523) (lf 102815948431523)) (lf 8657543217) (lf 140202699612367)) (node (node (lf 828750302635278484) (lf 3227925) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11879686313) (lf 15033573472) (lf 11879686313) (lf 11879686313)) (lf 12175328513094859710530) (lf 1062977070778040516)) (node (node (lf 10671579287) (lf 3408193) (lf 10671579287) (lf 10671579287)) (node (lf 31339772813353) (lf 116560715481146) (lf 31339772813353) (lf 31339772813353)) (lf 15101206735) (lf 131407546245323))) (node (node (node (lf 630801) (lf 17248919729) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 3506547) (lf 127004935774371) (lf 127004935774371)) (lf 68723570810925) (lf 68725987057693)) (node (node (lf 46732801122323) (lf 8658083961) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 1187975) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 141302345474257)) (node (node (lf 120407060603027) (lf 3211553) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 102264782405656) (lf 12148170899) (lf 12148170899)) (lf 5167996997) (lf 128108608643239)) (node (node (lf 123705863954585) (lf 3293515) (lf 123705863954585) (lf 123705863954585)) (node (lf 8120639529) (lf 16912449608) (lf 8120639529) (lf 8120639529)) (lf 6241820693) (lf 59930565189677))) (node (node (node (lf 253969) (lf 1859763) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 3473789) (lf 26940786647049) (lf 26940786647049)) (lf 4228341807) (lf 123709890928797)) (node (node (lf 117110136348821) (lf 1157564759124410592) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 14630838362) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 7181459523)) (node (node (lf 6241394717) (lf 3522857) (lf 6241394717) (lf 6241394717)) (node (lf 103915996995749) (lf 119858042454056) (lf 103915996995749) (lf 103915996995749)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 11208532131) (lf 3490133) (lf 11208532131) (lf 11208532131)) (node (lf 1116994424628641944) (lf 139652607492186) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 14899789974) (lf 139104127639725)))) (node (node (node (node (lf 1335443) (lf 17114718443) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3375461) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399648939) (lf 139654620758136) (lf 103916399648939) (lf 103916399648939)) (lf 52232909905947)) (node (node (lf 270353) (lf 139104127525053) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 12080021509) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866527) (lf 15101321435)) (node (node (lf 18143619768341) (lf 3260685) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 12080783412) (lf 16040452267) (lf 16040452267)) (lf 5436416071) (lf 13134550210374361710628)) (node (node (lf 6375612447) (lf 3359031) (lf 6375612447) (lf 6375612447)) (node (lf 101717107957911) (lf 102266795671606) (lf 101717107957911) (lf 101717107957911)) (lf 16040714443) (lf 61030211084387))) (node (node (node (lf 319495) (lf 16040960233) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 3195245) (lf 1368103) (lf 1368103)) (lf 4094124061) (lf 1810525)) (node (node (lf 82814444134824463330082835) (lf 141304358756543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361715875) (lf 15435874309) (lf 129204361715875) (lf 129204361715875)) (lf 11806492702015303909408) (lf 9371954918371161129118)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 15436226662) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 14966579351) (lf 3547567) (lf 14966579351) (lf 14966579351)) (node (lf 3825655833) (lf 126456320278586) (lf 3825655833) (lf 3825655833)) (lf 5704933443) (lf 131407411962059))) (node (node (node (lf 630813) (lf 15638077617) (lf 630813) (lf 630813)) (node (lf 100617059360931) (lf 3408249) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021045) (lf 105181121531399715324264476)) (node (node (lf 46732801187861) (lf 8658067553) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 11275395112) (lf 4094009381) (lf 4094009381)) (lf 1017924579749298371) (lf 1153045214564941984)) (node (node (lf 120409073901723) (lf 3457315) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 123155503644696) (lf 12550824099) (lf 12550824099)) (lf 6241755205) (lf 131407143526567)) (node (node (lf 1008894837821472912) (lf 3490127) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 101717107974297) (lf 125358553464916) (lf 101717107974297) (lf 101717107974297)) (lf 121510330671253) (lf 68726792429613))) (node (node (node (lf 385055) (lf 141303956185273) (lf 385055) (lf 385055)) (node (lf 89464347790445215167578120) (lf 3383707) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4228309023) (lf 139103053717661)) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719403) (lf 15301927012) (lf 3288719403) (lf 3288719403)) (lf 1026937276495052932) (lf 15772459235)) (node (node (lf 85837127663781805736280084) (lf 3260715) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103915996881045) (lf 128654135607336) (lf 103915996881045) (lf 103915996881045)) (lf 5436465227) (lf 66527500738633)) (node (node (lf 11476983971) (lf 3391835) (lf 11476983971) (lf 11476983971)) (node (lf 34638710399003) (lf 136354475212896) (lf 34638710399003) (lf 34638710399003)) (lf 8120868937) (lf 16980484301))))) (node (node (node (node (node (lf 548871) (lf 1957999) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 3277149) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576050203) (lf 136354743648356) (lf 34638576050203) (lf 34638576050203)) (lf 8120967193)) (node (node (lf 1433745) (lf 140754200363192) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 3539327) (lf 128104447402149) (lf 128104447402149)) (lf 34638576148511) (lf 9298154428528259072156)) (node (node (lf 10256632915856606773254) (lf 3350935) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228243499) (lf 16643981319) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 15504007331)) (node (node (lf 10805813397) (lf 3211569) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163456660) (lf 102266661453876) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 136904835916005))) (node (node (node (lf 73733) (lf 16040911023) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 3539301) (lf 125905692565667) (lf 125905692565667)) (lf 105015911211163) (lf 12765561280206010400794)) (node (node (lf 1450129) (lf 139104060407996) (lf 1450129) (lf 1450129)) (node (lf 58827026554915) (lf 12483338298) (lf 58827026554915) (lf 58827026554915)) (lf 1144019321196298398) (lf 17114603743)) (node (node (lf 84626873552489231146975240) (lf 3244303) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1450033) (lf 589841) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 128108474425509)) (node (node (lf 6375596055) (lf 3359035) (lf 6375596055) (lf 6375596055)) (node (lf 855785096552530086) (lf 125356540198966) (lf 855785096552530086) (lf 855785096552530086)) (lf 1712209) (lf 59930564976683))) (node (node (node (lf 1630343) (lf 17248936145) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 3309935) (lf 56628540153895) (lf 56628540153895)) (lf 68723570860077) (lf 51133398294605)) (node (node (lf 12013723795) (lf 1153061708313116862) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064430763) (lf 16644087928) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 6510321697)) (node (node (lf 50031738707987) (lf 3162395) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 16912449553) (lf 3691405331) (lf 3691405331)) (lf 129207314800843) (lf 61029808136231)) (node (node (lf 2214846489) (lf 3227973) (lf 2214846489) (lf 2214846489)) (node (lf 3825639465) (lf 14227767368) (lf 3825639465) (lf 3825639465)) (lf 1744981) (lf 1071986469458690218))) (node (node (node (lf 1679505) (lf 1153052362329948336) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 3539321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 851282596235411612) (lf 121510733455565)) (node (node (lf 117108257235091) (lf 17249067257) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 12482723847) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 6913040483)) (node (node (lf 981886983818403986) (lf 3211559) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 29140480991253) (lf 138548666662936) (lf 29140480991253) (lf 29140480991253)) (lf 13758980293) (lf 8781695141208057757862)) (node (node (lf 6644080675) (lf 3227987) (lf 6644080675) (lf 6644080675)) (node (lf 101716973658265) (lf 139652204838996) (lf 101716973658265) (lf 101716973658265)) (lf 120960574849172) (lf 16980484331)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438324303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 3318163) (lf 29140078338083) (lf 29140078338083)) (node (lf 11584834534455804051482) (lf 136354877866086) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 52233044189267)) (node (node (lf 1695879) (lf 1711438235534458940) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 1187845) (lf 101716705222821) (lf 101716705222821)) (lf 69823216672815) (lf 69825498701915)) (node (node (lf 10671562903) (lf 3514795) (lf 10671562903) (lf 10671562903)) (node (lf 7449600047) (lf 17046683655) (lf 7449600047) (lf 7449600047)) (lf 13893165251) (lf 1876069)) (node (node (lf 14832345237) (lf 3227955) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835947558) (lf 123157382692916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 100949364644900102929465414) (lf 136904835915945))) (node (node (node (lf 1122437) (lf 131407411994831) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 3457383) (lf 125906229469349) (lf 125906229469349)) (lf 855787295844221082) (lf 122610245001371)) (node (node (lf 1812111379) (lf 1720445434923434078) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 14228168788) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4228358193) (lf 14967070927)) (node (node (lf 101715631349909) (lf 3490067) (lf 101715631349909) (lf 101715631349909)) (node (lf 11215841098488869093392) (lf 14630469649) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 58829979639883) (lf 130307766132901)) (node (node (lf 10805829783) (lf 3309887) (lf 10805829783) (lf 10805829783)) (node (lf 855784546461073558) (lf 138550679928886) (lf 855784546461073558) (lf 855784546461073558)) (lf 12396576851988690042896) (lf 13355938164705535279146))) (node (node (node (lf 756683911430455428) (lf 15906709713) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 3391859) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8389107765) (lf 68725718605853)) (node (node (lf 15944596496403) (lf 70927023841377) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288703019) (lf 17046741118) (lf 3288703019) (lf 3288703019)) (lf 97322144410151951708749891) (lf 123710025212065)) (node (node (lf 102815008792731) (lf 3522845) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282405043) (lf 92369177608216) (lf 12282405043) (lf 12282405043)) (lf 1053962173398221003) (lf 13208364209916567142438)) (node (node (lf 6509830169) (lf 3162443) (lf 6509830169) (lf 6509830169)) (node (lf 66524279119913) (lf 15435874376) (lf 66524279119913) (lf 66524279119913)) (lf 51132995624981) (lf 1941613))) (node (node (node (lf 1679517) (lf 811059) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 3391869) (lf 1384489) (lf 1384489)) (lf 1135011022027194524) (lf 139103053766813)) (node (node (lf 99516339658901) (lf 141304224751841) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 14227767303) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 7181492323)) (node (node (lf 6241361947) (lf 3408169) (lf 6241361947) (lf 6241361947)) (node (lf 11363464594523139899412) (lf 102265856147496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 1908841)) (node (node (lf 3422904355) (lf 3391829) (lf 3422904355) (lf 3422904355)) (node (lf 833265998702641304) (lf 128657491050586) (lf 833265998702641304) (lf 833265998702641304)) (lf 1818774) (lf 130307900350669)))) (node (node (node (node (lf 1204359) (lf 13503516619794991923246) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3490145) (lf 55528894308389) (lf 55528894308389)) (node (lf 105016045559987) (lf 138554169589866) (lf 105016045559987) (lf 105016045559987)) (lf 51133398278171)) (node (node (lf 927837191354318982) (lf 14020102025498287898684) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160329) (lf 10201636888) (lf 128105521160329) (lf 128105521160329)) (lf 105015911309471) (lf 69825364451407)) (node (node (lf 12282224791) (lf 3178765) (lf 12282224791) (lf 12282224791)) (node (lf 16040468655) (lf 11274616849) (lf 16040468655) (lf 16040468655)) (lf 1035941177349128326) (lf 59930162274341)) (node (node (lf 2214846491) (lf 3424565) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579116744491030) (lf 136351522422836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040730831) (lf 16712016041))) (node (node (node (lf 1105927) (lf 140203773452495) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 3441003) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1548349) (lf 999920078253801626)) (node (node (lf 5570224147) (lf 1720444884026638398) (lf 5570224147) (lf 5570224147)) (node (lf 129204227498147) (lf 15033475168) (lf 129204227498147) (lf 129204227498147)) (lf 8657444897) (lf 140202699612319)) (node (node (lf 828746454143238280) (lf 3277077) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 797232803100295312) (lf 15301640209) (lf 797232803100295312) (lf 797232803100295312)) (lf 12175328519692063703115) (lf 1062977070778040484)) (node (node (lf 12819095707) (lf 3440961) (lf 12819095707) (lf 12819095707)) (node (lf 31339772813337) (lf 119859250413626) (lf 31339772813337) (lf 31339772813337)) (lf 15101206733) (lf 131407546245291))) (node (node (node (lf 368645) (lf 15906513073) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 3539315) (lf 100617059377319) (lf 100617059377319)) (lf 68723570810909) (lf 68725718556749)) (node (node (lf 29139004497941) (lf 8658083937) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 10200743943) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 141302345474209)) (node (node (lf 120409073885339) (lf 3244321) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550856883) (lf 10201137176) (lf 12550856883) (lf 12550856883)) (lf 6241755211) (lf 131407277777095)) (node (node (lf 123705863938201) (lf 3342667) (lf 123705863938201) (lf 123705863938201)) (node (lf 8120639513) (lf 17046683720) (lf 8120639513) (lf 8120639513)) (lf 5704818709) (lf 68726792478797))) (node (node (node (lf 385041) (lf 1851570) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 3506557) (lf 57727649128485) (lf 57727649128485)) (lf 4228341791) (lf 139103322218701)) (node (node (lf 6641530511650192507012) (lf 3162371) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906349229) (lf 15033171975) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 7181459491)) (node (node (lf 4093878293) (lf 3162411) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447589) (lf 123156577386536) (lf 103916265447589) (lf 103916265447589)) (lf 15906611405) (lf 66527500755017)) (node (node (lf 11476967587) (lf 3178841) (lf 11476967587) (lf 11476967587)) (node (lf 1116994424494424216) (lf 125359358771296) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6510256201) (lf 16980484325)))) (node (node (node (node (lf 1597587) (lf 16040943823) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 3391845) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399648923) (lf 139654889193596) (lf 103916399648923) (lf 103916399648923)) (lf 50033349713947)) (node (node (lf 401425) (lf 140754468831452) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 12080685108) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833775) (lf 123710025195727)) (node (node (lf 2214797335) (lf 3293453) (lf 2214797335) (lf 2214797335)) (node (lf 12819226791) (lf 12214255633) (lf 12819226791) (lf 12819226791)) (lf 7047028807) (lf 13134568224772871192612)) (node (node (lf 2080595991) (lf 3408183) (lf 2080595991) (lf 2080595991)) (node (lf 105015777091751) (lf 12214403126) (lf 105015777091751) (lf 105015777091751)) (lf 14966972615) (lf 61030211084363))) (node (node (node (lf 581639) (lf 17248936173) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 3309933) (lf 30239321546787) (lf 30239321546787)) (lf 8389107771) (lf 53332555817045)) (node (node (lf 10134659219) (lf 140203773386943) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 15436128358) (lf 129205167055019) (lf 129205167055019)) (lf 11806492702015303843872) (lf 1843297)) (node (node (lf 32437673631771) (lf 3277079) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187619) (lf 15704342545) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 1892455)) (node (node (lf 14966841503) (lf 3391811) (lf 14966841503) (lf 14966841503)) (node (lf 8120639543) (lf 128655343566906) (lf 8120639543) (lf 8120639543)) (lf 5704933395) (lf 131407411962027))) (node (node (node (lf 630829) (lf 17248690353) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 3424633) (lf 127005338427555) (lf 127005338427555)) (lf 139100906021037) (lf 123709890978005)) (node (node (lf 83417800140907063963435012) (lf 8658034785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234853) (lf 12080021511) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 9445746397716005126304)) (node (node (lf 120409073868947) (lf 3178789) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 125354526933016) (lf 12550824083) (lf 12550824083)) (lf 7315497029) (lf 127008828350631)) (node (node (lf 1335331) (lf 3178833) (lf 1335331) (lf 1335331)) (node (lf 136901614297269) (lf 126458065109076) (lf 136901614297269) (lf 136901614297269)) (lf 14765695172) (lf 13429720636300764741676))) (node (node (node (lf 647199) (lf 17181909224) (lf 647199) (lf 647199)) (node (lf 89464347826474012186542088) (lf 3408255) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8523341879) (lf 9298167940976811344076)) (node (node (lf 1237015) (lf 3227907) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 15435874311) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 15369789635)) (node (node (lf 10805813403) (lf 3309867) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571364) (lf 136350717116456) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 66527500738601)) (node (node (lf 12013854883) (lf 3440987) (lf 12013854883) (lf 12013854883)) (node (lf 33539064487979) (lf 138553498501216) (lf 33539064487979) (lf 33539064487979)) (lf 5704851481) (lf 16980484269))))) (node (node (node (node (node (lf 286739) (lf 69826438324327) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3342685) (lf 1351717) (lf 1351717)) (node (lf 32439015923739) (lf 138553766936676) (lf 32439015923739) (lf 32439015923739)) (lf 8120770585)) (node (node (lf 1695889) (lf 2072701) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 1105925) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705591) (lf 9298167940976408625308)) (node (node (lf 100615582834835) (lf 3416479) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468971) (lf 16644104312) (lf 7449468971) (lf 7449468971)) (lf 56630151028807) (lf 15772442819)) (node (node (lf 12684894365) (lf 3244337) (lf 12684894365) (lf 12684894365)) (node (lf 1499191) (lf 12080185396) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 128108608659625))) (node (node (node (lf 172037) (lf 17114718415) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 3359079) (lf 125906229436579) (lf 125906229436579)) (lf 102816351084699) (lf 12765570287405265141786)) (node (node (lf 1712273) (lf 1153060608667254972) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 589829) (lf 58827831894059) (lf 58827831894059)) (lf 1144019321196232862) (lf 15101321375)) (node (node (lf 88520954929301) (lf 3260687) (lf 88520954929301) (lf 88520954929301)) (node (lf 26941189365801) (lf 1187912) (lf 26941189365801) (lf 26941189365801)) (lf 58829979623499) (lf 130307497681093)) (node (node (lf 6375858207) (lf 3391803) (lf 6375858207) (lf 6375858207)) (node (lf 855785096552530070) (lf 126456051843126) (lf 855785096552530070) (lf 855785096552530070)) (lf 53331750412365) (lf 61030076801067))) (node (node (node (lf 40134926082057) (lf 17248936113) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 3342703) (lf 56628540137507) (lf 56628540137507)) (lf 68723570860061) (lf 68725718605909)) (node (node (lf 12013756563) (lf 140203706269886) (lf 12013756563) (lf 12013756563)) (node (lf 1053944578930204834) (lf 16912449541) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033730115) (lf 106390194929471084095471648)) (node (node (lf 10404224882845128286226) (lf 3195163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 16912621692) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 13208364209916567371846)) (node (node (lf 6509830175) (lf 3227975) (lf 6509830175) (lf 6509830175)) (node (lf 3825639449) (lf 14630469704) (lf 3825639449) (lf 3825639449)) (lf 6241820755) (lf 1071986469458493610))) (node (node (node (lf 1286277) (lf 1153052362061512880) (lf 1286277) (lf 1286277)) (node (lf 8486322021408760414342) (lf 3187075) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1135011022429913260) (lf 139103053766869)) (node (node (lf 99516339626131) (lf 141304358969569) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 12483354682) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 7181475939)) (node (node (lf 1286173) (lf 3227943) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782372) (lf 139648178307096) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 1044962122311188646)) (node (node (lf 2886000675) (lf 3277139) (lf 2886000675) (lf 2886000675)) (node (lf 136901614280873) (lf 123159932829786) (lf 136901614280873) (lf 136901614280873)) (lf 14966907031) (lf 15906726093)))) (node (node (node (node (lf 1204357) (lf 69826438324271) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3342687) (lf 55528894275619) (lf 55528894275619)) (node (lf 11584834534455803985946) (lf 138553901154406) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 52233044189259)) (node (node (lf 1433759) (lf 1711438235534327868) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 1089553) (lf 128104984289445) (lf 128104984289445)) (lf 69823216672799) (lf 53332690034719)) (node (node (lf 12282175639) (lf 3547567) (lf 12282175639) (lf 12282175639)) (node (lf 11879702699) (lf 17046757502) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 57731139264549)) (node (node (lf 14832607389) (lf 3277107) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579666835947542) (lf 125356405981236) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448523) (lf 16712016101))) (node (node (node (lf 1220741) (lf 131407411994799) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 3539303) (lf 125906229502117) (lf 125906229502117)) (lf 855787295844155546) (lf 122060556427466)) (node (node (lf 3422724115) (lf 1720445434923434046) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 14630469637) (lf 102816082665643) (lf 102816082665643)) (lf 4228358177) (lf 17114587355)) (node (node (lf 6789122479188201341064) (lf 3178773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11879702701) (lf 14630920282) (lf 11879702701) (lf 11879702701)) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 12819112095) (lf 3350935) (lf 12819112095) (lf 12819112095)) (node (lf 1515577) (lf 139650191573046) (lf 1515577) (lf 1515577)) (lf 12396644407632502292496) (lf 13355929156955920744490))) (node (node (node (lf 237585) (lf 15906709681) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 3424627) (lf 96218610196643) (lf 96218610196643)) (lf 8389107757) (lf 68725987057749)) (node (node (lf 29138736029715) (lf 8658083965) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 1187847) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 141302345490641)) (node (node (lf 120407194837147) (lf 3522847) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 98966247473176) (lf 12550840499) (lf 12550840499)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 87046200935750735069642768) (lf 3195211) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 66524279119897) (lf 15704342600) (lf 66524279119897) (lf 66524279119897)) (lf 46734814781461) (lf 68726792478821))) (node (node (node (lf 1679533) (lf 679987) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 3416479) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 123709890928845)) (node (node (lf 117108525703317) (lf 17249050849) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906250925) (lf 14228185172) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 6913024067)) (node (node (lf 2214830101) (lf 3424553) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608667668) (lf 11274879016) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 66527500755045)) (node (node (lf 6644129827) (lf 3424597) (lf 6644129827) (lf 6644129827)) (node (lf 1116994424628740264) (lf 136354072559706) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1622166) (lf 130307900350637)))) (node (node (node (node (lf 1335431) (lf 13503584176538449985582) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3514795) (lf 55528894341157) (lf 55528894341157)) (node (lf 105016045559979) (lf 139653681234026) (lf 105016045559979) (lf 105016045559979)) (lf 51133398212635)) (node (node (lf 1187857) (lf 141304224653533) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 11274616837) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 69825364451359)) (node (node (lf 6715326495144419672198) (lf 3195149) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 11275477032) (lf 11745452199) (lf 11745452199)) (lf 4899528773) (lf 13134568226422340206660)) (node (node (lf 2214846487) (lf 3473717) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091763) (lf 138550545711156) (lf 105015777091763) (lf 105015777091763)) (lf 13893198023) (lf 1117020816129425576))) (node (node (node (lf 73735) (lf 140203773452463) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 3457387) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4094124085) (lf 120960977551514)) (node (node (lf 3422773267) (lf 141304358887647) (lf 3422773267) (lf 3422773267)) (node (lf 129205167038635) (lf 15301640197) (lf 129205167038635) (lf 129205167038635)) (lf 11806195463340117327904) (lf 17114587343)) (node (node (lf 828750302635278472) (lf 3293461) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466419) (lf 15302008932) (lf 1466419) (lf 1466419)) (lf 120410416455883) (lf 1044961022799544484)) (node (node (lf 14966579355) (lf 3473729) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (lf 1008921229322190992) (lf 130307900334251))) (node (node (node (lf 630789) (lf 17248886993) (lf 630789) (lf 630789)) (node (lf 127005338443943) (lf 3252619) (lf 127005338443943) (lf 127005338443943)) (lf 103916399665325) (lf 68725718556701)) (node (node (lf 46731190542357) (lf 70926889590881) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 10201653272) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 1153045214564942032)) (node (node (lf 102815008776339) (lf 3277089) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388643) (lf 116558433779736) (lf 12282388643) (lf 12282388643)) (lf 7315497035) (lf 128108608413863)) (node (node (lf 725166411895472272) (lf 3457357) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 66524279021593) (lf 119860995244116) (lf 66524279021593) (lf 66524279021593)) (lf 51132995510293) (lf 68726792478765))) (node (node (node (lf 647185) (lf 2039929) (lf 647185) (lf 647185)) (node (lf 89462576903014139050622984) (lf 3539325) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8523341883) (lf 139103322218653)) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8707709976289488486564) (lf 15033491552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 954875284410613892) (lf 106993846205060452603936802)) (node (node (lf 6241361941) (lf 3195179) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447573) (lf 125355600674856) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 66527500754985)) (node (node (lf 12013838499) (lf 3227993) (lf 12013838499) (lf 12013838499)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (lf 8120967253) (lf 15906676941)))) (node (node (node (node (lf 1597603) (lf 16040943791) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (lf 103916399583387) (lf 12765570287955625001034)) (node (node (lf 663569) (lf 140754468831420) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 12214255621) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833759) (lf 140202833862875)) (node (node (lf 18143619751945) (lf 3326221) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 12215001142) (lf 16040452263) (lf 16040452263)) (lf 5436416069) (lf 13134568226422339960868)) (node (node (lf 4228112411) (lf 3424567) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091735) (lf 116560447045686) (lf 105015777091735) (lf 105015777091735)) (lf 16040714439) (lf 61030211084331))) (node (node (node (lf 1122439) (lf 17248936169) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 3342701) (lf 56627600613411) (lf 56627600613411)) (lf 33539064504365) (lf 53332555817037)) (node (node (lf 10403094675) (lf 140754603065566) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 15704342533) (lf 129205167022243) (lf 129205167022243)) (lf 11806492702015035408416) (lf 6510338141)) (node (node (lf 50029859676187) (lf 3375385) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187603) (lf 15704662122) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 57731273482279)) (node (node (lf 8191210140627843104918) (lf 3424579) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772715033) (lf 136351925076026) (lf 31339772715033) (lf 31339772715033)) (lf 6107586627) (lf 131407411765419))) (node (node (node (lf 9887797121271134814212) (lf 1153052362330144976) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 3449251) (lf 127005875298467) (lf 127005875298467)) (lf 139100906021021) (lf 123709890977997)) (node (node (lf 83418980732527781374738436) (lf 141304359002361) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315365933) (lf 12080701492) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 1153045214564843680)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6863008549520194945170) (lf 126454038577176) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 2617548835) (lf 3211601) (lf 2617548835) (lf 2617548835)) (node (lf 101717107875993) (lf 128657088397396) (lf 101717107875993) (lf 101717107875993)) (lf 14765695124) (lf 13429788191944845393964))) (node (node (node (lf 647215) (lf 140754200363192) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582280) (lf 3441023) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8523341871) (lf 8265136760400524181660)) (node (node (lf 30238247673875) (lf 3260675) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 15436144742) (lf 4228259887) (lf 4228259887)) (lf 1026937276964839556) (lf 15369789603)) (node (node (lf 10537361557) (lf 3457325) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571348) (lf 138549740404776) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 57731139051561)) (node (node (lf 15235080355) (lf 3490139) (lf 15235080355) (lf 15235080355)) (node (lf 33539064487963) (lf 139653010145376) (lf 33539064487963) (lf 33539064487963)) (lf 8120868889) (lf 139104127590605))))) (node (node (node (node (node (lf 548883) (lf 61030076833871) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 3211615) (lf 29139809902627) (lf 29139809902627)) (node (lf 94902964506261946789871642) (lf 139653278580836) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1549291054011318296)) (node (node (lf 1302663) (lf 68726792364093) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 1089543) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705583) (lf 1826911)) (node (node (lf 10268893331) (lf 3449251) (lf 10268893331) (lf 10268893331)) (node (lf 4228243495) (lf 16912449543) (lf 4228243495) (lf 4228243495)) (lf 56630151012419) (lf 15772442787)) (node (node (lf 14832378013) (lf 3260721) (lf 14832378013) (lf 14832378013)) (node (lf 30239992635415) (lf 116560312827956) (lf 30239992635415) (lf 30239992635415)) (lf 7449731143) (lf 16712016103))) (node (node (node (lf 303109) (lf 17114718383) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 3408231) (lf 99517413531813) (lf 99517413531813)) (lf 7010609527555859234970) (lf 122610379350219)) (node (node (lf 1204243) (lf 2089087) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 1089608) (lf 58827831861283) (lf 58827831861283)) (lf 1144019320927797406) (lf 140202833862863)) (node (node (lf 101715094462613) (lf 3293455) (lf 101715094462613) (lf 101715094462613)) (node (lf 3288719401) (lf 14227767313) (lf 3288719401) (lf 3288719401)) (lf 50033081278531) (lf 125909316706469)) (node (node (lf 86441664369572614550798358) (lf 3440955) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 828762948696850582) (lf 128655075131446) (lf 828762948696850582) (lf 828762948696850582)) (lf 53331750412361) (lf 13355938164705535475786))) (node (node (node (lf 79790579942186610048679940) (lf 16040730801) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 3482023) (lf 56628540203047) (lf 56628540203047)) (lf 4094074925) (lf 51133398294557)) (node (node (lf 801725406134829203) (lf 2105473) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1053944579064422562) (lf 16912523388) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 123710025212113)) (node (node (lf 10404368998033204142098) (lf 3244315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 17046683665) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 13208364209916567371814)) (node (node (lf 2214830105) (lf 3424585) (lf 2214830105) (lf 2214830105)) (node (lf 8120639541) (lf 15033172040) (lf 8120639541) (lf 8120639541)) (lf 5704933397) (lf 1062978719843958954))) (node (node (node (lf 1417349) (lf 1153051262549885104) (lf 1417349) (lf 1417349)) (node (lf 8486322024707362447494) (lf 3219847) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1135011022429913244) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 17249067233) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218155) (lf 589831) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 2214830107) (lf 3309863) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608782356) (lf 98967321215016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 3422871587) (lf 3342675) (lf 3422871587) (lf 3422871587)) (node (lf 136901614280857) (lf 125358956118106) (lf 136901614280857) (lf 136901614280857)) (lf 1818822) (lf 15906726061)))) (node (node (node (node (lf 1335429) (lf 69826438291535) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3375457) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584825526706189451290) (lf 139653412798566) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 52233044189211)) (node (node (lf 1695903) (lf 14020102025498287898684) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 1187973) (lf 128105521160357) (lf 128105521160357)) (lf 96114251522628260181950494) (lf 69825498701903)) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 11879702695) (lf 10200743953) (lf 11879702695) (lf 11879702695)) (lf 15503777987) (lf 59930162520101)) (node (node (lf 8117414157133615939732) (lf 3375413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437233557518980268054) (lf 126455917625396) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448519) (lf 15638241449))) (node (node (node (lf 1351813) (lf 140203773485263) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 3359083) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 846779546229620890) (lf 999920078253801626)) (node (node (lf 5570207763) (lf 1720445434923302974) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 14630821978) (lf 129204361732267) (lf 129204361732267)) (lf 4094042145) (lf 14967070879)) (node (node (lf 720660063086346376) (lf 3195157) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11879702697) (lf 15033171985) (lf 11879702697) (lf 11879702697)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 14966595743) (lf 3375425) (lf 14966595743) (lf 14966595743)) (node (lf 3825655861) (lf 12482838586) (lf 3825655861) (lf 3825655861)) (lf 14027448525) (lf 13355938164155175485482))) (node (node (node (lf 368657) (lf 17248919761) (lf 368657) (lf 368657)) (node (lf 100616656707747) (lf 3473779) (lf 100616656707747) (lf 100616656707747)) (lf 8389107741) (lf 68725987057741)) (node (node (lf 46730922074131) (lf 70927023808609) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009387) (lf 1105937) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 141302345490593)) (node (node (lf 102814874558611) (lf 3178785) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 100065759117336) (lf 12148170915) (lf 12148170915)) (lf 5436448843) (lf 128108608643271)) (node (node (lf 123705863954589) (lf 3244363) (lf 123705863954589) (lf 123705863954589)) (node (lf 3825541145) (lf 16643981384) (lf 3825541145) (lf 3825541145)) (lf 6241820741) (lf 59930565189709))) (node (node (node (lf 918828892453732484) (lf 203416228479026) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833174565) (lf 3441021) (lf 31338833174565) (lf 31338833174565)) (lf 4228341815) (lf 139103322218709)) (node (node (lf 117110136316053) (lf 17249018081) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 14630469639) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 4093911069) (lf 3457321) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447603) (lf 116559507521576) (lf 103916265447603) (lf 103916265447603)) (lf 14832738501) (lf 57731273498697)) (node (node (lf 87650737709102135901454371) (lf 3473749) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1116994424628740248) (lf 138553095848026) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14899789974) (lf 139104127639757)))) (node (node (node (node (lf 1597575) (lf 16040943847) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 3260771) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105016045559963) (lf 138555109113976) (lf 105016045559963) (lf 105016045559963)) (lf 52232909905995)) (node (node (lf 139273) (lf 141304224522429) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 11275378728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866543) (lf 12913153249393756454942)) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 12080021521) (lf 12819226795) (lf 12819226795)) (lf 40136939708425) (lf 13134568226422340206628)) (node (node (lf 4228128799) (lf 3522869) (lf 4228128799) (lf 4228128799)) (node (lf 101717107957927) (lf 139650057355316) (lf 101717107957927) (lf 101717107957927)) (lf 14966972619) (lf 1925227))) (node (node (node (lf 188423) (lf 9372022478413690945710) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 3178861) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4094124077) (lf 122060489179290)) (node (node (lf 5570256915) (lf 141304358887615) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 15301910628) (lf 102816082649251) (lf 102816082649251)) (lf 11806492702015303909424) (lf 17114587295)) (node (node (lf 828750302635262088) (lf 3211543) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3691421747) (lf 15435874321) (lf 3691421747) (lf 3691421747)) (lf 129206509478091) (lf 1062975421309026468)) (node (node (lf 12819095703) (lf 3522881) (lf 12819095703) (lf 12819095703)) (node (lf 3825655849) (lf 125356808634426) (lf 3825655849) (lf 3825655849)) (lf 6107603027) (lf 130307900137643))) (node (node (node (lf 368669) (lf 17248886961) (lf 368669) (lf 368669)) (node (lf 127005875314855) (lf 3375481) (lf 127005875314855) (lf 127005875314855)) (lf 103916399665309) (lf 105180088500219139439820828)) (node (node (lf 46732801155093) (lf 8658067577) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 11274616839) (lf 7315267629) (lf 7315267629)) (lf 15235375299) (lf 1013431976714698912)) (node (node (lf 120407194820755) (lf 3359011) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388627) (lf 119856968712216) (lf 12282388627) (lf 12282388627)) (lf 7315529805) (lf 131407143526599)) (node (node (lf 1008894837821505680) (lf 3490125) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 101717107974313) (lf 123159530176596) (lf 101717107974313) (lf 101717107974313)) (lf 12544200348022960848916) (lf 68726792429645))) (node (node (node (lf 253959) (lf 1693423836756508728) (lf 253959) (lf 253959)) (node (lf 89464347826477860678582308) (lf 3359103) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4228309039) (lf 139103053717709)) (node (node (lf 7822230220957683957892) (lf 3195139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 15301640199) (lf 1433647) (lf 1433647)) (lf 1026932878448541828) (lf 15504023779)) (node (node (lf 6241624093) (lf 3244331) (lf 6241624093) (lf 6241624093)) (node (lf 101716973625493) (lf 126455112319016) (lf 101716973625493) (lf 101716973625493)) (lf 1695823) (lf 57731273269289)) (node (node (lf 15235063971) (lf 3359067) (lf 15235063971) (lf 15235063971)) (node (lf 34638710399019) (lf 128657893703776) (lf 34638710399019) (lf 34638710399019)) (lf 6510256153) (lf 15906676909)))) (node (node (node (node (lf 873787397950718084) (lf 17114718439) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3457381) (lf 125905424130211) (lf 125905424130211)) (lf 105015911276715) (lf 12765570287955625000986)) (node (node (lf 1187977) (lf 140754468700348) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 12214902838) (lf 1400875) (lf 1400875)) (lf 860289795624386718) (lf 123710025195679)) (node (node (lf 2214797333) (lf 3162383) (lf 2214797333) (lf 2214797333)) (node (lf 16040583343) (lf 12482723857) (lf 16040583343) (lf 16040583343)) (lf 7047094345) (lf 130307766132963)) (node (node (lf 6375596059) (lf 3473719) (lf 6375596059) (lf 6375596059)) (node (lf 105015642841239) (lf 119858981978166) (lf 105015642841239) (lf 105015642841239)) (lf 16040845519) (lf 59930565173323))) (node (node (node (lf 1237127) (lf 16040927441) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 3162479) (lf 30239724216359) (lf 30239724216359)) (lf 33539064504349) (lf 68725987057755)) (node (node (lf 12013707411) (lf 140754603065534) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 15704563818) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806492700915523780640) (lf 53332690051105)) (node (node (lf 50031738724379) (lf 3408153) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 16643981329) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 61029942616103)) (node (node (lf 1318945) (lf 3457347) (lf 1318945) (lf 1318945)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (lf 6107586579) (lf 129207851638955))) (node (node (node (lf 1286289) (lf 1153052362330144944) (lf 1286289) (lf 1286289)) (node (lf 127005875364007) (lf 3473785) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971885) (lf 139103322218715)) (node (node (lf 86321931657363) (lf 17249067261) (lf 86321931657363) (lf 86321931657363)) (node (lf 90673421238059478307651620) (lf 12214255623) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530505150531) (lf 1153045214430625952)) (node (node (lf 981871590655615122) (lf 3309861) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 128653061865496) (lf 1482805) (lf 1482805)) (lf 100344827939109294114947140) (lf 1071984270166999238)) (node (node (lf 2885984291) (lf 3342673) (lf 2885984291) (lf 2885984291)) (node (lf 136901614297257) (lf 136353669906516) (lf 136901614297257) (lf 136901614297257)) (lf 14295793812) (lf 13429788191944442740780))) (node (node (node (lf 9961593105864873607174) (lf 17181909176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 3473791) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8523341855) (lf 9298167940976811344028)) (node (node (lf 30238650343447) (lf 3293443) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 15704342535) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 15772475619)) (node (node (lf 12684861595) (lf 3522861) (lf 12684861595) (lf 12684861595)) (node (lf 828761849185206420) (lf 139649252048936) (lf 828761849185206420) (lf 828761849185206420)) (lf 5302214727) (lf 66527500509225)) (node (node (lf 12013887651) (lf 3539291) (lf 12013887651) (lf 12013887651)) (node (lf 33539064422427) (lf 126459138850916) (lf 33539064422427) (lf 33539064422427)) (lf 8120967241) (lf 139104127590573))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ca708ca83136f12e4486c90d136d383e40287449c1b10cc06483ad06ea0db458c4e0b867e0e32616cc2d143938261ed834b06f5381e40287469c0b18e42f04e0384da12da700c4e30e2937fe237838c9bfb235c6fb4dfb89b617826fcc7cb114537de3e6888a9beb090c3a44df3869e0d4400f4df1875a11ec1c848f794ce23da6f7c1cb097d37b60e48c47988e01fa6f5c2d905a612fa6f4c3370719379e3d787a90aaa14ba6ccc8051b3137960e284790979378e06983669bc310d425c4ddf878e377619c843506c9376e489805c9bb31de46ebc4e50e2923d64738b4891e723d44794dd58896235c4464dd381ae0d9a6e8c07f1026249c5058a429b9f0a84153861f0c3a04fc0a1852d0a4a31026e6cce50e2d272e53289ca88cf133c2b184fa88cb119c03484649b97227c44e86791a6d372637186e51816205c6084dc7911a29a44878a771869371606181149b87095c14d4dc18ada15a43984dbf9046096c3b04dbd991a151a6cfc5111b3d36ee2b784f49b73143c6db875f0be2208c4108113012536de00e850f0ebe1d9441182609b6b1ddc3b88bc89b6715bc27d4db1904621926d7c0a1014a1b745984dad807e010c2f84dab80c2018c052880110cd36a63b5802f00622a9c3bb877d15762adc6d3c6f70e6936966d18bcb0efa2dda6d1c76f0ee22db262cc66b18b128be4488a69121e28bc52487a70c2e21ba4b7c96f1212265e52f88769253265c49488769b43093c1d349c9948e27226cfc8210ebd367655e87cd1569366e177806e9b3311ec4564d978dc208e43b04d9587ce21fa6c9c3e710f936461d6887e9b1f362c4444d8d875a22026c5cce114d1362640c8c969b0f29e450c4d858896336a6c1c47b115d3606013802304861ddc13d4d7f996628626bec76b0f0e1e346bdcab919ae2ad26bcc22b0f1e1cca6bbc7fb1aeb117c44e4d7188c2117c6b84d738df221ca2bec22b0f1e1be43f087328af715ec2be4d718ff201ba494c90d14c5240e03f8903125135be220840a9adb21c43e14d6b82b618da6b4c4cd0a25359e40788aa9acb0cdc1b44d6387b622026b0c687115d357e22c88a29abb056c2184d5b8fea01ba4b8c90d12e135663f0886092db29744b64d5799c228626aacd531119335e014802719ad34de3fc8d369aa730b44c94d518dc61d126a7c6e30e91353612b87609a97286c4b54d498d6a351e41988bc941f22ac6708a0e99d322fc67488c09a8b0c6c0494d438f1a21ea6a0c78710f534fe349880b116534f61ed887e9a7726444d8457d8afa22aa4c8ca6d132134e634c85ea943729b450d4d378ff601ba69acc3b12d134ce69488769a6320143a64d2f933229e44d74d2d920e296a4a1ca65128534ae21984b89a53296c52e89b29a4f06ec2534d25915e16244564d2380fe051c490894594ce2512690cce3115d347e22c842a9a3b209468dc5b110c53466279806e9a2f0d2c1ed83a49a2b10ec4464d13921225ba688c86f131e29e45244d0f8d56150c31b4d0d89da176a685c7ff00dd342640f88be9a0f143c2f84d05911a340e52c8d0194da29aa67fcce1131d33f635285ea99f7238c43d4cf99876263a67bc79319cd33d6467868b115d33ce35185ea99ab33544b74cf18d5e17c2677c5450c6d33b632d863099d724344cb4ce98d6e209c04949f194b229b44c883689217242c4f849eb94da27aa673c3e511013396632899499c7295c670ca7914ed337e6598a5699bb1ab42f84cdb8c7e223266cc5050e89335e371871899ab291c52f4cd386ae0d5400f496594aa2592668c4091347243c4d14ccf86723336013802506d1332e27f85ec99931fa444e49c594aa2712663c6eb10dd331627f874498f331e44c84cc38b6e2aa2660c34b07b60e9a65fc787197b23bc43d4cbb929225e6520897899730ce42208364996f232443b4cb5866e0ec412183690e92263c659ca79144932c62728718995f1b8c38b4cad8b6e21ba646c565191932ae19b8a7714fa243c483898f135e26741b384b902320e32654c7350e6615c43fb806e994f1cd4399857109e932662ce8c98994b0af43e44ca3902e1f22650c8c91159327e37287cd0f4d327637287cd19261e9c64dca6914f228ba64cc31f0125325e47188bc992b1c0c00f4c93889623344454c9191be22fa647ca7912d132362b3889a9917106c3184c89855a10b2643c499092e024a642c8df1181320e37e88729903237c45e4c7f91be31f641288bc98f7286c63cca6d14b131de1c5874718eb267c639ca47145531c61228247186330c40054c6f840a1cda636c4990d6e2312635c0c906d131a60c6842a98cf056c3184c659212287a631c243071531863f187c098bf1bfc4394c5d903222fa62dc7370e621e441174c598cd201ba62bc45d0fdd31561ac835b003d314e3e187c905e6159c0374c5191be2272627c7e31145313640c87c29897237c44d4c498a7a01ba623c921188b017447cc8f9122923ce479800a98871c142a287c69883002c02e88f314ca244a61fc38b187b295c61dca7913311fbe3f887ef00dd30e62a18c378d6218b261ac485115930ce225888a986301fc47b8a67124130be490807e985b241c5374c2b89a2133c3e04c29821a17b2613c2570ec930963ad83aa984703bc2ef4c2187a22da260fc3bb078e2e0260ec02d017a05f40ae808100dd) (ReplayFast.packedGroup 6 0x296452d8a6d14ba239c5358a7d16923acc444888d1a2a2c643ec87d70f9a10cc2278b2100ba2cf41a6891314ca3ab448f88ad115e162434a807f1022317c59c442786de0294050805f00c63a9c34086dd084e23d26f8cd0310ed109e753805f00c61a043418b4506de029405086dd118e18e475d8b41084e2ce47448df11632390c65b8a5914da29ac7594df18c720dbc6f84e898ee62c926f8c42716822b4404285e70a2613342ef8b25133b03bc75e44279682029405086dd168a179c2f5850f164a267458c8781084d267659285eb01f6029405086dd1be229bc52e899d1c861814588810d163a11ec6f44e439d12390c58e4df1918e3aca213c0fb0dee2d145a088c7014a028c0418061151e2b441ca8df1162a1dfc65b8a5914b629b452e8a6b14fa3454444888d16421f2c219834d1ae621843998803044a22b400f82c108da03042134df18146027c1158733053a0a5c3e583d70472222458e8a6f1ca237c275ec60516213aee05280a11d7323bc36e4eb788da0e8a75ac34d1ae53ace225888c9d6323bc5a04eaf99c621da756c46d0102017c23d8475163a2c841a9842b02be03042f54eab91d61b7271ace350e8d3aa61a888729d4f0dbc05280a11d462d047368ea591da1b72751c7f3014a028c4748ea18f1a219a74fc47511593a7637287169247248c03f4e9b8f021cc274cc7f318a13a5e40188629d2b394c1c64a13942a284a483c90713260d9c746c0c90bbd3a1e00d815b1c29326e64d87a89cef1cc43a984d89cdf239c4718e6e9ce3028404f83e71cf9393e3e587329c7710cc4464c8f8882223253bcb3d1032218a4f7c81f10322ce43758b3c921f3654588490590de09ec6478a4886df0dbc5a48e71168a2334746890f120a21fc5a049059d1a39dc58e836f1ce22d145a489ef0d0e18e47448904921f3a3473b836f1ce22d145a489ef0d0e18e41d68e3b1682241605280a31c9e1dac43b8a5714b2243c4828a7714d622ac44488030f96218a727c0a501463a1a71dcb1d10f638ec2f684ff1c9e360c3b58a7d120e28a43c98787162a2ce4749c6e31be938ee43d8b1d0f1a38ec6ca8b191b06112c73f4e91911a084c747ca7519d60d92746ce7706de39c43438639010a020436486b90c522d1458e8b49010602042538d8314ee243c534888d0866112c21d8b1916423a2e1a6842a9d13028404f83ad076a0f0458c8b111cfb03bc09b4e779cee2d041ca8e7c9cff362c4464e7d9cfe0dbc7388b451cee2d045a488c90d0e18e405280a3196e1dac73e8e8790ce21943e588031d0b2224741cd8b115539f673b836f1ce239f2740c603162139fe1b78e71168a39dc5a08b4911921a1c31c80a50146295c52c890f120a29dc53588ab1112200c3e588631cfb1b244784e779cea2c4473b887f0d9239ee5988e798c022c9273bc36f169239c45a286870c720214040806100be0f6c1ef846b16322c54466844b111a29a4537890f120e29dc50e88ab115e200c236847516420d4c73b88ef0d7218a42154e77814a028c43d876b0f0e218c3c68b390f9639a459a4a119a02284273ac0a1013e39ce08683e1026939c64f780850102199433786b89ccb1bac3a24e3b81022b440318a8f022a006c05d84f70bbd332e07d8cca9c4b0cdc1b24a2589fe3892484c0c9121126664cc8a2507161d1c2368803117d38a60748380872b028404f83ad07760f4c71d8b1c86df017c03186a30d5a1a044f78b31014a028c46f8e29072a31444338863100622ec40f8b39167a1bac3b580830102018402f8e6516821e343c9887f166a0dbc58a43958d460e54737cb411cdb39945984e0d87da03bc1f8439580be018c35186ad0d02237c714887b10720e521b7c36f1632118c1098e0d121e28943a38745048613fc58e85ed06a60444439815f086208041604e0d931e286438c8e0d1213136c2ef436f80c62a3c1b7837510e6177c26884f6872b2cf443d878716721bac3c68b350f262c543b5887f075a0294051808301022b4443188bf0f9611b41ca8b1d093e090c48485ed01f60e444cc890f143239a458c8d95069a0454735ce3710e539a61098cae92132ce40428ad109fe144c3a484d5145621cc4848335133e0e2a1cac08515a20e741ca85ed10e6399e26a85129b0f361c4cc4e658bfe2c92731cb251cc3180458849ef965227bc72fce5f16611eee3dd84309cbf17cc5924e5d814a028c432889510c1396e05280a311d239663c388649caf1f2c38a4e4d81ae0da250fc2430e8d27be59486390d921a6459685b71c7e2d0443f887b1a82393458c878d13de1e4c58a49ef96722cd4371876b04262c942728cb11432287c4878909149227bc43785d7066e035c58e83e1162139561c58e5394fa394652e899c9c9b36547268b109c9f1e3459a4e4d8bf62c92725ca7d1c9329745144e4784260d946728cb09c8b1f8c41b4e438142027c1d683cd1c75390637f87c09c7f2ca471ec5f9164938ee588810d026938e61c58a4b14da266a71bc01900361c2271ac243162932565688a8f0e023252719c34b1c631bdc4394e2f84260db2716c3e7026d38ae041808108b234f424f4e29814a028c40c87e310c5389e21983649c4b200c3a24e238cca18b2710ca79131d387e21988a29c3b0f9443e4e1b98f61c5a70cc25d0ed1385e3bc8b249c2b152431b4e138e12)) (q (ReplayFast.packedGroup 6 0x1a8c7768ef11dc6218c3f18edd0f961dac24d808d08da36b471c838b1332266c4cf8a7914da291c50c8a4b14561d246568ec911323bfc55587cb1a6e063427f876b113e372c0c58b871786145438e820507060e041f38dc50bd932b6656871509ca2f126b8c76b0f1a3b8c55b8be717462ad457b8b3317fe2edc5ba88631a6e0cfc1db82430fc635c40b2838b1802227c6e5899b133e1bac31c8bd914da291c2db89a513f228ac30f8dcf0c3a1d1c0a084090b06149421b8c469ddf38ac7768eef01253c0e1218f018dd631da77bc21f0e653bbe35b8ef49dcf36947734dad9dda38ac47186ad118222f46c48dad104e024c0d981b70c6218dc2f886691ded3b7e4718d409a8b01046a24e399dda238c7158e391de63bbc76f4ef3904e125c45f4eed8d6a31fa774cedd15fa2ba45788aed0ede3b9271cc8e31dda31443f987e30f9638ac6a0887b0ed61e4c41c88bd117e1ab435186b50d6e3bfc71c809315d23bcc57a4e3988da126c7758ee91c713bfe6e58efd805a00c42ef4ee99dd210d477dcbb11df32ebc2f98bb49c732edc21a83391c713bde26985489ddb238c7158eed104a209c77780930d6e230477ac1b70bd53bce2f98aec9ddb238c776887a9de3217c43287f90b693bb64718e2b117e22f435a86b70d461ab43b587870f1a1e4c7718eed0936024c777c03f008617b2776c46d0866127c18888630f9622643f18ed50bba38e4775c339066e2e6271ccee917fe30045ec8ba317ce2dd412186eb195a0ebc71c4ee99dba3b9c1e18ed917b6391c5e54ee79dba2db45b88b6f1dcb1394656871518ca293a771c84b0b6a15ac44d4e2b91c6017c03087571896227c7718ee5117e118c3ab8e2b113d3b964718ee49dc7238c3ab889f0866312c3e5845916323b8c772c83910f53b8e7518b35014a028c47188bf1cb6219424a8b390ed61e4c58e8b15066e0ebc76c4edf8126321c76f4ee1893a3b7e35b88c09db3084c76c8e689dbb1b8c3728c089db7352c13d491f94ca247a76ccce506c93b5e26785489aff1d146bf87149dab00b40c48d369ae32adc6b88b8c9d93312c44f8ec91d9a34dc767c02d00621782766c1890bb93b265c38aab1ae128fe5328a3e9d5b0ce41b24e67892a0eaa71fcc75071537ce3e688889b5f08e43a44c95951e2b446f949ed94ba27b262ac42510e528761a988728f73297450e47579c7e2d043dc842706de020c0408a8f15a217ac2f3875711ba230443f839d093e36bc4398421192a31526d7c7b91c7e2d043ab88dd06de021456888bd0bce21ec3a98e668eaf109c71f8b410f721994594865f16621d5c73a85f71621250652e89408eaf2d2471f8b410f7223a43ab4cd39d9e29fa64ac4d30c6d1d5e58e836f1c7e2d043dc85eb0bce11ec43f887b0eae1dac1d68b1d09fe03ec0408ad11672325408a83e707d22c6458a833704860e344cf8a4714563ab43a54c9595a2021400d85128f730dbc5a287b9118e23646d747b999a62c745a2836f0c7217ac07d87b9163232547648b2108de3972764c639084e2c741b785eb01f6179c5478ad118aa134c31b84211d922d2475cc47b1cb932562138cd306de17ac75c85e715a20214766810710e632547334ecd8bd602045478ad1010a018c08a80bb0bbe17ac00d88731d9a1be427b4e6f87d622023dcc4271d72196c5988e3f16820dbc2f58cd301022b4404280631ce22c4408a8dc501823b545a488731d9a18dc3dc8e6e9dab17ac0608b1d010a018c76b846d090a3b545904ed78bd6030407d8b45163a229c0418081010a018c25381cb07723b54590843b067e12e4697838c9dab3a1c21888731d771efc31b4eb986de38fc5a080a50142017c0318eb90d09397619b8eb3075e3972669ce3f16820dbc75d8e3f16820dbc02f80630d0a17ac2f3811119a53b4e3c6888099a739d402f8a8f15a2021466985131ad213542ef8ec301e5334e2878c9519a621ca4e3ca5d138d38fe71f84270cb639b2768c6eb100a287a6accd59166939765378e51071926864dc89a08eaf109c1b7808300c22a3c568808500c6143c3ab887318aa3b1c31b85490fc6205c3e181ff057d1d5e3a787571cb93b3e63987449d9b006c0608e149cdf39bc45e4ecb8f7e10c2764c36f1cde2302763c08100be3b16062815c99a72a3c5688cd29d870d2c4394ec1951e2b446f98872884f0dbc05280a100be018c213867d1d4a1a0a75fc8df1d4f207c45e4e6399c622aa722ceaf115d38861ae887293df02940518803100a218c3f18b3c9227116424f4427884e2d04489866f1cd9109e4898427166a0dbc030805f1d4e39145a488c110fe21ec45e83ad0ed6207c4f7879310722ce458a889d086638ac2318b19092a084c58e833704860d9471089989c8b244c3378b31165a1a2c4538ea7084e2cd47568d4116721b8c46988ab14fa29745148e451c6a2c74731887e9c8b02940518083010a397472288669c6b1dac3c98e349cc70f847314ead814a028c40188631cb61f8c59c880516793a9e47489129c87392c455491386de0294050805f00c61a0436e891314d723bc1ca8b4092270dbc05280a100be018c34086dd11de2d0448984271c2e2cd2489c36f014a028402f80630d021b744898eb094b709443b0491386de017c0318681084e2cd45a28639014a028436e88c7165a2b3404a8a8b10ee) (ReplayFast.packedGroup 6 0x279e572801e93cb2bc400f49e395a2007a4f0cacf003d0226044801e810f021c00f40438086007a020c041003d00ce019801e935b2a1400f408b8116007a01fc03f003d01764d6805c801726b4005407f941601fa47fca0b11fd274650589d0926b282c49a46f594821bd248cca4112312406520890091fb290447e49879482261a4acca5512b1249e52a892691f7295447d49d994aa27d24aeca5512b924e652a89389263295449849d794ce28e24e6ca67139925d65338974925f299c497497f94ca25fa4b9ca6512e525865328960937729744dd494b94ba252a4eaca6d19592536536894c938329b44fc49a594da26924c6ca791319247653c891c937329e44fb42df93720b7a0d3c9b9034d05e64dc8178935326e44d4458b942a162a4abca1512ad24ae50a892a8173285405c49bf942a27f22afca470abd132e52384ca924b291c49241ef948e07ba437ca5310dd26f6528886e93772934437498d949221ba4c5ca4f10dd1bd650b86f48b8327942e0497f93c217024bec9e70b8125664f185c08b1727642c5455f93aa157a4abc9d70abd132e4df84ca929b26ec265494b937a132a495c9c109950d264c68348924f262c1a442df92fe0b7a492c97d05bd07be4ac81ee923b255c0f741a7929a069a0bcc94b02f102e649580b880ff249c03f4919924a01fa02ec91d00b9245e48b805c9203246402e400b9202002a47fc8ff001523f647e800a91f723ec0054ca58e0e32927acc6e51dc932ae1d98caa9c8f1df47234d7f8dc635fa73bc7011ced36e600b8db89b6f005c6db4c71807231c2735c0c51cd538e63718e389e131be47ac4dab814636aa777c8d11b3134c63758d309cd3010c7774dc586aa3c2268fc34d1a3d36fe3b88e6899471c0c6df4101806e0402284c6ff19450cae04d832a839b02640e640dd804a037210bc027042d08660138218820700dc081424b8072092a124c039049113ae01d850889d300a42754047805213a2011c023008d16b604e85ac8b5702742d540db804a036a515c0a5145535a60218d689b7700c46dd4db3806236ca289c03f1b8913e60218512809700c427c403d807a012a2dac0a50b6903ce01680f281eb00b407a40f7805a03da199c0a30665075605081d483b302840ec4049807a012264cc0431931045601f811484cf010413342618082098227ac03109e903e601680f8846f00bc11b41d78142075a132c04104c909a6020826884c7010413144fb806213ea27bc03109ed13f601884fc846b00bc11a4231805e08c2119c02f046508be017822e9e5b00b47964ed78ac63b5a233c03108cd3dd63c888809ee70d4c7864f7183960f1425c4f6f831a1a147b6c06d08d53dae2a1862c9ed3150c3e34f678d5618b27b2c7931105331e2888768949729b45258cc69ec7217c2c988669ec33d345eb4f5f835617aa51aca4714693d763db86349e8f0d944c9ca5d132528c65368a30924318145e149159e96202c03f892114ce24547a387d50fa601727adc2ad06413d663f587c10ac61cc27abc1b508553d563f287e700dd3d4e15a8428923f247c03f4f5185ce0b027a7c6a311813d362ff8bc29e9719447a4c45311193d1e445888908a61144327805c9e8b0c2c184838a9e8712347a0c691115d3cfe069845306cd3cf60ba836692370174505891a9e7718fc5ea456d90be15b44324f3981f60e3a79bc6e317b13cd634c85e691ef23dc00548f980ba23e44c14d6d9ada10a24e1ca5513853cce17e82fb07153cc615d84289e5f03241b34f2d817a05f407b4f2b83f607e42144f298c7e2222793c2e308513c9612286ef0e8d3c8e40288aa9e430af42144f1f869a10a278ec433040a0d9278dc6870bcd3c6635688c49e2f10cc4454f158a821362789c431085205fc6294f118f961f0a6adc7f71ab53c3e38b871d0dce13a2786c257074528a652e8a290e8d3c2e19f848508153c2612e83aa9e0f199444f8f058c6218b4179817f191a01ba778c1b7094706ec2f544a1894602342504eef89263262776cc7906c93ba633c867700dd3b9e339867500dd3b8e035806d08c53b260dd84a49c731db443b8cdf0e9138ae1bf837b031203d26e5c43b1775329e6538dad80621cd2515c56d0b69244e46c8eb29133238c7158edf1c7236b444c803f0082021c0448a8915ba33046438a2b1226227c6288dcb0f961f8c3fd8d3703161fcc544801515f208c41c083351dd128ae76f889915fa00fc0208e3915ba330457088e3190e2b641218ae90eee22fc401881916021bac3a38a2b148e267c67d883918a211645728e1d876e35c619f846f071533a619a8872990f1e4c70e48999dda38ac4718ce91dda238c7158eef104e0c4445e86a31de21e4c7778311104e238c71588bd0d463bb47788ee310c638e476f889915762e3c5fa8bcb1a6e11846e589998be62f6a44cc8e31c563bb471c8eef104e0c4424d88bd0d463bc4771886311322e0454f8b9b174234dc2308dcb0be62e7244cc8e31c563bb471c8c871dde209c18888bd0d463bc4771886311322a8c5d78bb5170634dc2308dcb0be62ec244cc8e31c563bb476f8e391b5a11b46438eef05ee209c188849b117a1a1c3518ef11ae23b8c431833f11322662656ca4b10dd26663f187cb152e3b9c69b8dcb031a3b3244cc8e31b22090c76f8eef0622209c4718e2b117a))) (q (q (ReplayFast.packedGroup 6 0x298c8308c190bce13fc82c50619f6a21da82cc87f10f61dac5e990591a823a4a82cc3e10c022d9228acb970672306c5bf8b4916162b2460383f520b230648308a89086a26544c78c6518e63504607851517a541965338a7916ca0f845d6451590fe0eb443d876b04261b8c529898d0e321f2c2ad8eff0b7e16f444d818d08c60b2428a87dd0e9228dc11e88f2a0c32f4c43d906120c71e1c607506190f61dac43f83ad168e2c2c5649061144633ac544506184260ce4372905f144e1c5c38c84db0bbe176c064863906d2263c4dc898d0a2a1d143a488090f3608f431088072039417e50d89910e3224241b45059980e2dfc7da83cb204f21dc52c8991151107be6a1902720b22ff45fd8ab316622dcc5f28b8b20361a4c34a8bf717f20f2c5978ab115e62f1c3bf887714b2297c4c881ef17ea1bdc3f9878120bb40fc399505b821a17aa82cd0271a86414c345905797da41562ff8bc4a0a7350c828d0431831413e378904d8b7a27520f7cc7306721bac4ea85bf0b7a412c3a38809124623ec153820703dd412e120823d1861409e6a1902720933064823d04317f9411621a8366a08717fc5e9503f840a377a813cd43204e2dcc5fc8b8b079640fa820c8051cc7398c43b503f9f3629f46968877207b1dfc5e350279a86409c81dd035182d40e643b877f17a140d62ff8bd0a04f409c5c990298bfe2e12813d0291f3629f454189931c9234b4486902716f611d421a9035078612dc1398eaca04f3eec3ba9026a06f0f1c43b5035886a11d45618b4116f6406c1e18c11096e3ab41368e06a06717b4818c10d1eed40a68148475086a22bc53e8a83132634b448690250dee40c41e38ddf10ee12dc1398fbaa06310d45bd83c30fe63ab41028732a04b10d46058b77204a0f1c6ef902f84e612da816c7350e620bc4117502b9b8216d2814c76b08ea22bc53e8d2d0f024092813c87707963eea812cc0b16ee0f2c43b5023821a0e92810c43d203f083c1b2501b8fd2406c774889aa03b16fc2de81411861406e3ff86f9113a0bbc17287370f861f1c27885991b7940664e58ddaa02b1be43f487c1113622746469014a02f269c4fd8dcf081140560c6867ca027243454150119f0e12141d882431ca63f32807c78d0e6540363c1887aa01729f453d8a8313262694486900986ce102c7b884b902ce02ac0c99007828e0374802c931128d400e242838ca0031bac40289d51fff29ec4554ffd8dee1e0c3af4ffb89e213627fcc6f70e613fde2c785b49feb12242438c469fe721c41d24ff181ba23f44994fef8f0e21f27f6cd4117e92496108843706520a844924feb87c221fa7f4c14318813f9e49889169fcb290c4094fe38f0e2fd2596cb2d002e004c00a89e49fc3263c5444fdf93420e2a7eec33913a924963e889249fb724e44914fd986aa098a7ebcf871fab275453d4cff88ea2a2467f88ae9fa725146174fd187a20f1c5b34fcf9f9e0efc1e58b809f9f2d9c1da8b68951310d45444fcd867e0e2a7e5c2af0f893f262ef84cd0bd93f1e5fc863f17d93f1635a86b7002d3f0e7d184d50bd93f06237843b096d3c4e15e8f129bdf2dcc6f78b4a9f7f3efc5b483d5169d3efe1e083bf16953ef65d387cd17453eee5b985ff16d93ee60da815e9f6f2ff431f8bf09f6b301c3bd8b7e9f67356c03784f30e6d3ec618c831d04053ebe12d87689f5b2ea45de8f8718313eae15e8f550f853ea67aa87c09f4f02442cb8fa58f9229b415f4fa3808600fc2f64fa183961b12703c6eb1c0d3e7e047859b1f3b04542f64f8b9f163e6e23a88ae9f2b3e547cccc150f9a301a7cbc1b502b93e5660a8f89180d3e4e76e8f918f9a1c527c7cc15180e3e3621d8df69f17360c5cc4f898dca1c526d6c02f1b593e1e24288ae9f0b2ee45d2833f090a1022749cc0716fe303c7498bac9f0700bc016837e9f031c1c7bfc34f10e53df641e88490f813dee38288729eef3ddc7bccf790bfe18145ac4f79978e180c5a94f7797f22d843008bce9db31c043af4db9869e21cc0fb837a9b6f027c01e4cad995a2da41dc8b4a995b0f3c1db8b4e961b057431a4b0997e6180c5ad4b0597e618fc5f34b0195fa1a042ed4afd8bbe062c2ed4af982220e9257ac2e10f850d761ae803f00820ea2578c06b02b92bb6017802d07052ba602180410ed12b963e18ae18e6e29960f98a6495bb2d341f08b8095b31be43e1873303fe299256ac21319712b465d183e116b52b3e1bf837d05de08c2563c5450a7a189c557c4f70bb52a2619c83c3150b084c1b24a7988de0edc25b4a6d8f820b9c3e44a6783960f3c25f4a6585c608ba52ecc2b0df213cc2a387c094ab08446574a538ee23b62528c7011b71293e3808db6803f2aac00f4a4d953e2932524cac71491291e5598a4694832b0c5204a39959628e250bcabf142d28565538a1494172a6c50549fd952627f24fccabb13f127de55b89f693eb2a5c4fa49e79546279a4f2caaf13c9024e547809293c72a3c4f149e1951a2782019ca87006526b601089ac807b00ac01e404980560122011c097006a008a049ca890125005e00b8092802b005404940138026024a00fcaed003d2936570801e94932c2400f4a4795ea007a520cb05003d28e6586801e942f2c0400f4a1595d2007a505cadd003d27f656a801e93f32bf400f49f795f2007a4facad9003d) (ReplayFast.packedGroup 6 0xc960f783251e0e40ea851c01700260102850c36702d2102a84fc60316c542763d485550f5d402e37b87e12015426637c87ed0e6d422e37b900b8f021cca783c3f51e0e2b2c5a48b7f17c6306433283cb113e226c782843305e624a460387e92116118a783cf0717be2dbc1e58aeb164e402c348868f2127405452c8a63132226944869091867211d421a90909e0f424c1e190930cca227c44d82f308663b3c1fa90991f361a1c78386310c5a018c0428b41183a24a42f08b350fd23b5a494c2130ef624a4756509b84261c7284cc665113e10cc19c9097a11e29f2849c665113e10cc19c8b7b212629f47e8908ea12719947678b151e0a1a1c7cd508f93260d9c837c0c90bb90c960f7832516fa306c837868710f617ac07d908f0f1a3012847c87f07860ce423a8a89086a263c4c88c3b13620e347b88bab07c22d8a837d06f0f3d4026541890d14f6269453e8993067211d421a9008a0df33fc5be432587ea0c945a4908517c50c961928b2915562dbc5938aeb20161a1c348868f1e0a19a462c8d9120de2f643ff84752126423a84ac3051a45424e21a833914fa29ec5418993134a2434848c367081612dc7b884b90156059c19380dd1262248a837cb291556402c3438f0518b219ac334906f14fa34dc847c89d05d611d4456880310c63fdc2f34f05913e3c1444d500b8672182423a84350786402c45750078156401a846c7ef11390c961fa8665113e0c9444d508b82fe062431a85e12113165c76b50879fda102a842c665113e226c1798ecf1e0e420c0c4806f191a18d405e8f96a10719942ee432585e617740c4846283df07bc1928b8b170e276e2f98b8487f3276c2d5432583de0c941fc908197f22f5c83fc5f9178d41f640b875e87f307bc1928bd717ca16dc1fc907b9a862fca7f6c9a915050fe65b983391512263c4c686e31fd90c960f7832517c62fc41fc90798bea30621fccbe30b6e2dfc1fc90779a86301a838c5f716c90fe619c887b1512263c4c686e320c50c960f783f9064a41c434585f517a941d61e5902186724082838c5f520e141ce1b485cd90d2173438c507187f20f2c80a906994ae33847cd501590ee1dfc5e14dcf86ae21ca192c32517de305c3458cff0f3f350c6024325864a3e6c3458bd517da41b43458687067217dc5ab887f0bd60eb41f080fb173e11d41c68cf9151113262f685eb0a1e142c35c808d04c50c9653d89c114fa0ce41fa906917be2b045818b3f17da16dc31d868b1376187c30e86e1027e050c0a0852319fe300c16f8c11202a1fa444e889b0f8e063417283190cfa0afc2b781f30e6d0b7e2648a7b13822a0c6e786f30a4a14ac3cf88f711e6376c617843d041e0c9416f5069a0d21a2c8368a7d20df264c544506d9a862f9a835c5b90b7623ca834ccff1506243453e8e5113260ce423a843507863dc425b8ead04da0e2c43d887f0f1a2b421fccb6f07f23f8e2fa8b7a87f32dc45b7863b0b6e0fe228ac5f716950fe63458ad7152a0ce423a8435115e29f453d8a831ca226ec4d289c1121a102c204861d1ee2050c0a081ed09922d2c47b893710fe04041d683e1071a2da20f7c1ef07f22fec5b98be517e62e2c28a902717f1145619c8b7317fa21fc43d851517ee11d4544843519fe263c4d18ce1081610244568619053e200c3f1898d0dc21f0a28ac76b075a0ce45b982130dca417c53d85149c8b1a1c4bfc0fb0bd514565fe8475115a20147f143f983de14541fc8b67171a2e545c4868b08ea22bc53e8a831ca224344bf8b930ef639124bfc87f075a41a40e5897f15b941a643f83ad163212e42198efea05f16fc47d4e4588ea0f44722497f9f9a090c6a08b8e87f314540f7833907f225fc1e5902717ce1a2c23a8435115e29f454189931a5a24341b2902f10ed409e1e5877b204d40463e5889c9bdf1f7402e8a3c92ff37bc5f38c030d1625fa800c26d1f9937be67f83390d0e1a2c5f6887f0bd60eb407d8475151210d44c78991187626c41c68f71173e0f845ab43f987f20ce428a81ef0b862dd45b8868b08ea10d44578a7d14f62a0c4c98e511a5a2694486840b08123dc409f814320022dec7e88def10ed40065a58435067221fc1d683e1096e3ab41b38b6905a63ccc10680dd12c70aac4bc893287f314540f783f916ea2dc44b1876b10f62dec6f7c77916d9258e3458fbb16f621fc4b18d4116ed258e1d686e515ae2a5419c8805200222ac2df85bd14fa29ec5418e511c92417c4868e070e8a083427f88f70bda258c07d9003075a2da412483e105f610d46f743f98a2a07bc1fc8bef180a1a2c67f43f986720fe480886870d162f9c5f686e5042621ec2f3887f0ed613fc1d6905f144e383c6a08be8a0cf2cdc57d8c46a0230fe467f8c0312ff2f2443f897f1a822ffa4bfd0110c022b421fcc3390b860f2c1fc868b17ce2ab459586e504261dec43b8a59143626444ea87170e320d941b480af0f9e1f44263843f12fe376a830c21320bd0fe61fc877b20b31dfc5e443f987960ce42e1887714b2295c50d899119c222bc4558489090e202c1fc8be715de2cac5e286e5042624644c6871906d202bc26e85c087f30f2c43b8a591322270450d83f90bfe2f221fcc3cb06721b94109871706ca1f2c3cd843307f2229431c86208a2b07bc6038b7f17e22e5c28a868715120f0c4ca8ceb18e6)) (q (ReplayFast.packedGroup 6 0x246c6178a3b220a22b453e8a7b13262694870840aa20b0ce4220880d060a10243ed89a713262b52668c33919a13f9e7f380dca2070e1430490f50d0e440680488aea1ff201460550fd821a0e942f683a906aa0d5c2ed84cd008143ee343905aa1f31e8415550f78a7a16d287acb9d20b62d52879c10d026543c62bd86c4a1df17745ef50ed8bfe2c8a874c6031605439e08b8f76a1c713c42ed50e1867240841b38901015625240a3507783de43845fe8b7f078619346478a6f132617d456a9077183143860f7847521c22dcc87190e707860ce422090e9115e29f453d89931a020d9c2e88c8ea1d30ce4220819f0816269c4c9907b95aa41ea873d0e316e6182487483c3165e2ac419c84411c9e439c4564e4f867211044068811060a2fdc5fa84090dfe1e1c4d389a9132629d47568ad5111608147278bf2a1d32dcc5978ab115e618241e190e8a1d70ce45378a69132626ec4d1840b081207b43d282ab00ae083c0a380d106d543a619c844121ca3494873ca7d14f6264c68089a520764084647840b0ca6436c4a18ddaa1cb0ce42208919123e25248728c8f1116194c32a8ddb19a340841688cd1131d439619c8a6f14d2264c4d190db0815438e5b9833908822fe41e5892917e6438c52c8a571a022694670888b081222b43e5879d053e200c86987c317ed438e5fc8b73207b40f465b50e1867211043268c8f14d2268c670840b081222b445786910be62db4537860908820f0c182899306723ab4810836721b6081c2e38949137625e486fc7a50555437606c836aa1b70ce481d836701a2051a86cc6e31c8d0c962fa90ba83df0fd40f7832516322e5486c9085170d43664ed8b8aa1af1b945c84e9581f63a5286ac89f113a1ffc62c443d8dd21b9c47b432583de0fd41928bfb166210f48428bd6887b2ff45b98b2f15e6182421e90cf151241ea869c6f70df22fd4868c80517ed433e21a84750672263c4d18ce10816102445688af033e0c142c4879f9206283434b443da0fe2fe2192c325087a306c3cf90cd8bee2d8a865c5b90b7623da081c0b10205432637c8732a18f1bdc7fe850f194d43160fc82be8f3f2df41e18b7d067217d460b847521862a243cf50c3931e264467088af0d0e17ac831810d1755418e4cd8a7b071a3914457443d864a07bc21e8b7f07860ce4861906316ca42ce21a90b2a0c7430c5bf85f518320ce46a18feb10f6301c5d68a89131e30ec1c5824320c5430e2fa8c190bee2d94860cfeb217f11bc5d64fe3931a286438b443d887a3f8c85f8fd116f542fe1e18fe2a17b097428890a2a17717cc5e750b5812e026c13f48a1a18222827f1c609087a3f8c85a86910d1e11d443e88ad217a1a1c85d50bd867210d485985f521730ce45818b3f2172263c61d89a3071a3f6c058840aa1730ce481d836701a22c0c59f8fdb2172266a7edc38d1e8a3f6c08050bb867211d421a90b30bea2d8482d8ba8a17326942059095081142d6304887d1f3542be219889e90fb29f44c9902120760ce46668a83121a29ec4d28475086a42ac25b840b08123ab41b3832703be03442fa81471606251c4a488fb12f242a4155443d887a0f0c43e4e75963a39d4588487d887a42e443e833907ea42ec8578687115242f485f89a7216a227c860c433081642de09c86308d831b0425c50b5a16a1f2c19c866b086a294c85b8d36a17b0fd44018339113a226c2198ee30cd63ab4231898f05d6268c205813910c616d42c68636a15f10f443e90bf14fa3e6a43ec87d04260fd47cd8687217642d485750bb80be01843ab8463113d42d685a8f050cd634da857c3f5113a226c771866b08c62274175889b0cd61d5c21988a90d0e084c40183f5217626444d88f71215d42ee44e82eb113619ac3ab84330426200c19c83f506ce035c857d0bb215d32ee0a38cbb055542ee3c6885ea15f019c8578b5a90fb21f424490ba90fb182443e868f217942e685c8e9f14fa42fe4c98ddca1733a7c21e90b90d1e1a4485ec47514fa264c81d82130c1242f4541890d086a12e404c8f070fe62bda85eca7d132640ec53d89a5041e081c10983390c120fd444e889b08661d5c33583670816102423180d1028e019c4a4894512f22a0c4868a7d1c92081425c84b701320c9c1368273185e0aac7038af715f61bdc3c18ca8a17322ac541890d2172122485550bb9506243485550b98c1210f4455887d94fa29ec4d28a83121a21f285bcd41157542d63f98ab690fb264c81d8339199a394423a843519fe3dc425b8ead06ce102c2048327065209b410380d1028e3f344a3894912f20aac85488fb15be2b4c57b83e10f1a21f2854c5b90de226ea21ecd91162a2a5c21e86871e0a3164335866906720fd48548803115210d48578b4b2167035c7b890b19a760d9a857c5eb0bce042c083815d0c6e165426985491f461fbc856c70705661f0a854cb15152e10f43438f0518b20b243488ad71626182423a90a9115910f623a88af1b222a0c4868a7b134a29f44c9843508ea2b5c58986091d5a42ac21e90a8a15710d40e284b8887b10f419c82cd08ea1022854ca7d132640ec541890d14f6269419c8475086a3c1c25b840b06ce01f4853c0ab214b051c4a48987065540ee19c843f1fa703641b34f079506243453d89a514fa264c19c8475086a102c2048367096e02ac0a382f91fa5) (q (ReplayFast.packedGroup 6 0x2dec60b8bed0cca18c409c8475212644ee19c84351ee2102c89cc9a51361424e3458bed0d0e25641d890931322418a60ec35d0bfe30745e851378eea090c43b8c3d1f9930762ff868b1f761a1c1e58475178a0ce41fa866521263b3c318862d0bb617744c781390ac605f44d1840b183a10cc0308d371145424e3328ecf0bb61774318862d019205f405e815d099e158c1b3808f010210cc2a487ef1145420619c909286bb0d748405135890a44ce82d8ba0a12b0ce41b3840b081203440cf909486bb0d747cd91318d162f542fa8beca1731fa44515093887e3cf27d6c55d18890d761fa835d21263e1c7d685f51739424e89891330d1e1a44849868f0d2218242fa8ba9090a0ec461a843521710d761ae91338bee180c5ef4de3867210fc6f150b3867242ca1aec35d22632dec892c5f516dd0d761ae8f9aa2430a7c3e1435d8d221a3c1ae9093964e2bac5ef83cb21250d7634381ef8bea416c5b0400383de000c5cb8b8b06ba2e2431f9121225629ea890cb8b1712447e3458f9a86bb000c0f78b9717161824890835d14fa29ec5418e511a022694895912517021944327911ea25b110c44582d10811447e242833f162e2a6443d887f225a0eb46ed843b071a250c88f8f0aa24b24347f59125169944be2448487185d44b6221888b0fb21e345c6512b9a0234521aec00303de2e5c8908b8b06ba44a635e8f9a86bb2e2c1ae8b4d1a2a29d44869124a24f1f6452a512590fe0eb48915003867e400a891c47520a90d767f58b81090a3e1c61a868706ba34046c88ad8a243000c887511d881210341a38146a21f2e4c882d029171543de3ba8243187e32da1aec88d1112110c222835ca0f715842da50558876414e0e584b895b3416c5c086f5867e418a264cb190026005c00a8a0a86bb2e2c34786910f962c5c56d8a9910060d746178c450fae1f4c5c68b910f1a1be456c887286bb200c408880d171e2e4437f87870f8221746cf90f6800707bc001835d16fe0f0c5bf8fb7191e29bc4c98bfd15aa414c603435d80060fd40f786f5075a13245b98b7120ee11b42428b69221e2a5c1d683cd06ba2d2a264c6f5000607bc1d883cb0792132482a907aa18334046475055a0ee41545f6507b97422fe47f58b5889931bd41d6887f099141565cf8feb16ad132637a83ad07620f2c1e4800308da0fd45618ba916c20d7608683a9074a0d541ab84c906b93cee3268f3a8deb000c0f786f516e62dc423a90768deb000c19c81ef088241545f284750dea263c67589a319c229d420588af0c1e323a37ac47520f62f9419c844117f2420437a8c8f2236263c4d18ce10816183c457506da1a61cca82ac00303de11d48509077155a2bbc595905517da41b44c78ceb19c229d488288aea0db41dc56a906ca0ef18fc3458c8f1b1622ba001c00316fe0f0c83b8003168e2b245fe8609067207bc22090c12142410c60c911d131e33ac61d89a314ea102c2048c8f11160b4432789011292447c1c68bad1fd6445288fc19b0162051a88ecbe320863064850833908820d9c88d8a6f14d239444d1840b1a4602ac5b280dd1fd624b45d68943071a066c0a3511b88820ce488cc3670192323c88bc6390bb943060018bfd20863064860911596ca348e3008bd299a31b8c3b88718800741dc30481ef00062dcc23a83c3000f2cbc5588af3067211040038bf919a229bc5348993134633841b3840b115a22bc69281690156393c0cf8d2299a30ce42208c8f111615746688a0102d605d4205910386ce40f64c989a6800f2f5c5978ab106721104003903d14d2268c670840b033e22ba81ec3390882323c44586390aba33448478a01134e05ac2054a018cae24045014007800e1bd65378d2d2079001e5eb844112522cbc5588339191e222c31c908f134e001c0ba836719d6298c81e40078aba0ce4220865714022814501894300ba408416887d5131e33ac2078a63028e32dc0028007016e1dd437a898c800741dc30481ef08ea000c88183ad1fa2443a888c01513e9443e43f8b7aa2072a5458983390882428488188af14fa29ec4c98d01134a3ab41b38c8f0816102416681df0156193c48b891b120225744bd89490432051c6fb80790555440e8508ad716260ce422086910d1e443c5378a691326268c67083670816102445680ab2129000e1e18002a01b00545204959975243ec5b04003a206182419c84412142444484b8a6f14d2264c4d18ce1199a3ab4810836715aa102c20488ad115e081c05583050d22051c4a38949126225e406e82ab100a1e944dd895900064424599900d166d425e19c8441191e18e48879097115d444e4cd89a50815428619c8441214144463048339088244445378a691326268c6708ccd1d5a40841b3840b081222b4457820701560c143488147128e2524498897901ba0aac3d289bb12b2000c8848603167d44463049101221f1af4647510387860ce42209103173a4434850cf4b14de29a44c989a3214144365938aa90c120ce4220910d115e29f453d89931ca234044d2838d191e102c0cd864f21c144365758b271552182419c910522173404831510395d62c9c554860906724024457910322123cfe7a58d531e7d44263478691067211048828a6f14d2264c4d18ce106ce102c20488ad220f033484a51058d1e1a4419c8441191e222c3278cd1188a) (ReplayFast.packedGroup 6 0x334460788170dfe21cc61587c303fe2ba201ed047183211045a48bfd159600f46758a75191e222c31c864d0f962f8c5e985dd0c02176c5b280e301da13c42798a3900de1bf4111900e807b2ff401e8be30be62f4a01ecb7f208e306465c844106720d9c0648bd317fa1e34300911716ca323c4408a6f14ea0f84728890d175a00f423790009c9f001c0018c1b11d2393a01ecb7f1692299c25f906516ca06fc01e8136a0db072c06e50098bea2f8a79fc60317f9393e003904898d703242f046bf8152040203ec20518d5001e19c800300fa1afc5798ab1165e2dcc4748bfb088211d41e1800717ae3cfc4578d25115a393c804906d14de29a453a89931346243481d840b0972067c83bd13f039941b623a8ab1165e3cfc45683c308822bcc647888b0c8a1f2c8678a8919722fcc102878d20d93cfe1e18441067229f453d8a83132634044d2890d2076323c20584b90c8a194c0c990e0800f0f0c23a84410672170c83b8687000e17ac79f80fb191e39745378a751742264c486905b06ce12e408f8b58a0ef0f0c23a8441067242cc457500988820ce41e49135131e33ac4d18a750816323c0cf864521c907b60f690f89e7f0ce431c860f0bba102c06491029e0f264c1b346bf86723c1c2208f3f16262b5c35f8b6f0c9a323c5378a691326268c670847520ee102c20488af1a4a22b40cf83050d0e30bc4a290db20420ebc5a5905b16d11afe79f8f070882221403e833900060fd423a907716e2119480488af0d0e17ac07d9097169643ec5b483af071a397461d86bf135e12e284bc117078a41548a589b10c724302804cb710b862a5c58a8441067229f453d9009132634044d283ad078a323c445840b08122d2c31c87cb02720a7c2ee85db11020324076885706d6081417a806f0ac618d2803cd0113353cfe78384410672401c23a90771e7e425c3268c8f14de29a453a8e5113463384486840b115e3494456819f0d0e43ac86e809b14f244c284bcf3f20ee2f541e19009214222bc886868721e93cfe2208339212e0f2483b8f3f220143ae01b803915a60e4c82d8adea1bb0ce453489a308120c142058a6f1326441c03f8919185e25ec4a490eb0b76432c0a3820721b9425e32691351aa7354c6474f3f8792425c19c8f3f20ee2aa45759108a26b0f246e95131961e416c58d51199aa60d9a84bc5f7164d401e78384410672170c88c868b0d2211d489883c32142425c5378a691326268c1b39007081544c61e49097079229d44869054a233170c23a9077226a22ba669c80f0a0a334c6b35107804a009c1b550c38c7e323a859ca7d14f6264c6809118a1231e0c4405021878a42ca783cf07000601f44748b7c9e0f01f419c8003204223a45838b4317c211d421a83c321662d8c848868b0d221a3c86190fb20762eac7838c3520c6269484a5091878611d48598b63086a33fc4578c0514fa2a0c3c689931ca2243475684b704da3f345d5905d87c22202810c3390b86424482e8b07158a2fbc3458475086a0f0c4578a7d14f62a0c4c989a5121a3ab41b390210812102c8a884b7040e04fc0a18327220d449637189baa20f0374496897311e6413c15550918b86182423a905d226a2d0c58385c3067222bc69286870d2217ac07d910716c6416c5d583b1071a418c8618c3b134a26bc8485107915e1a4469288ad16862c1c3048339079210d48a8913b136626c44c989a51bc60d9c8838408a0bb01f44748002a0733e5c31a50258b2a152280ad1410c59258e5ef8325864a2fe243ec7e10e610d7649880dc85bf340c647407d800601f444288f080fb0d7453e89931a5a01f45fd8b7317f20f2c43b876b0ef61dd45f9905d17e901f61ae807d12c62dec1e1807d00060d744b18bdf167e2c0c5608c1716f629ec4e08a7d13260ce481d887d22622fb42db863b13aa187430f86e10a46050c0a082df19fe304460187e90f8e1f04532883d0e6521f61ae807d12c62f7c5bd860910f9258e53e8d2d224a0f2c2fa901480fb0d742e1807d0d16409489e407d86ba40e48128b7b182e2fb48a9915918160f0c59f8b030b862a0c4868a7b134a29f472489930672408423a8435215642442058409096e3ab41b3807d027e050c103827304da03747038962a2b713fc614515996f629f44c98435078633fc7568c03040a455e3c086f70fe61cca8a2c6412289455660886e51805454e541890d22a311d4873c4351ee1409681a835d2072180c2e1902516e22a0c4868a7b134a29f44c983391fa211d421a8ddf0816102425b836705a604fc0a182f90656037449ac935131140961ae8a7d1a5a0f2c43b85ff0ed61dec3ba8a7d1a5a2a0c486899321ce11d481250e79792417637b87f320b940e61ae8a7d1a5a439c5be8c17079640e2873c6090b860d74873913d96f644d61e19008a1cf18242e183f50c06439c5a591351f9e402289ac6650bba038c07685db1d9e416c355810d0bda133489e8042a1cf18242e183cb20110d7619c835d16e62fe41e58f9b0d0e439c5ac905b174244d42f58bc701f61dfc1c68c3d10ed453e1aa914d8e0e21ca8a5c631229330742ee514786aa320a6fcc4331bf1451609f861e86bb0d747cd5143836a031a8a0c1b50c6944fe48c8954a27b3e5c1aa863510e61c1c76b509384be1da260ec17d017a03ca1aec35d06720fd4343868b183a))))) (q (q (q (ReplayFast.packedGroup 6 0x2aca90cc3150581485e24680ff071948562ff8a14a427003c006801115d948464fe920f8bf62a9a84ad09514014836262852ea41717f455552099b4e2aea903c6b30c5938ee71d8380a3f70044007800d0b6e47ea63bc24318ee0e5c1d683b11f062a6a855c473215548162448f4082df12f40b784b6a407238445e5201841a432a8ffc803116147f620c82bea3f71ab44f251f98d3a23028fbc215088e0d928fac48b1e8a22b28f9c2bb0f8547c6008800f001a18e43268ecf003d47be52085f515d9046e0df80fb005a00ac08d812f152547b623d838a872f0044007800d072e2bb270dc77b0426386c43b51eb837647a60da842ca3cf1a9c63f51e5805a00ac0e881b7025947763548092a3b72a8c45e43978022003c006839723a729048e6c5f914292bb677e801e9547209c4128092872f0e5c54d834d15462bb48e6806700ca23a423451cd954621fa8dbc75f1f3f1d94411826095470e5c54d8011001e00341f389fd1dfa2aac55185f715652a8e551839715360f9c1cb8a9b069600443c38f9e954721ec4778efd155621ec463839715360d2c54f834d154611bc008800f001a0eb419a8ab311d2238c5248acb0c9a418c68091cc9b230194016802b23ad2afe37386e911e50e5e008800f001a0e5c52488e910f6476c5538efd155613943b5800d001e00441cb8a49066a364444c91dd0f0e1e4c5658433086a27e44fa889d13ce1b8c10987e306a6334455f8a9f1432201412191b69b5b0fa443f439788963bf455591e5156e36b41cb833523a547963c683969f3f3e7c2f585e70a26478e04784f89f3f00440068f9f0d4a13e428985ec9b5b0eb41e28a93152e0ebc54f4a97805a00ac87943979b1a2a9c8f1899518ca0e5c54b88811dfa2aac008800f001a0fa42fd89fc872f21c46d68ab71dfa2aac55384e50022003c006826b042636a484d8cd10f961f3455d8a17102e1f0c3b08881062a0e5c13051e390e236b455b8efd15560cd4008800f001a478c06b8a9311020fa44fa844b1509478e19a91e188960d9a8efc87b23bb1e348e98ab6a3b71e3455b51d987ce2a4a8ebc137026606ac0eb51d5836618da8e9c011001e00343c3879313f227d486c8aa6a3a303648e7c4e709c231028e6c011001e003468a89e7069a3acc50551cb931a29a28e4c5970c693a760d781d68fdb085474e47eb8fda1fac03751c781de0df28e2c45f08c201ba6cdc89d11361ccc0c68d9aa37f116c22e91bea3870e348e0c9a110dd46fe774806f0ae2226a842d0850cca227c44d845b08ba15c403751bd8bee2f8a8ddc1530c6946e621582e5086146de6598746a36b0c040f282a8a3673a2c21783171ea146c61158732a35f112c1e18213235b1ee44c991ab8e2e46a64358364a34f06bc0ea51a5892a10a28d1c551008d46864c58714a33f2cc400a8013148d3ade11c8eb6a0fb1bfc83e519d88a21f64445519b8dd20cec4ea519987b60e8a8cbc03b188a463a8cac6b5106623128c9c1b1022946463808703142d463e2c281a5185d46361c68307071d462e12b83df05314626066833d06cd461e22583c513261ee41b6836501a60334435833b0e2e1c643eb87d909ba310268cc5dd0bbe063468c4fa590e23e928c2c77b10ed460e00a8017007d46063498d66a2ff1a846b4517d8bf62f3a494c3cb125145ee40b8760a23734044c8911aa2f31dfc65b51778bda45d62cd8d68a2e7136c2ed517186d245be6728cd0a2db13cc74d516b8d2622aa635c4db18d545a63f9916791da226a8b2c5fd16b5458e2db861ea2bf457c5b1516194b221da8afc60517a14576476889ea2b3454c2044c7998f20d9a8a9c1df059a0aaa0f1c1e3043144fe4d38a7d227d450637689baa27f10243ce88aca27b17441b3513b94d226e430e5131935229d2887c143027e0372886cd2d196d374e1e28dd2a21317742ef866d220f133427b51038cb61772880c66d09ed43e635286a12145262e632898aa1d700d401c8af721c3084c13d5001979a17e45ee4d0b8ffa342a1b7d0b504262cca137c36f04dd31260168031155619bc2f1436f814202941b786de95b319bc2ee40b98b6e0ce40688143017109be05080a50db900f680988ae80070fd401e8b9716ce2e2c001900108ea09bc343868b1712312468a8a751a02243486e8b4d20b62b62624c6390c9a2e1c2ee85eb0bb6179c05d914b021603b4093815d21ca18bc2ca8d6895b32b641db8b8084df11d421d8b8b16ce22bc53e8a7b15061ee47248d01121a345444586390c9a18fc3e58b8717122e1486e8b4d0bb6177426d80e301da312487590e121ca2e3c440878d04de2e32875cb1915361dac3be8777171a2e3c37b873309e213cc505822300dd31265a686390bba03b407185db08ea2c6454d8b8b100643848728b8f100a2e446158a0b0e0e1f0c3e082b3189143963c38880a1c30eb4361c6c3097143761e7912284df1b8c668874704da09bc25b50db8ca211144464003807a000c5ca88e92001387e31c8e1ea19f0d1c20550c1879e072c25e50b384863f32850c6ef047a1d1a84bc5db20cb133c829c56309ed400601e910e9f1f30742f04e4f88ea414a01ec00716fe393c1e1803c94232844362403d96fe11045fe803d180e084c56a899519d6319453a8c8f11163e3c3e5911517fa19345f186391596445c2ed80e309b6) (ReplayFast.packedGroup 6 0x3c0068aed00562a6c1cb802d005e312471d8ab31f0600ac54d8a9f072e00b40178a6f14ea3944696890d23ca2b0c55b8381157610cc08d839098930034008800f1f0600ac54d8397005a00bc6248a6f1a5a47945618d9106fd31260158a9b072e00b40178e3a80cf00ac54d8a9f072e00b4008800f001a00bc033846f13ce312455983810866116452488d923e22234624802b15360034008800f153e019c23789e7072e00b4017838108b23bf45558a49156623641bf8f8314de34b48f28ac31b230f9c63bc5f713f9312654f806708f62b2c4738067153e11ec565846d1e9d2ade54f847b159623947dc40679f0600ac54d8a9f072e019c032802d0022003c006802f1b22231c1bf83811bea2b0c1f289f51892292423488d9119a2acc5658d411a8636a477989f9156e1b8c63b8803192e432e35391dc98933e0c6c88df51586312455988d311322b2a624cdf5158631240158a9b072e00b40178f831b220044006800f06fe0f944fa88c7153e35046a18da913f22adc12186e30716266c4cf8c7311322b2c7038a1713aa1f8c2db889b0cbe27926facf831b22231c008800f001a236c46888d715662b2c5248c490bfa2a4c6fa86a323b53e0e0158a9b072e0eb47c14d9180562a6c1cb802d0022003c006802f1b22266c4cf8e511342286c4f58c731366298c8f28ac306fe0e041f283e7086627d44fe84b9096e0c9c19481c30396071c5598abb11de36a46a089f91a862adc3718aed151a2a1c01087490e8e161c6178c4509ce334438a82090aba432c08f85d69b230044007800d1b2226cc69691df148247960158a9b072e00b4008800f001a00bc1bf920b15260f8c4fa88770ef6482455b51df80562a6c1cb802d0022003c006802f06fe0f9c90789fca3871914446501f91d235026c8ca9f071a00ac54d8397005a00bc1c0843302352aee0158a9b153e0e5c0168011001e0034017837f07ca27d41218cbf157534ae223901e8d97111c1b2859385a612da018c8d90c9a323a015d20f1526164c018810b00ca00ac01685cd825e3a742f54389921a34aa018c011001e00340188aec81271e243b04031801a003c008809314922a7c0188acb08f6164c55988d300ca075c9078a93066e0ebc016802b025e03ec1c6899b1ca229f445788ad0d0e470c50d8593241e2a4c6c88acb153e0cdc1cb8011001e00341f488730bce27d437084ff13aa0e2450b8d730dfe2adc4fc82130ee2173465a4389900a2aec47491e481272a7c0188acb08f6164c55988d3089647c44468e5d14ea24341c44031872e21cc018802d0bbe2aac0068011001e024c35689e50b262acc31d91fb0d95470e2fa8a40a27b11bc8e14e95857610c2365c00d0022003c2c98ab3153e0cdc74a8a6f12261b2c5244e958dc226ea701c95d0431024e3658092951f16143a246cb8b262acc008800f001a22648f74389953e0ebc08dc11b0971024e2c9806503ae0d7c0338011001e0034524846b0126164c559920f152600b40158011001e00346c8812f01f647bc2258593156623649078a93153e0044007800d1dfa0fa455589f50c9a244c19b83af14de29d44c98e51121a0d9470183888b272a7c19b83af0022003c00685931492112c36588c711ae2b0c77e91df15551b2e033806506be164c23586cb15961a8c9078a931bea2a3c049ca9f072e019c008800f001a11b423789e70852024c4624df5805a00ac0e8810b025d2a3e54f8337075e003400780110b26292422586cb159633cc07d838d1cba266c31c89911d9e44f455546cb801a003c00885931492112c9078a93153e0cdc1d78a8d150e00b4015847b119a1b2c1c680fb025e06fc25c89b3135e264c6708367115a349424680a91fb51b2e466844b151a2a1c010899b1ca234044c889b314fa324c7598365247212e445788ad1a4a0b6c2ae817105fe06646234593a41e2a4c54f8337075e00b40158593159611ec6fa86870d96231c3678d831d2a04ba365c59315960034008800f1bea1a644f2920f152631242db8a9f08f60cdc1d786cb11a22b0c43f83e91a822a3c4fa89f9215f21bc7efc2431fbd1b2e2c98acb1bea1a1c54f847b241e2a4c19b83af005a00ac6c18a7d15063944486838d01f604bc0df86cb215e12e26fac8ed153e164c565847b241e2a4c624800d0022003c19b83af0bd603ec1c6899f18e6179c27f91e513f2474c1cb8011001e003443f83e910f621cc4fa876b0dc237d28f2c397154e17e4561887b0e9e21ca547c011001e00344688ac310f635043c692328bdf0c7c2534593a41e2a4c35188e1117a230418f91e50bde04a408585930db917be547802d005604bc2f781d1193147969078a9323ca2a8a7dcca9f072e0194008800f001a11b423788c1117e279c35386a90d3a3ee291fc2bb092e10c291ec44b08f60cdc1d78a7d150648ee4c98e51121a0d941c5826d2473112c46684b6a46f0b042174fd388923f4a6f0c3af08de3782049c319012620bc160523593020caa919cab70dc627e2918c78b110148be4578d250f3d482e77e920aa45b03ec67945938b26024a7dccfb901260c64218522b837e1b62914c79307d5483e77e920f1555489e88c888aa44b09843b452239016247a904c031005e1dac3ba9208891b12341c69221834622ba90fc7d7213648762ac8888a43702ac0a251f1a3e2)) (q (ReplayFast.packedGroup 6 0x8941c052cb90223282964c8ef04dd3b1e94b863110e60d3476352c7818a3b1c1ac89e2a58b10ec44552c3889a12da960c5450c59309e3c28c26a57f338c45652bd814a028434c86d6a57723b413752b986fe02ec71552b789aa13e295ac2d7096d4ace470889ea5630eac14383a4a55f1d5c2ed52ad88da3dc2955c1c309714a5e3ab9296a553056c21752a78f9a1c5a952c0a1013e0eb4096810507762c7294bcb25252e2d0403185f90c0a2ca458885db0bba038c26892930dfa278a951c5ff16814a7e2ff8b30a52f1d5c94f8b290bb64a5c05280a30106021447192a5166a1bdc37c87210e4a4a8a952c757253e2ca42ed84d100c61c2c27b52a3906e2182950c2fb09714a7e94b88ef1cbd4a7626884faa537056c31a4e359c6a4a6672588aca52f09bc598887b0eae018c3c68b252526176c94ac5f3165129de05280a30f961f3453b529389a213da948c89916914a3e26891fca51b176c594528b91ce09ba944c0a3013e095c1ee829aa50f028404f80830102021409a812f07c60f7406484c9163a0cdc2259226a50b23f41a4528381de1772940c251052d49fe38c886b06d149f626987c0a4f710ec5cc4dcd8efa084c6e68a88a4f3116478f50539856414a93bcb9917823b445dd5275874e27941d25139831636ec00d80f494f311bc19f8a7922721022939c2bd0f8d49ae1bf837b031249aa938c34d06f649be22a845700dd49b61a786fd06fe0dec3998735031215c4935c2f300dd49a61ac835b1499499e24b8831118949964df8a80a4c71bf439b52618d5e055c318525f8ae60634037502f8b7a40ba92ec34d238d496e92b86751dce34dc92cc45b1139495e44f889b08ba34da92ac7ef08c2227a929c7b9132646a438c52518f12493e12a87609c031f5c700524d963a005400980171499492e37d86fd14991b0636086bd11191b0653a890d0d8149261a783511f45491e4568d2515460bfc617524591ae234460d524386a21bfc1a78ae906960d347d284d30ebe1da4920c78904c148ce01480270e39484e02e8a3d0fb5484638791a8a3934724318520f9622005400b801313f9482e19b9085875e0e2a006c00d210946fe00691bea38b00348e250f9801a43e28c1c00d2305342e0068d0a8fd700343f5508d801a42326cdc00d1b3534660068d189e0b003478250d5801a435287ec00d21f942f600690bca14700348514fb3801a3eca80dc00d20353eae0068faa9e2700347894089801a02227d4c00d1f51021e0068086807f003401f408b801a022a020c00d0081010e006804295d300345744fc3801a3f0a774c00d1dd1356e0068d5a9dcf00347734f55801a3d52715c00d1c5534de0068d3698b3003462c4ca9801a32a262dc00d18b501be006806e98a7003462947ef801a1fba62bc00d18ad48260c68181085947f62b884f6a3f7158c2a351f185ca47f28f7c17f02b9479633791669f4700347d151df85c60afa8eec18102bd3bb61da83371dda21da8edc01f0bea291a8ecc6ff0ed1474e1be838107ca08c254bc8e11135224e22588928ec71bfc40b8762842308441048c4095270034020803f066a0cdc19c8a4d1cce279a010c20d06760da2008c1130749003e1ef8f64801b0044007800d2426474c9098011001e00348ec8a15004217ec54b8a92a3b3484c0108011001e00341f09210a3171e4c65e4d539aa632e2865c6ff105a47ca7dcc829117d3e0e3c48d4c9dfb111c10a836c9d9f1abc2f54e3b89f217c26fac329042209da6dac1c701aa05e26d4c4350672294a624c695115d2bb608983aa959720144564ac389ba1b9c38c45ad8af616b255dc47f188d2ace3c5918a955718b42cf87c0954f20bc35888c49547065c0cc88ae953f0e842f84a9b918a20f44604a8d821a34e2543c1d50db9279618d8262872f222c17dcd011361046e13183aa805f0c1c017406783ce07741b2402f85f612da016c3430b762752015c0a9188100860158a9b153e0044007800d00ce0cfc4f38aed1492008446688c711b22b2c5598ef3219622f4460849915450086006800f002200ac54d8a9f00ce0cfc4f38aed14923e0c1cb802d005e046c565847b00422acc1bf838123e210cc4468a6f14ea34b448691e509722b0c0e591d880cb175c2fe80da804300ac54d8397005a00bc1c0843306fe2a7c08d8acb08f60034007801100ce0cfc4f38aed14920d041a1886b1f062a34543802100ca22345378a6914ea39246968ce1121a479469288ad115e12e425b8ac305fe06641f288ef1a82350c55d8c2f13ea27e447b8db50e92140c553406580562a6c1cb802d005e0e04219837f153e0034007801100ce0cfc4f38aed149218e47678aab0c8a27946248ac307ce23bc34c8011001a003c54f833f13ce019436c81d51b2305643184c49801a003c008802b15362a7c033833f13ce2bb452486391d9e2aac329865502362b2c23d8f83151a2a1c01091e514b2295c5318d0119c2243444588ad1a4a22bc25c84b705fe066416b8c4682370034007801100562a6c54f8067067e279c5768a491f06019408d86391d9e2aac32686451566279434e8d91086636a452091e514c6243462488e71f7136a64728d9511821b6424c81d498931a746244d9180562a6c1cb802d005e0e02624cf83097206fc47386d895db0e5c016802f156f11641c0411b8022) (ReplayFast.packedGroup 6 0x396c6d58a6b0f262c5402f8b491cb22ce46df8a2319d6084c3ab8e7b16223fac2ee887f163a03241d68d64921f29ac73d890e9cb73a3c5354a778eae1f2c9488a771cb50286050809f026d4a46535805f11c62d228d5c1f30461466607785e0a03f0af43e14f1f81de0e024cbcc65132d3b1e12783a29d83006407b4e0b88de382a75eca1b132246aa73dc26f1cf529de02f8a7716913a3e02f92909cf3072c2258e75897212fc17e832a9b57017c5a4870b014a028c43288191b5539b619b838e9cb3238c72c4e5f8dd2077438b4e5b91362d1271ac81119420c1c5144e1794361c526fcc38f1a6a09ea6d7ce491b5d2cf600d80f2965b39fc4564acd84de397a557c7931101017e02f8a6b070a09bc5988e791ce92a2e16b82dd097d29ae5a0826f1cd90b5616a832a94531b8c3a349ef869646624cec3db21c9109e3e686e51bee1c5c219820506f5025631f8df280fb07c4118406187a2461202fc26f1662234c58e807d162a0edc03080631672017c5a0918514ae33844ce406388f61b8c3b8824325321d1a02fd01f00bd018602f8b1d00fa2c541db826f1662234c401806114fa34b48c28b4100c6396c59c406391d227ba030c757163a020c040826f1662234c94b80851d622cb403086e51b062cf4343862d0c621514963887280c3018459c805f1006396c5a08b1d00fa2c541db826f1662234c3bd805f0eae020c040808500c613241098e1b1bf23bb2031c081010602141378b311d622cb44698d830d0e3b1a030c081010602141378b31163a3ac4596805f100601f458a83b708f6229c25388d3252e20141218b3d13de1f8c47487c10f862d042a28a6b1d7a295c61d920b1f9a2c6468f8b2080bf2c7403e8b15076e11ec1378b3111a6229c05280a3010602040428b4500be01843e68b3d084e2184431876b11e21d5c3c3887916722c94371824300c6203c408809514fa3ac46c18b2d0d0e18b471e85e6812b11ec56680a1013e02545458e511c9247b41c8874906820d0c07d8503026a23ec58880ff1245018e3c38e351671018602f8b4500fa2c5458e847b0106229c04084a704de2cc44698a291632018459e86e500c622b453d8d011462222c3d4843308760a7c78f8b2080c7229c13780a50146200c402886110c62ce43c388f080c30204041808504de2cc458e8b4525922cb403e8b1514522c6402f847b11a64a5c21387c10a8a3b0202fcb450e1601840318801163a01f458a87cb04de2cc4469847b084e0204041808525922cb438580630eae2c942f98b2900be2aba514c3b704260cdc2258e8f1925109e4018817115a2ce453e86e30ee2090c514405f8eae4a5c02f801b0a8a18b43e4863518aa3e5a03ecb1d0e164a5c05280a3013e020c0308063084e200c70b8b410f26219443088e90f9620045a2807d16320f9414d92bb04d2490c43952c991a618fc6c78eb080fb11ec03e8a6f19254aee051809f053a07c414d4e1784de2cc458e88d3084e200c1dd8a6b14ae338461d8a59143611ec566809515161d5c70b8b390dc61db44078811100a2cf459292bb168a38047a18d83123e1b04226844f1bb54aee0408083010a09bc5988b1d1d622cb446992970fc61f043e185451d7a18c4945c6871b053af6040805f1d7a006415e815c9d7b020c03089e302b60afa758c8d30d16360a71ec4d309f1385e94b87890ec208e467491ec884f2c741378b3111a6109c5a083bb133a29f46968a6b9c2e21da4cecb1d08f609bc59888d31159109e58e847b04de2cc44698427115923d63f1889a884f1e4c58e847b14fa01f46738b1880fb39444c987570146027c1d783372416109c11c8b29052e01f42ee44279ca2264c051809f075e0cdc9058239052e0a6c10283e91c9a2c42137cb251c7a2ca45358b2125922d0413783391632109c4ce85dc84df4b245a0826f1d790e560b884b884df29ac590826f25a2109c05280a10dae1a1c1ca8a7d1f3623d21cace3d16523ac458e92c916820e5495d8b4514d62c8421d92d10142027c4c98d2d251221dc09b877f07ba2c52758d2c916820e5495d8b4514d62c8421d92d11c7a2ca4050809f08de0cfc7588fc11366264c728838d01f61814588812f251303241b380ef16313ac65358b21067e11bc9648b41072a4aec5a292d1084e0294050809501060204545808525161b5c5a486870d323e1c8318b2d14fa34044d28e511a5a34548968f3322f2192432588f9065529ae13788f504de3ac495d8b4514d64b442138e3d165202940508083010202141ca86d70d0e22ac53e89931a5a21dc8bc86050ed61dcc58a8b1116724a2458e85dd019203bc264928d88964a1e19b836694d709bc75892bb168a29ac59e880325a2109c94b80a50146028436b868725160e545a4880516724a3443b91790c0a1dac58a8b1110c21d7c3e585e5250d4a36968929714ae33846c18d59943a2c72535c26f14d6200c13788ef1682356495d8b4511ce2d2494b8cb714b2340494687cb19262c6495ec34d10e54a3640192bd252e1f0482984271c7a4a3295ece3d1652200c21380850fc24af452e85da9ab30294051876b0ef23562213ce3d1652196c21352d9889e4b5e32a888c9c7b4b2471e8b40a5ab0eec1c84fd9874a3f641d452d38c3a222429187cb0f814b46463826e9cb30294051881f1cb14b3e06b836ca59b))) (q (q (ReplayFast.packedGroup 6 0xf148c4536391ce3d3a9b0c6fb0dfa29029afc05f238a22749aec2f10701403602f801720194d6e02f935b0d6e1ad4009535b80be1adc35a80151f8a29029acc8bf21ba0eaa9abc5710ae617829aac05f045646c439a857124d54d4e6598c3b263e4d46435838ea69f2e841218bf4a4df017c937534da38e0dfc9a5c2ef031a11a29a4c2f305e20e0a9a3d06705f64b129a2c92f12a14d0e3268df2a68321c464186fb13e94cfe02f87ef0f85444602f80172221448e02f83a70eca448c3b0533d8b324cee31b8cdd0c5a4ce60c09288a66f17ac99ac0bb02293d5e0dd8f569db73b6c66844ab8762090c3b886e304261c6450c8a23187625c4675838b04ee12ac1b2533390e21d9476c831d04c14cc602f866d0ce201ba997ce4b14514cb63318634a6571f1c3e08319057d4ca602f80150026005c4f353258f824c943e25327925e24da992c70726470c5c15f525580be495444d5245a48a305a990c8d117794c7e12187770e91450e43881b922854c762ca84d30a8d4c6e00e854105814c6602f853d00de19840a68630a62f1e2c3b0531582220eaa989c21f1f614c4641a88c4a51306c4944530f8db2213c36b530d83060752983c1bb260d4c2e3228888a6131b946fb87cd1be6203438b8e0102ee0b644808c45140630bc34886950cad4c1e0d98630a60b054c21753038eda2e3a4b0c8051721256e4b0895aa437188c30e819f24354c061968862a5ff08e451452fd8d421a9426452fb821e021a97cc1b7018d4bde2c6907aa5eb29ec61a4393890a0cfc1c952f380062e0a978c8891b16360a977c2e106654bb605a8144a5d73a7c6c592c4a5a3139496852e984be1d82973c9d525cb29ec4594e839d0637ca971c59b01094b861778428a5bf4b1496ecd8b1f354b6e40280629f231b947c852d18ede35fa963cb83067e2e0295dc5650a9137fe1d78dfea54b472c44452a3976e084c5b55297875e0f0c5b45295836e127a948c6370c5a06040ae528f80d21a12944c0c102b94a0602f88c1224622f2939cb81169a2e0c928c3b908de41528f8c05f0026460a8efcf3b17ae19145f251a5821617aa8d1c2530745464e0c4846aa3230f7c21881f904c5454624d9150a31f1ad48b6c82f1179454641888bea24f017c00a801700262922891c1b71931437618e8082a18f044c2f5408380be020a862c05f0d6e3f1400a8013249a010401f83aa800f0d7c00350a38f06431a7c9c7971f251fb63e887ec95f30d5c57c467f80be05f4037467b8cf601ac33f4211804e0842003c8a7000d07be2fb81eea09700e48254e1b8796386a847c8d321b9393e4698e4ea0cf2364891505591b241527fdcab920cd36a61e18da89a570f0c6954faf8fea45b27d3c8d322a129563b88a549d47167c7d34e0f8dd6383a750c771224d3a0641192509ce300ec8c74e59919a3aca71ec7031f5d389638392729b1b20a48ec4d59898a468a6a2c3532349040e0cd810283db0b440f64b498df63fea5a2c31521892d062ca8e3c8e4b1c949474b3583fe47c2598c1f323bd2c96060919296431bfc8c84b1d80be0054009801713f12c6602f8013002e0054574426f83720eaa051cb7b04ae302a04fc0e3018d021602f8d4481070054851405f80be2c92040c4851f99017e02f8b351cb22d043c68081163a020c6b18b18810739645a0805f166a1e346c680a31d422d142258e591682027c94b805f166a1e34399820514fa264c6748364810339645a0809f252e017c59a878d0e6608147508b450106020404280a314fa264c13784c914ef112c052426f84de2cc494a8e59168239c453b40a5875e3892051cea1168a39645a0809f1d02238c5a480a3014a017c59a878d10c2200c1378b3111b24a5c74f88ad164211ec6ac4ea180be2cd41378b311d464a8a747c47b0486482a744c35910e537b60e28dec9d03017c59a80a501463a82730c36506da0cf406e4e2b869604341ec83a6992b0064079409f80be2cd43e587f3013d2ce61a58e2b2572006493a409f813e2d12594c78d19f52b36465888893c7110491343b381ae0ecc1b3490f87ce220204fc09f159a2ca204fc26f1662027c5a08b25121e398402f8b3511271e446d5475788f632ac6c1409f84de2cc404f8e8081431a3c6b3409fa502243c02f8b35013e087c4f180e3254a1d5c02f8b352502243c04f821f13c6038c050409f810a020c0408c9509923a3c59c890f00be2cd4051809f11264a441378b3111aa0eb41ee8e89163a21dc225833714b226449444893921e4aec1d6875787ba2c7404280830102325426483370896224c5378757211d224e04280830102325426488930bb94aee487805f166a028c04f92918f1e0a7264ad281121e017c59a822b192a4a44957c0ef253f0f8c1bf529184de3a04598528180be4a0459a48938c7209bc59888d511253a3e02f8b351d1e4a0627892ae9d1f243c74789e3252e1d5c2ee80bf10e53a3e02f8b350f0a028c04f821f250139ee31c85da9cb711044454e5984de4a7a6d5c3e9110129ae23d920a921f243c5354b158f021d82588c1fb04c1243e58a826f16622c944878e6094ef39ec588490f8eae017c59a80830102021473884c90f1a33ec5a48c9308960f0c537899311020f8458e85dd066e4a2202fc05f169229ac4718b2504de2cc494a8a77010a020c040890f0992) (ReplayFast.packedGroup 6 0x3e4a87fd0ff1821520e600880517fd520660c945fa8be2f8aa3fc8cb17f151f64788862a8f7090c7215479980a30345be8bab172a12ae19b84aaa8ef1c0c4394edd9dba30043758bfea8eb19345f9547388ce18b2a38c3c728df0cdc61f546d8ad213d2a35c06f0a7a3ea2a34c34d0f861f947aa9305a4de4c12a33c1b7036210c2a32cc0d0c8a2fa2a31c213078609eaa30c76d1452337c43b545f8bea2ff2241c5f50d322ff2240c481090630baa2ec6f70bda17aca2dc59b256d5166120880990121d1aa02c01528092ade1a68ab6a8af472476b8634a8ab199486a889b0fd2342c0bf818928a7472431a8ed70bc1514640d881d23e1513e431885d061a0b843c78332a89b10cc446944b91ae233460c54498f1e4d52a23c3471319511641488c4a88721cc1a7835100855106438837ea87f1bdc3c2821f194d50f61a8834f282950ee61180ef0bba15bc77491c52873089c1c154378bce17ac28889ab821647c2247c9ab091d50d66118b9ca867041c2f854318dee1e143b04fe9827e3fa20b0c17f02c14fc635b93f0a85f1c0c3808a4ca85b237c9da5413820e031a9f8c6b501053afe3518ebea18b04141f94fc386ae0d547d14ea7836a0d4c2188f5705ca0b0245acea70d6e1ad47e188b9116a4f44862887116314f4635b86b52306097c9e8887106aa50543b453d184be0eaca0985e51c79460e1ab801304be4c527e1cea70d6a1adc7e1811106ae004c24d93589f873a9c35a86b7103e22fc24d93f123063f0c58c4ea7a85a4f44753542d80325004a16849b093a4fcaa16d40106ae23143ae9314a7a34f4446293d31b8a50542f853d18936127445b93f127e650b4045870127a20e843b4542da3064faaa15c4411cb650a6898840aa84f0d540435425821a17a47a788bd093a3262648c8271921508e26885daa843262473a541f84a60eaaa0ec5df15fa03caa0dc25307514f4600b850b27a1506608483a88127207c04954178a8a1f02a0ac50f00854f4e08993d2a8272bb41d5931527a64f6ca04803ea82317f42fc8b5295db1274576540f889612e2a06c3dd1b6e04baa05d0dd0ec9309e37b8c26a813143c3b4540782224f6a9d5c31110c5457644d93ab22b9501600980171471500e2c9832904fd500608885f0a7ff20b441591f085db219442e82ed06654ff64ae8916a7f71adc089875d0be14fe66ad8860a7ef151499553f586960f5c78653f38a1e14440098042a7e3097438180151066331a9f7c18503a94fb61a583d7278d4fae9ba8b190e9e17c29f4c8d718194f9e12f90bd0be14ec621d9055276226c29f2c18b01e94f8e1a583d723454f8603793df89e6176a9eecbc917a237f45e653db8e061c0401f53d99a023ca29ebd3310bb94f56112837ea7a720cc41a91f0a7a33f142f853cf892a231298cc69f2631256e40e832f10c10c060ee8301059a256a507ca0f0d894f361a8834f1471488e4069222a797233c00353c99de622fc41291f0a78f095c1d353c590ae212417a53c38bba176c0c4857100dd4f06318862d02a614f40374fad889600bc25b83650d9609b44adc24b12b60862015c8cd08f61d04376802a85af112c46689b314de29f491c84b919263acc16b924702e23eb29dfc4b71a7734ec1b24f5388b63d4a959c66f25654ef61ef8880a7770f4c1dd8b4ea7730f4c5af51a78dbe469c36a53b7849e01029daceff27564eca861c8d921854ece44e889b0cee4712015c44b075e0cdc4568a7d14f62a0c4c98e511a0224341c5838d1d6630cc365836700ce05d42ae802a85870b941614e43900a390c7035121a24210229d8cd0119b54ebe10e837aa75b227c44d93ab8ff247129d4ca890dc634429d3c64b188d4e966968876a7470ae400a53a18cde2a5a9cfc66f152e3b5456c539d906a22fa9cdc6d710aa1b629ccc5b10dad4e5e451939588ba4e4e22d806ea723227c44d845d1a154e3e2928c46a71b237c9c48eff2717116c774538991be495a706c37b1c1a0e0292dc8ed24b5326e3728df70f9a326a9c3cee91abd37464568d251ba14ad616e92b48b270b642c95385876e0d0411d91eca707057c03781b308b64e061588428a6ff206c40e8012a6fb4df4382870713e94df63e087c70632206c888537b81c617729bcd37916ea1dd45ff53798eda1dec5bb525f980a1dec5be405f80be497a935c05f24d549c602f9270a4b7017c92d525780be495a936c05f24d9003602f800ca37f017c8df51c580be471287cc05f21f1460e02f91829a17017c68547eb80be1faa846c05f2119366e02f8d9a9a33017c68c4f0580be3c1286ac05f21a942f602f90bc9f67017c7d9501b80be406a7d5c05f1f553c4e02f8f129f53017c7d4401580be0052009c05f0025005e02f80169f8b017c7e24ee980be3ba26adc05f1ab539a602f8e689dcf017c7734f5580be3d5276ac05f1da9294602f8a509dff017c77f4d3780be34da62cc05f18b132a602f8ca88093017c0244c9980be3262037c05f00dd314e02f8c528fdf017c3f74c5780be315a8eec42f085206cc8ee4c3f8eea090c61f8876a6ef1db410a8caf05ba0d929bac05f0106004c00b801500861d9a9b9c6e30eda1c529b8c7e30f894dbe02f86670cc601ba9b6c0ef26d7061c2ee534d87b203bc9a65369922e04ec49152a78dca4a9a9b3c2ef04694d961ee9022a313)) (q (ReplayFast.packedGroup 6 0x3b1431b55519b7613eaaa7c34b070155361ec94f4aa97167c00b4f69856600543838f68aa9306dc0d9808706ae031aaa3c0c7010d44de5df8bab181a305c89b8b7caa8b34545db50b39ca234b443b8bbd16f6302c8598ba8aa871ab42f3553789f615bc88385ed2a6e4a4c439839f873e1282aa0c1bb0d56537425288f127570c7c9d5553f919a234c5fd553da20e179aa9dc091095154e62f492890c6d54de35684fb2a6654d600d84cf15e154ce27d95318ade13daa94c08f03663b5c31b552590e60e7c2f64f6ba38a3882586c4fb0ade13f2578c637030206cc0ae44fb961a2bc427d95290e421cb4a588f6b09e24c1ca98937b2a4954c69e08631056a105c3e1950790820bd27b5d52f037613ec57895290e4252c49bd8b0d2a2e3dac2cf80172a0d54bea8b862caa5b49bc1c0552989f654a4a968af1161a4c1c9bd90651ed6167c00b8fa2aa5b13ec578831f20ca3daaa95d23d1b0554a627d8af1161a549e9608c672a1f00fc02185e8a9f70eec43b4f6b8f8a108c31a44fb89f653ec2788b0d260e2bc439094b11ed63a8c0099507942a1e34991c0132a453daea5886311ed6057403493230f86206425254fb95e213ec39094b1161a53ec0dd8ea3002e414aa7dcaf109f61c8458692c120a53dae7b58012a0a7545ca7d84f489f72c3457884fb260e4a748298b0d260e53b2a51c017002652260219488a53b536c318505395e20c7c82991da89f7119ca5191db09f618b4751859f253a01b499244fb88ce13ec31a54fb80da4caa8edc31f1f964c92578cb0d15e21cb4a7d950f2a0e476c278945729f2056ca92ca150f1a548e0458a410bfe1a648cf51db95e21e348ed55219c962b2a8edcb0d15e21cb4a7d950f2a0e53e434c86ab002e004c8ed8a40a9f3319ca7c862caa1f024418b83111dae4a6c31a8089082e054c277950ea6f7004c2cb929a9f5b019c7d64f79a6f63de2a8fcc1929e621da714c3511c5154765658bb90672110489f8e5aaa371e74204551998262eac6068ed116f949de5dc927716d552a6a3f869b280a005c00994a9224d545e2b184cf09e9542e8f88d690be153eea838af10e4253ec25084a501223b5ca8588a30c6a05fc6e7815caa2b3f4443b5513977a2e4c19c840aaa2303a407384652a1f0bd4037550b95e21e34a7d950b2a0e1294188831f01221a64a6e947caa1b0d2c95c83a6aa17541ca7d84a50122542676b862ca9f71ab4a7d5507811e3b5ca515505867210d4205550380062f02667cccf154154065f18b650bfa3062a7fc091093d53ee5788721161a21cc318862d018a53e2578caf1161a515c0ad842129f553f640288b2a993532453e54fb90e613447d154f99dae133c04554f7a9ae420aa7ac34b06fd4a8e9518b8292c325845c754f3975a0ed45cb54f1979253be2ff8bf2a9db1aaca75c01700263e8aa74c5eb0bce47c4088850b0085539e2ee94e5a9ae515aa71c60117a1530ea618f9aa9c3304c4028c0ca9bf0f8c1be54dd8ad216d2578caf128ae06cca6dd4d70bb951ce53d88ae95e32bc4a3954a991922902a39c467294651cc3558017009552268f88cdc95e32bc42338b0d0c6a056c2109489011152961e383af1751522626888729ecf52947ca88af14fa34b443b948895e352a423394a315e23d9c27d4af188ce18d227dc01700262bc427d54d9a3de228aa54c467295218d2a6bc0bd294152a604694a8a99b2f8c5e994cb8be62ff2a5fcbe10bea2fea7cacf95183552a602584fd00362bc2a4fc56910c5521e035806d08d12c36a439307002a2c34a5f949f295152fe37e872d297d52a65869487260e005424b9457082e228c76b862d0d0e0d642488311063e007423684db295251dca65948f118e5332a47c76b0f26523aa6ac7b90e29534e2258b8ca91f51e4a6888af296a29f43dc948ea9a3301c5cb8bad16fe303c7cc83370762112c52954cb803a532ca6654cf84420bd2a66c8630ad213daa65c8791b7152a65869457082e228ca438ed70c5a4c1c00a849706220c7c00e84f70ad252a2586d487260e2c3400a54c98f721c62a63c60316c9531656594c3a026423aa60cbd117f652e63008b62961b2c34a4fc70729612c360468b0d0032527ca2b4b0da90e007458694b90dfa1cb4a5f801502b206ec3198ed70a7a13d2a5fc359063652f615b8202a977125c24c8014a973007402554b7a77621daa5acb7517fe30045d18acb1c963b42a59c5fd16a152c618f83170f8552b65bf8c19172e0f2ca5654af976217d45da54ad96fe303c60c8c3f175935be4d28d6e8907120c5f154aba90a3062a54c863294f1a6447854a5943231946708a5f115e21dc60c4b0d803a13d40358563161a528e0dd81b30c652c3600c8b0ca94305f40ae549180062efaa3fd47f1832524460d549399c22b2aa43d493290e023c00c91c9293f05740be85dca93b0ce46b75493a9261654a4dc5970bcd03de0998135030603daa4cc6eb0e8d525e5fa8bb9171e439c5ae549597ba1bac5ed534fa69e2dcaa49d4870d56023c317c01d003218bc0ae806b09e9524646a8bfca8eb51d45ec548786b2320ca43548f9dba523638c8f931722084c5bc54878d56521aa45cfcf10ed52266088c031f22305aa3fd48928fe305aa44c8c9119e2feaa43c01d0c5a14d427b5245a8964912a42cc111806302c60b8acb1aae) (q (ReplayFast.packedGroup 6 0x338aaf9c69f0c62566c0d4883d107e1b6a829c0c50e42545c82987c10f8e206c80a93a2abe3110461a8b80abdf01bcaf6c0ed0bb957ae07693d69557150c55555ad867e0efcad6550baa1650044398355011157a61e38b96abcf0d2c1eb837aabcb05fc76255e38d5e18c2af0c5430d3618b2aefc19d028d0fbe02483ef05295426207840b06060aaaa73d4e70d6618c41cf95090362511404784f919b95426359808f2a11570600981512b8201baaeec819118557666668a98a9cf539c40c839f1e31539ea7395d8825b0fb409655db80d2054404482beabb31ab4a9755d7a7fa085aaeac46f1739574e19f8ba89c7b2c6471e8ae898f331e443b55d18d3218b2ae7c3f1159d57363268bf4ab47572c29e95ab0f860abcad155cb8f820c643e355c9976e30d45d155c797723e1c5d255c5849a080aae1c21b0405570641882af0f85509e1ab9426851f0df41478380ab7f2e742fa8ba0a3c7478ca2b8db30bb956f61728380ab7711ec5cc55b99d3e11d4adbd0b314f956d6a3f8002ab67110420755b18bda56be05d8fa2ab5b121461f55ab8e0e56a69d187c2818b54c406295670ac6012cad3d59f0bb9566e0a681572b3601ba862c3ab0746431401f40c5ab3a0312ad2d2890bd131ee63d8cd0ab4701bc15f80e7011156862f6887302221c1c01f559f8c5a36cc31a559da0ca1e5440b8e40ab3742b4043559988de2eaa963ceeb258d565e1d283a3007e09648f85591890a2e72a55c48318313e46a2b90831b6706d4a6b40c5818a36ccac1906509ee012c31a806b1f2e02f484140c5aae61a640624f799c9622ca6abcbbd1806304460b8ba90f9a3e1c6ab8f88858b3d9c43b958b14b2286c7c840c5aae60b141cf947f09b61dac83284f700964124035856f265a3e5c94481b5017a0314ac887890d564a74a0f8f792955564600c806d04625644a438380ab2b2fe45b085f717bd564e1dd94a517015646a3f958f80062ef4ac6cbaf0bfe2ed2ac5cbbf090a2eaa7c8d585090a3e427cacc07182a306c7ca8c2d1be556265df8c0d18262eacac3c80518693e467c88bb6ab0b56145d14f919f222eeaac2cba71f7a3e22ac1c62d23c6119aabdcbb717764a8c3728718aaef11d45db5573a0ca13dc2b7862caae311d45df556d900a3a7aaa5c475177552ae5de8ba9090a52aaa94c213172936ce3328db2a53b004c0ae5207977e305c5be8bab077e11bc89b51e38c5a4a740478ed69cd72f742fa8bf6858b0e7c162906509ee012c035856f265a481c735815c858b207c83284f7009622fc462806b00da4cb442b86b30d620574762801900260b14190875110e52c36aa2888d1be6372a27dcbbf17f62e548738b62882749cc5c5439fa3c61e3427d8b0d26de0e7c8f1956d09a2552ca9484cd2a761e4c18888732a4a104a2d0c69b0b4155b68f184fb0ade48daa92c34d2ad948de3c684f6a3c7478c1cf954b2a5255ec39684fb246e316422d9525002e133426786ab2ae1549618b831105e948deabd872d073e478caa59529099a133c27d856f246e198403795252ae318dc211841705ea2164abb5237aaf613ec2b7839f23c6133c266954b2a5213c4ab9801d0d0a01a40a9818d2ae212441a99236aae7125cab980170b2216c431b81810d09552e26884cf0f8e52c461584230c6e06ecaa5557ba3c61344267839f09f62c349b795792af556065cd85ff174155fe5d183b5171955f62ff8bfcaaf713ec58691e3073e133432d86652a52550c2688a1d2ae323c4ab884a6aaf30ad43e35577a78a0bd49d588412aeb168400b5573892e126400b86b1104a1682ab3c78f09ed54a60dd9528aaa321cca9bc35b06b23e8aa37cc0916f251bc5d3553395961f4c4068ffaa95b2eb45cb83372959478e27d95510cca0e7ca9987810e42196ca9b88f12ae22874ab391e3094d55c604894dd275555be59285e8aadb0d64119554790e21c1caa3556b8f8e1f0c2a1880319425012ab3d567094e55a60db81bb0bd1559e249953b8bce1aaca76c01529d954dea9b878f2a7555963569543193222f2aa0d52d17f6236c60b553b873e125427d9551093254dc6db865b0cce075c2ec856f0e5a3da41f681371eed54de27d856f220e550aa96c8d711b22fe27b4c34d2a593a8e2118636917706dc8f844a998b2116c86a4413883e104c17a439f89f654dc390839f296222ec3c684a8917700745788ea30376005a254c4fb073e54dc39094b12aa2196c9b784a903763da4a7644a991760e7ca9b8721296213ec6dd85d90cca5504a9d84a9036e06b4ab287851c7555966db812f1eed5506761878f28fe11b40018aa115c62c7c5df8bbd16d62f045c18baf079645e469682d691770e7ca9b872109f6550431388bb0f81558e5de8c8f172555761df8c3eaa830e7ca9b8721296213ec4398af11b764dbc2f581b701863da401f4af18036151457855258d361b2436393ab002d0e7eaae9537073e13343909524aa6b1984037439faa6a54dc390955d2a821e0c355887309f20e7c2f65541aaba13ecaa8865b0cca5504a9a556197a2557e2ff8bfaaabb1ab4a9a5525aa4a1282aa9c6ab002954d627d95352aa555665ee955917c5556e1c0837b07b203d2aaccacb17b5555e0c5818d070154ee047953aaaab0f5ca7a4ce399c645e2aa9c4fb2a6e1c84aa895290cce1e042f38b4110e6) (ReplayFast.packedGroup 6 0x18c40ac862d0a86096c1cf84db0ed631ec2148d6d2a4a541a63dcc6719160bbc63d87071e263ec400a4c7b9482282c4fb89f913ea54541098c7aaad72064462550b8f1e0314aa993c1056a1c843e1872d2a0e554c062862d0a8618c40ac93c1056a1c843e190dd0e5a3c9cb238c6704b61dac645963d14822924a8a8a5719c2022452080430e421f0c40c8a392ad611eca858a4caaa75924b2880c5073e59748448635202a594cb2b804b114646fc20e883d10ae554c126c24d064159865bb880516f1594e062965d21124054b248359073e596cb2b956700da3c9c062965d2112594c31a565f980e3054b158c1aacbb5944ab9565b8852596615b9552acaf594412d8794acab304460b962b1805594639096512c91594e0a9846aaca33a24062564f8c5a18c42b1815300dd593623d8ba6ac973f44731564984b60314793839f0ed653e43439089253640545208a0b011227e450b959d0d5a28e44028e63118e226ca54559d807e01041d683b50752293212dc25b0f021e24ace5647818a4f0422d88a2ac8b0d6c43956438796398ab20c68726f61324a02924d224e54ac888425b8f020314ab99065202a1dac793878900964a6c356964109ee01b411b825aac83136c5208a0b011227dc50b89f50dca084c1e5871918ca297c43b88c7295246fc452563f8b36167c3b4425b8d560d6438194bd04b60052b1ec2b1040558ee6038b7f172e12ac5d65529aa522df2b18c47b174958be5e58eef1735565e51887a8a65b0af42184f27818a0e7c1a6962f265a15bc2ec936f24de3c9c7b4532dac621e1cb1785dd01d24a0c06296312c760d341cf906509ee55cc99686ab09f2565c59285eca96b2e8c23d94b4ac770d34b1cc72110e558de4018e62ac6b13cc7b45631ac5e4a0c7bb962f018a357c1cf85dd2c624194ae85633869a087400a82b7049a0cbc2148375052958c607480f1069a1dac39684f324e249bc03783ad08523a2c15a82ad056205645208a1729f21a1c34e94a91472398c402878113f158beb10804aac5b19345ee562b9f2630b46fb5629802a0964a5e56279c6a311ab12cbdb16de2f7496d8b9cac475214ad1c47b1751565e68b83db2b46565ab10c0c50e425542a5ed4bd0029587e40c946aac3b23a444d5613976e2dac5dc84ab1731031606296132a5e48dc2b7961ba0ca569ab0cc25f0745585e832959eac2b56bc93a5613aa5e012ab08cb67143e2e02b07d59f28ae3b5cafec08f29ad57ee27c85ecabcb2ffc5bb8a89171d45be109916f151157366168714ab5b0d2c1ed94f510e607dc567552f8f1a03128fcc46f1749421eae68c0c9c9f0e041bd83e701e918be47291f8818b18bc06286651b75031606287810c5e421c727947f0cb636ea727d0870c5e18e4062872d0ed61e3c6dd85d90cb6393c5de8c0b17f22dec60c8c171a2a4b745378a751ca2243470e908f12b14b7696e8d149c9f196c3338e4ea9cf179c9a6c4ff1c1d393e31c8e4f0006539c5df8a591a025392727c63924920e041bf8433075a21dc52c8a631a0224344468bbf18362fec903934d1c9e2d8aa7bcd151b163a7aa73c8771eee0eb4ac9810d20b63a7409854e5911a10ec5e08e591705421e1cf90869c3b090c70e50f7911a10ec5da89131705421eaa18f190b3a13e2671c43b08962e0a317c0c50f02539c67180c50c5e226c4518433118e43dc5de8c111816306440294e509e6515c8e2813917260ce484350f7a9ce338c062862f1136228c463876b21ee53942799457238a05fc944878f1fa253da843c475210e3a7aa7bd503000621dc5dd8bb914be20146398e631c1e1a1c27f85f0a9cb1c84a8b8635202a579443950f799c618bc87b94571f2218b476b808f29ed43dea8b95d0a1073f0c4394ce3818a18bc44d88a30e5a1c8441e8f7d0f86545c1728fb30312420a317d4e7018a1dac67190f70f021e3c317952f29ca51fc82495ad2b6d5626a8c8e4b2b1156b6a72947f2bf6337e0018cdf291554be31780c50f1e1e0467194e70ed6545cae8947f2a5e56b4adbcbbd18222dec6058ba9100a3b447258c34ab5b54bca8b95d128fe3d34343862c9e9b3d345dc8ba516ee571c24283bf2b6d3d36ac78e43269e17d47a6558f97762de4ad68ba6aa5f3064241952e8c5f539c06287810f1e43dc671872d073e18bca72947f2b1e539c67180c50f021e3c1cf872d21ee57f4317560d97ea55b45da555b9776304c5fb8b79211e2d7a317c76b09ea18bc34386990d5651fc27c955b0006540c5de8bbb16d62ee45c183cb2081556e035834b290e17b4088955aac170d2c8118b388c5f13d403595170c5e18cc9448ec50be20eac27c809104c558264028e0f1c0e22ac01d83070b0a06943cf560788ea2ebab02cbdb0bea2fd2b01c8af2a962014af156018bd657fe2cd84f8abfb57eca72d4e5220557ee9418f76abf3030401f4cdf99be49da85fd0bf178157d65df8bb50c9a2ec2af1c475177143de67190f6ab4706e40d88632a1ef023c76b9014a0a720749bf924d002a2c749949405224e444452083bf067e121487b4ce3ab460314390905329ce1e3c3968ce2ab4703143908781155613e4af181b10bd9338e5558ce30f8656acafa86310bba568cafbc01326462852afad5db1f660abc94e4ce3a48a200c40e937f002a4ca4a0291272222403450a8e9f07a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3142788283099a1a1c26d876b2a865494a3f82ad085a10cc7b388f120fd580e8d78a6e85070314268800d0c4e572ca9240c5801a0e7c062856f09ea18a49b78283237255ee1ad8fa285070d641588430801b003426782830c59549635586af002d43365f090cd17f546feb168bf6a07340e47c48b90a0733e2484d8b788507003426791bf0506006c81c54d9ab3a000c53e87b92af5523e35886b3117e209c00b50398f1a569c27e806b207146fe141961d001a0a0c26790152a4a1a648df948daa7e306c46c8bfca37f0a0c3c694d9001a133c80a952509a2096c34c87870f261a1c26d94cd143a1daca5a9625257a1daca5a8edd291e51e4b18948d237e2864632864d19c229c46f98f26a9b30034267863502a613b403784d1050640543c9878d099a5362a92c6b118f6005aa6cd53b10e60cb4156949f8836549417a4fb197922f642fd8b5a9f2f22ac4028f2685070034267862d001a133c00d82831f2e18d480a94d89f2f3ec47cb507f89a2133435586af29ba527c00b4f61a0fe3d828f7c55d11153d36ace8a7d1a5a54547a68877075a582a7cbc6ad1f2d478e2378bb69f2f003414184cf09a2096c31a801b1f2e47bc03591e309f947be278872d0036133c31a901523de567c343876b0f021e3cae894812a9f553c5de8c1717be2fe432692dcaa9f567453e8d2d2a2a553c7a6559dac0622aaaa9d47b1832234c5fc547b91a2236c5fe4283801a133c31a828309a251ec4515523970e084c5b75393914613b49c9550b90ee295c6708e63115e2014b1842839f621ab414154a7a4de10a2141d4a70505541e6c18ba2a6cf094c190507f8bea41fa62ec961100a112c6064aab8be62fe22b4c5f91735119e5c68b952c562e42141c00d099e134412d863502a64054266839f05061e24233834d155649bc22a8569293e3172610c3bb1841317600b833326f92aae268842915560c3462e4aab803a2aac16044678506003426790150c6a054c26884670f120e7c9b3947b883621ca9b3c01d04661344266936700de15a450e947b293f208c431830f0ed151ee00e801727030984b1f536789a22aac1968c5d05e92aae00b937d05c210a41a98b112c7d0a0e00684cf0c6a4054268825b08ce054c141834d0d0e0e7c26d876b0f2a1aac00b832f18ba10a4219926f2caa597c2b484ed10c6200c4558a7b1a024f7480085f917b258ac5f042838d3200342678635202a134412d84670d0e00741cf84db0ed61e54824828308664d9cb2a86ab002e53741978863100643744558e6314f60eb4680829500922aac27694bf20022234b159474955710cc26d84fd21fa3d9a141c76b09b6119c824879502a61a1c268839f050601bc2b486ab143a005c1978aab10c50a0e343833126fa005c156842905ea0d4c141537d8b22167c4314f67acbe5954ac988771ece398c52b9631100a3384793cd83174d31761568319293e01ba141c76b05060c84555c8032c46564c731446782a61cb4277806f0d56005c156832d05ea106cb1c425ba02a2aacae58016801b096c23386ad018a096c793800d118e226c62e908925364df41ac863502a640541cf923700da59642358428a6fb292451c88cb0d32291a62ec39f001a231c62e839f018a4df4006825b0f1a419494d8a49119a28e2006c25b08ce096cb0e800c98f7238c779400d801a0314793825b18f6422431a81531eda48da63dc00d04b603141cf8c7b29f2593c1ac938098f71ab484490150d0e31ec1ac965aa37f2fdc5fe934f1c8531ee3c387930f1a4a6c3b58709142e28e44fc89f5143a51ec526400d84b60034233c62d0ac648da006c39f018a4df463d825b018a1e34832804b0c6a10743e28819107a00342334f21884a1f1a62acc550f8d31ee1cf80c51d9a096c4518467166b238c62e446784b61e340629065253627dc3c989f50f0e27e426d8f271416084c6688a1919c2022c044803f008255cc3439015246e01b4035839f1e4221c41d5964084b7096caa9839f08ce591cab5924488cf0e7c062955304b631ec463937d166a119c94d8635202a022420e87c511362064a544467918e119c8df8fb1a48a1a74aa04b35873e0314aa9825b18f6231c44d8b35248931ee4638ecd114a31ec6338a4114922324ab58a3898f73b3463d929b202a2904524808911aa52a434e8a4698f73b34463862b085610b41ad82bb0f7a021c45f94a884b70e7c062955318f64df43438f270ed63ec412d95670ac64a6c31a8a4114161074ace87c5100620647318a38a6fb3894315932c9d9721c43158eca9f6331ec3439553018a3c9c1cf876b1d9a096cab3806b00da158c94d90151482282c020803f0112022cace887714ae33847908871075629346c186ad14713c86b0f946b280a200c4554ecd86b23c8212dc25b0f2a1e3c396872118f6554c0628f27073e1dac7668fb106b20af479582029f631ab43438fb10c5610ac216835b0576021ca918a149f634a6c80a87c126fa29045058a391006590a766c72118f6554c0628f27073e1dac59a8fb10ac618aca8b932d0d0e3b349bdc35b06a610645208a391f9e58dc3e14ecd9f6218ac21882b51d9a01ba7d8c635083a1f1a59ac7211556031440c86b31f621f0cad58089166a35ca996c35926593ec6359835b02b648fc9bd4c7b8c5a158cab3950b1e4e554c06293c1056a) (ReplayFast.packedGroup 6 0x148c31654a982b6319c8dc842b0c6e4dbca9a818d0aca1a129bdd36f0bb53176006873693eb00343c78c5d13ea3ad437c962323e650140ac94a9265a4deaa54c46d09264914a5649f598ba1be48f996232cb627d43579666a6f71cdc570ca6529b208ba4fad65b18ba1be43c7800d0ed627d439b82250d5e1be48f99623002e57da4fac6f923e6588c570868718861f0c3e388030c5627d40dd869f23d64cb4218947f26f527d6343801500261324a54964313e9596e62e878f001a596c75a86f92c4647ccb33873702b21be45328c430f8e59a429e93c114ca59a4117806f06b20634217566985de088c217835b1481599e009900cacb7317437c800d2cb61cdc1169665a782598e9b795351ec1596eb2d8c5cacbf200c856565daa6a4f02934c35324d1596e37c878f001a2b84b118c4309f2179a8f9c81d23e55966a588f30aa6b1974a9a52e1a5c208ba71dc01723e238eab11c54310361f0262ed62317a6317460c86992af958f645588052001588e62e86870f1e00343b586990d561abca3f963d2ca6317434c9622ac7b58f46058b7b1822390c11c824317520d4c50e9361262a592e2488012ac7b59247a688052c953176b1e8c5d2091595e408891eacab0d3400c815b18ce03a4b0486632c8f08b47b44c5dac7a317400696472ca7308c7bb56518cc63da2b23cd6b2c7a51fc3c7876b2c8e2c0c59f8c0b16f62f3c6088b9317f22ea437583b1066e090c7688e43144e28b4347869113aa2684736838b0166122c49189390c020402b23d63d28fe1e3c3b596472c932f2c2ff8bf4ac8f35aca458a5f18e658747dd8f4d0bfe3b445cd4d6b943a1bec37e8d6b2c835004b05563fa3724dbab1ecc5d2c6f0034b16c65b0bb5588e7b0896298bb31744b18c5d1ec1588629f808aac3f14fc00b528f80da4a3ab0ecb7317ee3b445d0560ba95617c2abacfd12a2a295c6968ce12ae9582631b856524de5696745842f062e0b02a8cc8c92a315666b048acaaaeb22b44b0957515962cdc57d8ab905ae3032abacb3b15fe2af416b8c12aabf52ac439554f80de14e4a874c5d98ba54f616295d0a8e330345be8c17175651c45ca553398162dec6088b93175248f4565552f954654ca62ed24518b953765058a4d13f22904a3889f498bb3174732cbe10e42305a62ec65d0cc201bc62e926f069a08b443983810df61bf4ad785f11ad72d046b5804298bb1dac006878f0cba198403786390bce13fc5a094dd14de29f44468f5b1cca11b462e8c19291f37545cb4e65855a13fca6e8a6f111a10cc7ad8a7d0c6e056c214887106b20d4c39b804304ca523c174850b018a0c84401952f1cca303aa97ce0f2c623172156c63702b60ac415680430a160312a6ece491a5a5454a538c18a9b30bbc21654ab8df61bf401f4c5d98ba22b2a53cc0b1c1e3042062c01702b218da006d4a7001a15bc88380c50bcd529e3c0839e8907112c5c9439f801a15bc241839f09f938b623a90be99132eec5e08bb91dde2e62096cdb70259273e5f087218bf22f421cfc39f2a5e133c062800d099a1c82420c83f0db91c8631b81812b4916861e38df0873f03141cf878d15361cb424180c5001a15bca8b84f50036133431b818102b201bc39085a108b6435442a883d19124f12390c72d1ed249c407a81270bd116869228483001a15bca8b80c509ea18dc0c086850e4201bcabc8159099a00743c7872d0c720e7c3b58609143a09942d088031082273c60b8c1b2a32392c71649cfa94e223421982f5139e303c72c8b8ea94f29bc5348d2d19c25454a8f95a31159273ea4784c1053e0ab44e78577002d523e5138c731a02297ca8a951f1cb22e4a4e7c9cf18322dec6088ed11751273ea458a591a0228c47ad86eb293242743a287af0a5e273c4e293dd0bf213aa9eecb6f04862e727adcc151cb22e422d0c63702b24f742d08f5b002d16862d885a0a7bb21641969574a46f3da41a682e3294d40ceacc8bbe9f2b20646154f678dd61d22241c00d018a15bc241953c9e9b2f342ff8bf69c5b30346098eef175532261569574890713c4b1042c59682179a062c00d0ade0314162878d09f90b16162800d0cca196c356948c88cf0b943e342c5818a003431486270d0e15bc31c839f09b61dac3c687930f0e48dc883929309fa36dc00d86670bb24dbc332865b058a1abca9d8fc910e6572c23384832b5a045474e8e2c890753647ca4467943a0ab41a69479085a534421994b5111a58ac2338a6f16f22e9c1d8821324a50b16471948e85072ebc5b68bcb1c3a2e6a062c00d1ece197c8199553001a0b142b784fd001a3d9c32f82c512c61e047b3878f018a1cb4141839f001a18a462c95251912197c16286870ed63d3481982c50905322622d8c88a06700347b3865f18b2031435886b311be537400b882726013d9e006856f058a13f434c86ab29ba0a0c356947f018a5494006856f058a1a140c6818b0c521a1c1cf876b0e5a1e3c3c08f672a9e52aa7b3c6ad085a0c3418c947c9aaf2f2c2fc8bda858b3d9c006865b0cca4dbc2ec80c509e20a0c26884cd003a006c343863909b6550c8198ec328fe1dac8248d57058a0eb49ee87891f760efcac053dd8f2a089c1c184332b3a29ec6808b0d2abe4f72819d0331c4141fe5c98c17177a1104b2a4f67873e0034314936f23720d4c1a6865b0cca)) (q (ReplayFast.packedGroup 6 0x1c7c3c794ad0ed6425450b8bcf177a302c608880516f62cfc560876b0e463b0c1d683d926c22d840538e9f087611d453e8a831c922434a538e070972141428181c32095285e3c7876b142e32dc1d68722942f1daca858a63121a295c6708a591a021e3c50b8c0929ba1c8aa8ec54d00dd1c8e1a58ec30df61bf43919615288153761d683d92bc62d7474f843b258a12e40e392b51a4a54ba50bca5719c2297c63994dd1d861bec37e8a1702225172a8cc9cd225d542e52b8ce114be31cc5dc8bbb29bb201470788ab09fe1a1cb208ec2a12b56dc84a8cb71f7e50d41df8b6d1f7617e45b794bb8cb64a0aa1acb9b0bf250d289fcb6b077e2e6284ac60914b2297c52b8d2d1a0231cc6709277212a52ec6048ba5067e121421d913f111552eeac78ed1100a1bac7078acb15be2c6c5cd88ab28b214142448a0d920628342ff8696a95b1ca41cf509596ee2de4ac38b6885bf1c7c3c7876b248a0b7a7efc60516c939963028a8d16c50b7e30482df168e2b246078c191782540c60d8c1516fe2e5c19c84410d760f2c63c887714b234044c88a4b191e396c83a85cb2102157450042df8c120b7c5a18c0d182e304c5be8b9529220f2c35d909510ed0b7e16f8e65181630445c98bbd08ea56d42208acb0d3229ec31889a50272544a732c6091cca3f7c58b8b8317222e3c5b395b50d76425465b83d5151a2d3284aca5f14ae31cc67095989fbf39947ef8cb707960f347dd8a8d16953f7e3048a5914be295c6968d01132226946398ce1295a56d46478e5b0d7615747ef9095162656645bc509588820ce423a907507962b2c65088af1a4a33348408b3b15fe4252a56ca5f18e62ee45b58bbb07962014a49ce0f226b398c78dc4ff1e353996a458a5914be295c6968d0118e6338493b8e6517222e3c5c08ed116cd39967328fdfa9763022732d4bb2b1d0b7e16f8fdf28fe196ca568e6511922dec5c98bbd17be110419c9135144e529c27f8f34a26b264489a8a8d16c13f7e31c8fdf18322f0460d8b7f172e323c1e58df09fbf3f7c6068c17177e304c5be8b9508ea0f2c7578aca9fbf18e47ef8c0b1822558c5de8a6908ea524a7efc6390c123f7c65b94dd07962db47dd85f90cb62dbaa6ecb83170a56d42fc865b170d3f7e52c8a5f14ae34b46808c7319c222347ef8c09171e2ee4a5dc4752a393f7e2258b1717062e44ada86bb2b310b7e31c82df28fe196c7ef94ad98324d065e985f917c53f7e9638e3f1f9e54644648a2d181a2df45d5958b1fbd38fe9638c0b18222dec5c98ba9177a0ec47688243090a38fa16fd3411782306c5cb82df2a3d4d06ac493412916302c6088b9317522ef440284411b8d4d0652c8a5f14ae34046398ce1111a49dcaf8844112c13d767ae842ea4331a647b051118ae618b2395ca310f4d1c7e315872b0e3e1f843c787f51ab61dac88892191ed249c40758a1d07e1486634387cb143a491490c946f1fa221dc9a08a5918362e5ca44cd01186551bead18c18a4974dbc3185219a48a52b4a3895752a6544460a982c50c6d2c7658e8bd09a3b1bf437d878f1d1213243588d1c8993126424a84970026132268ec08b02b618dc5a09542986f152494d4b1d978619345e349f5a57a27d2549c017291127d6006873715261e3c68e878f14ca18ac1778223255235144fa8e89099311b424b8499099127d6b108c368993493458e900d2222132489383bf066e27d2744c6ad15352b863588c7c952718ac006873715264af43c78ae11a3b3a241174ae18f1e299446382ef04462b849548d4508da22e424b849929ba21cc00b84210a7e18da549c00d0e6e2a4c95e878f0c56299468e822f26de54d49254d1d8f1e299431582e905de088c90c8d1d15c24aa424b849920192a4e0068737152608b4b314a938f1e18ac5328a93243208bc9b7924b9ede0d64217842902a6125ca5d806f066620942d78862a4331e3c532862b05d20bbc111928f25523514570846d092e126490c954129b9486600b88250a7e218c2c78b4895c32b843148a9a95271e3c532869d2a6a0ba41778223255235147e78a9b08da125c24c8d1d224e444458e84c9249a005c54989f591ae30fa315c00d13ea18ac37c87372cd212a4820c6f90f1e20f453287c2895312a444d4d6b88b6316255bc49309220052315c9f524b64124b3687230dfa1bec43889f524b6554c3c7876b0c564d846b58ab72b5e51726b5cc1116f6302c5c983c32ce22ea46b586871c8608e4862849309221aac009462b93ea496c315966b1abd18aeb3686fd0df621c44fa925b2aa61e3c006876b1fa2492c34386ab2cd6226c451885508ba116c03785750c5641049a092190926592a90cc431243243129a0cfd12a165934a375041942e41044fc524b9fa21bf437d88712ce659d463388a30c6252ac9a08a1713f2010450584172ce20eac9255675a56e19a4743960aace7022cb358c66acdb59b44fa925b209159b64fa800d0e6e59a43c7876b2cda302c6088b7b17260f0cb388a1d175159c61218ed1066e31d48f6566dacda59be1ac8c82acdb1e3c4fa800d0e6e59a492d822f05de228cb35c6651ec14aa61ad92a8acd3357c1168c58a8df51bc5c8565ba96206ecb334d8f9b1e22b2b21d36f0bc158261a6815b2c12319aaa7d66318ce18c431681532a9d57de318862d02a614e403754d98c72) (ReplayFast.packedGroup 6 0x5aba454ca0b006626b44f08a49003e0f1c45456b1a4de5974b57c2b5044e0bd2b56c6992cb93d761a6926f1eb95a7e4ee969ead5719942ed56a9981630444028b3f158240644558e4b294d3a8e1a98ea32d4a505c40d881d2cce05648dc924aa82f3c4c5208705282d3a8e24984912cce150c40d8ea30f895a9e0ad835b2952343c21886af0576004a789c70706b23c4ab52c35b29512aee23e8aba83df07bc5d456a384720e8ab50c4930922599ab4fcc2f0b560714362569d9c4a056c520569b9d4230b4b3c569985be1e52b4bd36f2781533e15994cead2b03c42ee56938c062d72b48d13700dd5a3e7bd8fa2ad1b3d2c623568b8c062c3ab44c60316a15a1e04c809b0979528631892c10c561784acd94a0a13f427c5fd45d58baa1c62b42c00317695a0e8e288a2ad03436c7fa567f817a0e02b34d26f069a10ac21481532cd159f6680921d157559ee3f2800d2c9522a643b8a5719c2297c6398e3514c6243452c921d1a024b64b3c88a9123631146928989185e0cac0cc84bcacf31f64226888aacef2c9c2fa8b2eaceb1a3c3488c2f188a1944227888cace709044088a28acdb157438a5669856a01bab25c7e50a7a19742ba439594c6243452c8d01089e0e54446521d9a02286c3eb921d26e556e601d80390e9122a63718a5719c2297c6398e35115206945148745007256e2b21c65f11da23d2b10c53d0ae94b0e19492c2a5af114c96b55f18daa1f9ca9a55db915211f40d287452b7316143cf4e578ed6136c72b839ea3570b8c8d54abba5b22aea273c4e70fae1c528aec65f11da4572adbc581241940664558a7b1462340453e87b91d064a9c7c98df7193e156416c81770afe406490655a394b2297c52b8a1b1a0231cc67092a71f2637cc6fb8e0f1c6a2b2c16c855902ee465a213ca1b1a02109aaccc4490971563e0d4817b03a9562619b89d4ab0f2124abec00d0bb555d6a9a86d4aa67084c953551f96ea287c5d15411946234046f994d9193d17562ea836c924350444908b54a4ef2ebc2fc8bb0a1ab0f441e98b4a9c7f2ee44028bba8c5703a42f042df8c56306416f8bd32a5e55f2315c2df0c5654bcaa94cdf9d3e2ec20cdc33f2a0a37fc0cd80b118e1322651a8a7e8c570b7ca5687f30c56337c64486f90e6e08b41128c59265642e429e91c49913322466f82df0fe618ac3c78c0b177a2dec6088475159629f47288e1d2a3e2ea2644c2df0fe618ac66f952f0f1e52b43b5951f19125924ac788052b723efc1dd9434991349dc7258c8899bf0b7ca9787f30c561e3ca56876b1c7e337c0018aa115c62c7c5de8bb917062dac5d78bbb176a3f44a8a88050dd6296452f8a571cc6264463986870d221a3c70790a128b230bc27f85032802582c47b8737067a08144c680af06d138fe3f986f90e6e410444d90d505de316266fccdf1c7d54be3f9865f22cd547e761950ba8ba522e37d86fd279b04447d15361820a00fa4bec5c51495002e005897c9f9f2e6ca1a8fcea27f1a647ef50b3830218da7efc5e720b617ac5a08f770c5a18dc33092888e3f21dc39185ff0bf21c7c2ed865b14132e2c1da8ba08e472e141da8b9a8e3f2e1c1da8b9c85bf1c7ca56876b0f1e0b7c37c87e10e462f045bf8bd314121cdc102822d044a4cac29e854500de4f3451c815101ca031c76180fb1832303c5d6833f04860efc0838df9008a2d92504cc1b17821e3c3f086f9295a2e5c19c84410e6e30645bf8b9707961dac10283651322296492288768e470b7c3f086f90f1e1c7ca56876b0e461cdc102822d044a4cac29e854500de28245bd8bcf177a29041a8815101ca031c76180fb18162ea419f8243020e2d8402283bd1bf12826a56872305be1f8437c8737045a1c7c112878f1d861dac995853d00de44dc5048b6f0bf22db2504c3d1265614f403785452166081450484751fbd44de0789642a16751fc46495350d322924829c1510c613f7e995853d00de15148598a7d115a22bc40186870f86576cb3186309f9f18145a74a09977e2ebc5dc8b6b13ce2e6489f835102a203941218cb7018e297c689810704f601145a847238e3e0b7c3f086f90f1e52b43b58723179e282437c873710e629940fa835718862902504cbbd2b6a1aec5c98339182e11045bd8c0b16062b04b1186091752090c24283b11f9a266c4cf8e51132226946398a7d19720d9ca898409040e02ac14f8c430f86200c829874b1166064428285030d2e23f450447238e3e0b7c3f086f92c461e3ca56876b248a1c8a732c44106721022391c723177e2df45e88b95292211d41e58e65226d30fe3028b5c8e471c8c37c8c3f2b6a1a645468fdf1f9e200c3e08545168250042f881132b5600fa7efcb671696110419c83cd18f217f4064910316dd3f3e7e78cb714ae338474f4fcf87960f545a64c6f8c0a2d3261fcbaf2b1a2a34572c60516a11c8ea458a5719c22b943918bb895cb1be45728e9e8e474b1c7e7948b14b22644aec8a571876297c63986f915c62c7c5b58b831732090c61f838f09161c8c572c80315c9285e08b81008e47398c3a390a10e9639c437688f7015231bc1b442dfa48a0b7c38f878f142e30645e0936117a61e3c39183d91fbd53760e38c46a6c3303c5bf8c19175a0cfc1df846f187d285e16f871f0f1e1dac50b8c1717a2562439183d9212b18145b14a1785be))) (q (q (ReplayFast.packedGroup 6 0x246c0ed90ad12be200c10b94c91d3d1b6e0198bdf182e2f3c3438e710be62fe436d90539092212caf846db8db65972645ca29060e22b236dd2ff17265a645e7833105221b6c7598d010be62fe45c98bcf0bf62d845468ba928de529419b90628db74bfc31c864d18ce322c5fc8a41215a26b441e883f02b21b6c0d691b89ce300cc5ef9699179e1a1c50685f32cba2fe2506c7e72d5d2736347869121b65a046ed965711590a4615a92a91efa2902143c29100de0a1c8298a408e3f5a7431b42cd8c723452019c68705be1dac3048033253e0b345998af717fe2f24600871f10ee17fc3028bf3139a2d6a38fca5f14ae31cc6708e071c1e2b2c1838585034a2832166d29f00660b7c76e86872d3209ac3b586090e3e2c1c5a18c0d18262f44a7082cd10ee17fc3028bfb16c62736a5d905b2b250b3652c8a5f14ae286c5188c7319c2381c7078acb060e16147388503034a248c4ba89cd12ca379c0f28249090a46d43e882cd0e2d1c7e94f803305be5a649cd871f26de176c1cf857110011c7e16f8edd0d0e01b4034871f073e47f48838e5720ca1f2c00e8c6514e2222431c94f92a711c7e3b5868729b6176c32d871f1eed536eb169652a9b31154113834d06f54e6e76e86870ed6296450d8d011cae53643e588890c724e6c40085670c594e6e52c87cb14361c5c102939b2612553a9cdc06d14b2568c7b480ef26124e6aa6cca591436395c3b594d914b21dac9848a591a022eeca6d95db8fb2110c44554db8ed6536aad1c2c914b24c24a6dca5719c2297c6398a591a022cec57f8abd18122eec90e8e352c5a568c347869121b6311aa6cca5719c2297c6398a591a0218249848b3b15fe2af4604921d1c6a53649b795e117224674aed8abd15fe2cec52c8d010b86536aaf0c5e101de4e6aa6cca5926120cc4a6c954ea613340450d85c30d0e1f34a089233100a202c59b8afb26122f2aaa7c2c914ae338452f8c7314b2340459d8aff157a30245c8921d1c6a553caedd5a30d1e1a44b46554f97222af457f8b3b0592170c30494db8d76576aa6cc06d14b228c4680868708aa089c7b482f501de0a7c9cd87cd1be653643d6539b979a18145af529f85be278401982df0d0e1dac94f87cb1092212c4e78f610daa197427e8edd1f9e2964af08a1b29b54a7e16f80330ed600347e7929f139d3f3e43b8f6112422a347e79592a53f3b74af941258ed621dc7b089212cc657449cd8a8d2a9e2d04ac98359043a17a4092929eabe757ccaf055a397ea2fdc5588b2f2b4557ce52c8a1b2be61f349198dd91646568c5e555f38bf22f327e7d4fb1f9d57865ed8bdd164e2aa4ad154dba46637645918bcb2b462f3238fd05b0e3d0fbe0458548806700cc7aa87e71096212434382df07de4dbc925862d02fa52a683285e087df1a1caba8f60806700cc006868707de4dbc925862d0a7a19fc2f053f7a33a376a4d6c7072c46043e08780149153007438293f687df00cc7b0800d0d0e0a44a9a806f20a61a1ca9a92c1001a0a4403788a9050f0a1c38396232b56073c9cd410f903a56aa019c0330d0e0b7c0878bc929de2f2467683ee821f00cc343810f19da26b4ab04a258e0a151426c8a251f5126b6087800d0bb61a1c019810f19da0b243b58639289a1c8c52c8a5f14ae34046398ce1111a22243eb8a090d1e1a444d68c8f088a2e3c58b8a9915b6589a4d6caa1135928265da8c8f171526b65c18ae3163e26b45dc472390ee3f7c39185ff14115136676800d2ca533b6036865b19da4b04af994da821f3d84087803300d21a1ca1ac6310c5a4f069448b410be14dfe5c292158bf22e1a7bec21b05660bd2143c83d107e1b520abc227066218c4af080bd02ae004c9bf82af0f865104aaa828709420c82087c00d00661dac31c810f139e3df45378d2d227e1c7a7bec63929c9043e00680330d0e5a64113810f14d2338493b8921227e50d461a8803215a06a44fcc7050a8a29b20d4d50f2492038494f410fad3200cc4e78227066201a4343944d021e0bd43828545055e588c7be86371f52005c41f81a90db9043e11383310d0e513417a82b3055e279c4fc86370a862d04009810f0bd1473668a8bb8941734545d749f986a259fa4f3cd1513cd00ce34380330fce5992019c68705be00cc5e489f929de5a5c03692ff0cb657cc63395e1239a27da4fcc2df006627865e483ef8bf22f62146c53d1c4900ceb4c828d0066592434396972d5e0ad4b5886872d2e5abc19882b500da4bfc4f0815b06b652a4954863705de150c47885b510c64eac9bf92f90926038c13483ee93c3485452349ad9e96589a019c5c30d0e4bfc3b586090d76196c67695e118ce4f040ac82c92d5e47344fc8033135a282c4f08a49078e37c4aedc6e319260f1c75987d710ee280452f839518e6576a146c28d1ec14c162368430a5f30d6ca5492f900254bfe38285452c4647cc0624a15869a4c1403745a1a15a570c40192fe851b355c00686872d321dac14685a12cb922a650a85f9003d168635d868704d6182415a83311886168463388a92d631c1c10d8359215a080c4018239049e564ca3051cd8e0e47cc00a45a1856a310c31c89cf239a2e1c2d08dd4a39b4734219888d14de34b4b25c71f151a24828e6c2f52552086c8e6428d801a0a34148c5b32c950a36b58828d052249c2b57c4550662) (ReplayFast.packedGroup 6 0x1bc7aa8a4105661c1c1a785a08a6718ac299881b103a4c1c80642ab92920ce4a4e8e65137602dc0a385c100f2002415545338bc218ac078959f1eaa289429e854329422904383965a873f0d54763413b94363404700813a85232ef431c92dc824b1dac019824d18160b7c60186e3073e29f472487b91cae1b6c09296a71482241c2994125ad320b7c019824d182e0e7c53d8d010ed6302c60186e314fa39243dc8e570db60a44092881b103a599c0dd8d90824b5a6416f8033049a305c1cf8a7b1a021dac6058c030dc629f472487b91cae1b6c14884fd179e22a4520815b18ce498494d8d0f264614f42da832f024a51f45c987cb19250a4631c936f111a1f9c198843305210e7e126803300460b7c45588af100611b4299815b06b646e41cf45339e26505c52087e71eaa15149b791ba89fb09340118c0b05be300c37180330a662ef47cd8a7d0f7213f2126c03305be09345e4891129dd0936019824d0b721a5c53e8a7b0f7234042ff894d17f62fd43718e57057239ec504494d85be244234bc6970b72008c7cd958c8d2f16e401186969223196cae890652c591a5e89f8f8a8b7309343b585330b721a5c53e8d2d10ee17fc1e38b8a920f4cb441c8159135922a638382bd194a0d647d587c30a8601a43e59697195e1abc102808529791b6e2a28a2502a6199c31a46978a6609340198023115622bc401846d1e2617fcb538a470e0a15143e48a6d05765494b4b45b980665a6416f8a0d073f4dbc1cf453380660b7c32d839f8bb60e7c83291bb1ea904965068124849b00cc011876b049a16e45c2853314fa34b481b45bb94fa1ee472b85da8b732f2c37182b914fa14ceb0388ae85731ee472b94da849b5a645e88bcb0066008c3b5824d170a0ae45e385ad14b2295c680921d19c246747a585328b5b40dc5c24533954a2c8c6ed8ae71ace22ac457881108fe247a15ccbcb0dc61dac15c887714b2286c27ece572c590ae61e38b84849b28349b781250fca55f2092d36f2cd228540378423226e3d741cf40338f2e008c16f96990ed618240198ac116062cfc6058c03179e305c5ef86e319a604945c9824d14f60ae445742cd9f362ef215ccbdf179e2aac5ef8bcf0bf62d84546946e849b13943718a1b1a0232c4273919d25ae08346ed8917139641ac29989d5067a23ec281894c824b305c3718bdf024a2ef45e785fb0be62d845fc8a8d17523e1c19f8a7b13aa171496e4125941a2f3c2f996ad17f100ce01182df2d3200cc0928d5683530834a84412593c2273c7b086e304d61dac30486bb024a13f4b258a5914be295c5318a1b1a0248746398ce1121a38d46b388af0352335cadc85f9164e2e1c8ce844b078e375423f8a0100fe05c4a1041a997862e145918ae7154a34048ce967c806700cc7b0413babb65a02019c03300460b7c3b5812509fa04ec7cd9276827729f46968fce824b16ccb3d4033a4325a645068023024a295c67088ab115e200c2368f132cd21f9429e92ff0f8a0aecb528087011638ea011c2df2d321dac304803316062cfc6058c03179e305c371802318221f34402813b17be06a45c9824d177a41fc72d84e309ba29bc5388a691c9228d467094a70f4e22b42c295190a5d09366088287181620143718bcf167e2c0c56083f52612289c53d94a71c0e22b42c28307034a01fc48f897b04990a1e3f68c2d233909363e691b519361ea42298a331bb61ee470041a99816201460b87cd03524bac5de41a99816201460b8687261229ec456846d2d4a06a49b7924b2bee593c31685e102b22904611867f009214d4b1941a988aa089caf3946e8277302c60888051806305c3e68b3f160613942f992d1290a3e4c2c281a514321e7c65983071c0d008e0198c170d0e5a64011813b172606a45de8339050e4dbc92592c10c5a04e429e854300de05340a896671482207419782b9049a26b423687cb28550a1e5de8b9305be300c60586e30d0e1dac16480690fce33b40068bf9050e29bc7248a250d7a29a44d18bf908822f3c3008f7712b212146e38f0b1cca200c09c829f215a1f0c520887101c6504a143c68f17262ef419c8b3f16062b0434395630c72193c3189681139a04e46b78a7a83532e4c60b8b3f16062b0434396970fce0cc40068ea325fe0a445d48433066e51bca52890705ad04ee011868705be04ec9b792c10c5a55cc29e969082775a64343802302761f9ca2641578c9e1f5c444413b941a5a5a011c033182e0b7c6018c0b0dc65a645e7826b0ed62f7c27286db02ae2e4c011919d0fb25732011cac116062cfc2f98bbd0672110427287970dc618240d48a6f14d21ee44e389bb19c2268c7008cb10b7616e410688f711fe23ec48889dd140e25ec48b85ad2a1204ec2fd86970046141429041a9977a0ce422084e50dc6223431c865303521c6450c8a23131a33ac2e5836a83532cfc96b8ac11bb625cc19c84410f2e1b8c5818687041a41ac4dd89a7216e54220abc03317be2f3c34385f317f2414c0198bcf17be1b6c2f98bf90d0e055c454800d2a6a0a1a0abc0330db6305c343806902ae4a3ca1a4157801a5a6416f8c0317be302c37186870ed6055c5378a691c9233841138069177a2f3c60585fb1fbe2d845d48a250352597c61a415785920d7c5de8bcf17be139459f8ac104d61dac16692c102ae4b1496c8a410fae)) (q (ReplayFast.packedGroup 6 0x319c8dfd28f2c11101e0118849001a239c20385db1ec10e1e3a48387131937b6162862c93cf46fc60944078046239c7b08849001a20f401188e711be279c203866326de18e43ca802318da3c649e7846d092e37b46118227266e3da26f6ce3b0aee0b243b5959310ee296452b8a631436340461d890d1bda4a7c6f98bf312262e3294fcbab172a0cdc4bf838c9bdb3b746008c0918262e4459d8aff157a2fdc5e68ba7281e380490582471bd94a760478091104a127c4614e218036007426b8e209c2b4a7400b8e149f1b3e347a749e793ce49868dd8022a403126c45f51bbaa861ab48aed2810bd542be24e9126a14b2a6c7c6d5651bbb1ab477a49e780461ab401189e724012c7658695f528ea3e348df4a0996ea38745d149e78046279c424800d11ce594a4f3c02311be212400688e7080e1c8c52c8d0113ce176ca5f8b0d2bea51d496287cd17222fdc0188bdc93cf340431c8b0d17f617fc8ae47238ed61c8a203c02310322c742034855a53e18c2203c0231032467c01186ad24c22154857800d0046206420392c10c62588496844078ed649848dd802311ce1c8c52f8c7314b22644680879504d6237c23290af001a206430486390cce4dbc16490ad1bba4c245048c0d180a2efc5ca8bfb0dc610d41e383391bbe289410289e7278a029c14f8a9b0322298c4868a57187629644d2846d093a12dc25c840717563ccc0e490a494131dac01191bb11be239c93086390e462964680915d0bfe2822984c72314b2340498485430c6e535c2ef53098026005c4f34ddda15e4dbc31c876b24c246ec01188e70e4629644c888df08ca4c24102956b0936564c9918bbf1bba2e52991cd0121ed4c2615793c4a5a3566c94fd4d70bc1498601190af0d5a2064b4b9267056a1f14ab58543093238ea12dc7050a8a096a90ccc0519622f82900c8e71ec13aee0ad8ebb255146ee85791bb1eaa199cb4a51bba15e0034a6d513780d244da4f3c9e714912c76424919e94172f4458e8a0aa33f1ab445e50afa15e3d828aeca0b17a144fe083803ea25f34545da50b7aa1e041c2f550af804641fe47388190d3a22f283dce11159541ce3f7866b18ae227a829c5dd0bb6406660e9456a01b40345aa85f516b1403630185fd17ad3f3e0ad808a9f2303b48814f5d8fde228a763c3c7171d3a8e6328a5f296d39c61a5905b1c56408c35586af010929b653696969caf4d249b74e37ad262fd2702c3b51bd1364615e82029adf1c1c1014ced878e2d320c2c183030a0df266bcb511a2a2d8a555ced51135285605780dc940f218c83d87c493bb38146ea49cfa506531a488d06b288e23ca16fc4ff1a9d008e01182df139a2f8c4889048851b1f9414649cd920e30624e3c60517a5088615882212789253611c9460920f17e45e948a989ca2f4a450c30d10c51b6e38c8ce501491a5e19b86e304260ec4768809f144d170618b842a8b770ce44c642b9867e42ba148c6651dfe23d444d8d371daa05fca2940238046554c34c80232aa60ae41488023118e16ec44d884b2ae916ee46387fb1135168600b919e89fb3d5440e8fca8523008c14882b9a48a008a148c65f2aa5027e50d899120e62752019c01901e9008e0118033013e199415c82911f22176a166ce372c890ae6011809f0cca0b7c31690652d55027e04f8bcf17be1b6c3b582df004600cc04f82cd179e300c5ef8edd09fa2ef45558bcf17be13946088c0b167e2c0c56088ed22ba2e4c19c956d14fa29ec3dc8e49134a0ae47c494a70f96141489788a089fb027c5e78bdf1556496c01142cd97be13f45e7409f85be00cc011809f059a2f2434c94ee859b1a1c76e82cd243219942dd959c859b4864148c6652b0e495a060c5f9164d027e01185c1018200cc04f82df00461704ac185da81833d844768f04813f008c16f85c1013e425c316409f9ec223b492b403380460b7c3b587e3001a03040198c0b18062f3c37182910d2e2ef42d082cd14fa29ec54189931c92269448688a917260ce436d8bdf11463b8c44d85e1086611d4a82883d11da03240c4813917f20d9c0378a251f4e52948568a4116c256bc1ab809e91531f8c006968324aa2154b1046db8d322aaa166c6970599168633285a08d2f1f8c00686970db6588442a889a8db71f8c34b9396852300cc011829117be2f3c2f9964317f11a5e62c86270c5216e22e0c65f2cd516e622d82b52af221c421740c18066008c34387e30b724b04318862d0a7a2d0447a883d2b3626b452080c10be116e65e78687052216865ef84fd8cbe2aaa15cca1b13aa480438c40338066008a159c5f917910aae21a83c7096d00ce3f1800d00650a463f1800d0cca18c431688a32582226c2f0853d107a19fcacd845b29ad09365da833917150496597879e8067590cb558f6080470b7c3b58609004600cc0928c032d52305a09dc1711ce90496019802305be049448894f105be2444b24876b05be2444ab08edd0c1204ec53e87b91c9234b415c8cd70b5a3d342ff88051c1e2cbc80c413b915620147a6412593c2273c6ab963d14f63d848008699100a5042019c24d024a2ef427e8bf90ed65a645e78023182e302c16f8c030dc6334c59f8b03158200cc2e187970c120a447cd8a7d14f61ee47248d01134a04ec72b8e012bb6436c48d890112f60aac5c985e10c5603c4acf8a250a7a) (q (ReplayFast.packedGroup 6 0x2aca845665a39643daaf9c7312be61cca7f6c4751d3e3fb4a82566391d223d4b2fc65f0cd219ac62c8d37113a59761758f628d2f1a5c5fa4f6390ce3d8c2da565b9716234c5cb565786ce16ec4c7565598022f347238b78aca7345417d9066ac9f072c83d564b8bd61be43f088730e66030c0fa950eac8b41c45f15643975638745be563f974238745b95071a0e22ff2b1ec6f91d8549b6112926cac6720145258a7b11590a7611583e524da0a7414c832f04d1589e1f48882ab8311d4ae05623875e0ee45a6562185d2219aafbc225194d57cea8b95f1ab962cc43e34c7798ee291aaf0d0af118907660c781ad03b157462378b4eab9317ac2f388e52501570621d83392b05568e53a890d24a1567e2fb8b5a8017131c0055593867e470470e5591867e41545a7558793760b5aac1c3c501ae3c1e78382d6aafb0ebc83140f5817a05f407a55758ee24a9a96dcbf317fa2dcc5fb92db17411a5e5f98bd717fa2e2c5b98bf717421dc434b556d8eee2dd294fc01b253e18daab5c2f11139558e088927499ff234c67f554fa0263e9aaa1cbb7171a301c5f988d3000d54e65f188d317ad539e72494e6aa5f23a46bb8c59275954668f8801301ed002e106800a833711bc0cd5511a58218b44398b410e0e17c4a00803ea9ff0c6c13454f9977e2f8460d8bfb16c62e54ab89020a9df07d44394f7f8dfa3dfaa6dd5c9180d532617482eb0701531e4658002a94f34bc70e54a39ca60e42a50d18714dd50d6a1a85eaa90b0f6c7c0834b2b5a21cc93a87052b5d51f69a18c2d1f11514e537888aa5d72334975544d80360452a23d591176150d62f38b41267150ae4b08b96a8532f344028bd2a843520c603541797ba20145f14f058cca3c12930c023118e4982a09cc7f2ccd4ce631693390c6d4f264d3840aa78b0cfc21d92c508de50a29dbc97722a54dee3ff82230e6d4cf61168736a647377c5c8529f8b321522933cc09174e38745bc51d58456555289bc45f152542be04794fea133126c462415d811e006c29f815d0c6d41060bf806e997712dc25c82f9032632ea7efc5f7169d3a262ac966c9bbb2e343718b8e9527089caf349ab8b3a4cf241cc22921311c8ead595c101111c7e460831f215d12a662982e508d10c960d681b702690b0e4d585ea8047008c35682c30e46008c19290a5004612a47448849004612a438f8a92864b008c3568023064a4292299c53318150c96391883900462f7c47383249073008c41c89f591be0a4241cc023214a1c8c5de8c17004610ec41e89f518160b0ca56883918221bac3c78b7b0ed63c6423690b31bba18e4b33849b17520cfc70e899b133e34044d28c73111e10243ce8a1e93eb008c4128091011e27d268ece1d18ea4c7a4facfdf1e3120e637c88190fc2101c39b88c3226e4102391c2c300461c8c25486ad107112a63f984a890730b0c39180231a3a3a248ea89f5107222f28eace8900461bec37e8ef325fe528a744c023109227d437d86fd1d124bfc24b94a29a3b008c161872323aa499a549ca931a3a008a933ca930046429468ec84911ce27d437d86fd1a3a4a7c04551d590321f849338e1523a94bfe24c96a5010d47566368e3a9527008c9848a930953237c2544a9380464c248ea89f50dfa347474492ff2caa125c24c8a92a6131fdc6ad815324954bfe01191d50df61bf468e96550115475637c88190fc21f0c15a96969c2b1be4b11472380461ab43914a9b97b6421c8e64723858652b401187230fe654bc46f8a251896314463f8c590cd219ac17582ef0b6a1cdc43186fb104e2a6c70a854923a91c8e0118723153544de116937aa177159431b4d0397624f747e68b9c880f20643f084068e47008c852802311ce3d8401188e72ac20b0ca5690b30c72536c01188e70e46340c87b50b38c6217840d994d69fbf3f7c24f44078df252c43e18b310e6d0b0e01182c32612101a72ecc590ff64962203c0230d5a008c54d8023080e429242bc54310ae42cc61c4a6d8a8629b2203c023080e239c5fc8e5d1f1b42ec5ef4e5d9092003401184070586125c24c966708da4c8c60b8c030e3e3974608422188aa088272ec5771752302c3b58bcf1bda18e43318df314de29d43dc89931ca224349538f93040a13747c68b93066e39727c6cf6918464cda72ecba9167e2b045c98483294a397490584b906ce02a40ca8c708e3f150c97f871e85870b0c01188df2149289646f89ad903222f242bcf552c450b0e01182c311ce3e32161c40712c6008c16190a48a6738745d442c3804620f478c85330ed6101c60b8c03177a10ec6fb8a6f0f724a9c1028a75121a3404b1584db0f2e2fe401188b908da215c4248c17177a37749e48b9318462d8482a83ad07720f3c5d48b7b0936579ca7a94870586535ca8880490c6e0a54b0f93b68a67008c85280230d5a101c60893c510922fe460b8a27136200340118819080e2ef46058c030dc61dac78c846d1bba26b49e48b93226e14cc6118a2526de2d8452090551d520d4407483ad2882089c56753c99362266c873833916c2416c2f58ba901f637fa9e2cbbd182e340468a86392b0d4e6e19f89d4a6930d4c9a4535987962b52203c023080e42929a4c49527924d62991c49515354c269c48c590ff6116c62850a58d5a4292203c0230d5a101a968c7d114a918a6314963ea53f) (ReplayFast.packedGroup 6 0x52ac39849fd981a2df45e887772df11456a3a8c551ad6514486689fd0a2a2f6c5548b2715d62f645aa8b9d17862e1ca9196fd1b4611ec8c382d68a2b31546b589fd28aa4334656959f1fbe276c19b85f7089614545ae90d916a527f6866914d06a63dec4fe8bdb15522c9c5758bd916aa2dbc5e18b872a46007c6d183cf230e5a9c23682d693fb0d4c7bd914d1d761aac35789fd0bee168407c8a4693fb1abc3558353241e03e44fe4ebb86a63dec50e914d2a223dbc75d8c76a8a335aca468c55229a51d46db907328f2514434386ab0d5e5c84a8c83ad2e3e2dbc5ce952b170d54668a6888110fe546442482bb23e6310c95b97239f46041c2f6572197422dcca958b8aae3f1934b8e847b1b064bc453e8a7b15061ee47248d01121a396496c968715b62e3c5b38b8d1bba2e146d187d7005a4c7c658850304215c763268ba317362da45c097091b4a1394109844b24a629baa28cded0bce17ac9478b41020e042ca28803f0c6e1c140a9946aa8f32f846028bd109ca51e26b5c8e91ad55c6e3e68b90ad93044c8f85475a99a1e4c67396c893cf223444589e70f9a51d2b87cc0d17f62d8c5d58c1303960ee4b8756b7869a3dec7c088732da65adc04480871c755b26b8b96c8ae3311ec19b83af22155a4e19b844b08f60ebc8318d0113222754b49888cae1f11ec83d56c98f2636acb64970ea29b0d648a656c991d25b22b8bc3df155d5c564448e591eb61f345c6571391d2003ab88cf972c6222bab87d4552e1b5c345e185f716a55c362f996eb8c022d52a92c5e70bd62d04b754c558df25b0c3f0951723e6315431b86352a4a36eaa2acbd715622bcc5978bfb17422d645c5847b066e5152b85cd5b0e615c265d5970792262e02b82cb6b176e018c5cc570388f60e32b80d44716aa2e1c8738bb0adff171c1b356fd96aa0ee45ce429d8f220a72b7dce71021a0f849e880f6a37f46fc6f656f998262e546068b7d2ce22eaab7bc2c108594aee31b92bb0c6153b635586af29d9468e1a9849123455bd6a908e0eade730240318b78ade30ebc1db8b669bd30ebc6f440f982b641cc0888491018e10ac0c480f8addf19ac62c8d0b2ddb08a439956eb964a18dab74c2ef046d36860868da0a0e70d4c82d810d07c2408c3558ab724e935ae8398d6aadcf02141d356e5807e01041d356e3a0b6043450e86ab2dc34adc2f64e559caa22b288cd11911195b7e23d8f431b0630bca618c4514ea072422789b6adb3306ca7096d8adbb238c64356db8f9a4bc2b6bc34311f551a61bc842e851b0d3438382bd2dae51a440d801502b210bc146926eada7056c75d96d30c6d5b666068c0518362df40318baaadaf207415d9468adab46ac11882ef25515b4e29e926eada31be41a682251b215b3e034822d195149a61a6926f24e20df411680eb00dd493639b800d0e65399e154909c8107020c00b91f1249a49a473356cda3720b02b65d67529195b26b2f9256ad8f0d4c1d156c587be3dd2b61c78d10f95aae19b83af2d56561ab60c6b32d7f126446056bd96de0f0c5ce93dd066e47b26b5c89b1ad6227297fc49902b24cb404686b325fe5aee2a280c4ad7315143e44e5d91d2397492b56b78a86206c7bd8ca5011546461a983a523220eaab5ac8af115611b44018f12ab0f0cdc23d83af2b0d4be604681590c6218dc2b28f6f251e1a14217818b25f25ad42a4801d05815ad62a282bd010d5ace1db91ec9faf0cfc7eb487d8df221f2b4cc49b2d315ac611c89eead5f0f74a0d56ad91ea3b72b55c02b23d95aa66e98b5aad3b2194515ca2b10bd5a6e53d8f9aad23004c00b9690ad33238c41388bead27172c1b35691802a007a7f8c3af014a0d9c1068ff0ad1b10d419c8dd315122d2ab3cc2eb10c559d64748d42ab0723645eb55639bb6245c479895d01a20d9c1b583c30431551e2399504a8ab112cac14abb919a2aea73cc8d91cf12456406891482c700640b153d18032558a90ec8c924394f2e24d93d09d4f1aec9e547f183763a9a2dcc7f10b7150ee4669678a7871c14aa3531587c650ea8cfc05f2785406e1ab93149f73515480d4b199052467c37f8fb91a9222f435b8b19062e1f24a588567010a4c743b453ad91da35dc77393aca987234cb3a4e79878a39e248ac8cb12293dae9ca8f6aa5f3056c97c402b807200aa9d8c8d927611b0646a86c0a48f026c9234f0fa4663c3a9c1c8cb2985058e9c181629db71dc476d534791964d1aab1c3572ac504965798124ace30f0cb385681919a5a6aad2c34d2b4953de46694f6a5bb233496e53d1906a4f429f5d1f127d53a9e0468ea6a5bf233496f535f80da4d7a9a9c24326a54bc646692f09c6b1db471a51b3869a46ca42bc6b110ad59ce3b89672a46f01b491b560f8bb2583ab14c3552c5152f61ac94bca87f0074a1f54598dd65162a06d40d02614cce00e9332a6771ab499d49e38672278a6ffc3371bfd57b633395ec9ce30f6473844fd80d213f2ad9c3392b652bc657892c0a7870bcc9e14e198e063862a12c6a328494c4e37e9312a17b097c85e4fab8e0e3eaa716c3f51c594dee37e937aab6f1544adb53d5869e4f5298dc091263548362a8920ca273176489c4faf8dee3eba8fdc4cf23f5017e179805eacff026404d84bea1931fa4864567d88fa2044458567b865612eab36c7f3113538563f08e14acd7))))) (q (q (q (ReplayFast.packedGroup 6 0x33c47b78c36803f1bdc3818701164250bc5238a39003e27dc524864d2db5590e65f8128ac7f39446f4563d99121ebab0ecc591edd582e25392f89abb0c546ae55ad811a021c1ad92f8ab3f328c00a4e7f9cfe22aaab6d1ab085d38f606281290f0e54ac71e8ca30d5e0052aa1c7cb211554be23d8baa9c7b04a406286af1c7954865358b949c7b1e1ca958ae92a421d940098e3d1ab954863c3952b00365482a95c59b0b3e1d7aa90d415293d4be6b66843086270c4c18787609c7b0c5418c8760818b04a465f80c499df0ad43f387c2818b04a472e80c50e061bfca66815b18ce143431b928f012214d497c450d82b638f463340c582521e1c6cf81290f0e14341ac8e5d018a33bc5744f6d9ede18c2678c06b1ed91436094878719e22084a2a875f0c6e14347e74cf19cba0314094878715d206dc0ac8cef0c6e0d6c04384d319e14be634282c1031a4aa285dc5990b2a3862743c2b1085d38f685d8e8699df4af497c4ae9a93e021464c87608ad71e9c64488ac818b04a43c38e5d2d4a53346cf95191cba5a94094878715d21d94677952109a6031431b882302a61d84342830f0ae615ac43047658082010c3b24cef8c5a18c40ac949f09a6010a574d6a51c7a205c7aa8ae902a633baa90ce5d251e04a43c387650ebe208c86e82c102b24af47b7842caa330d64a3b4017802e0054a8755118a22179aa66c7010e06543aa55cb8d066e2e8aa50cbe317a6502e2fd8b649c7b5a947ad90cb002e0054021940b1c79527e3b290dd0ebd51562cc85950ebd50a63b0859d0ec9216631b815b08425154439484ba8522f2a156c8ef1b5904a607c8699286a1a642f585e711de21ec43f8ded16821e343c995350c6e0ab4a50952502521b742d8884b10b24adca4f8872a9431a642f38b410c6e23bc50e96e3256e563c2d886dca8f31bac3d454758f723e22a34c1f725520d640444fd5866e3f52a2ac6fb0dfa022a6aec35b1ab950166d294051791514614f8320a80b55b45ff5343915e362c4455219919a52d2907c47b1f7914564668514a37f2f845e885fb16c5429619982e105d610a275cc8cd1d7141ce4c780a487670cdc1d95071954612e27efc73505e21cc27cec337075e44627adcf2d02b25a9499680869e5b023404796ba9d7708b41c040f981f2388647190a510f531dea0b8bda95372af457f8b3b188d1a5e55a8af71666311a334cc77003d0e2608683e12dce408a07cc0f9286a1a1c1c4952f0cd21a5c54d4b39983627f47298f8a95375234a668f8b14fa29ec7288d0105062ce454d8c0c96733e2c53e8e51141617cca238b6f173a0edc6814a0bac7e2ed24fed643177d1a5e67b83888cd30e24a97948d01f250d434383db19ee19a434b8edd1ce22ce410288810ed627f4ace94cc93fb29f453d87b91a022c7490c8a0a8d2f0f6c769466999ee1686b1e9484871303e4a1a86ab0d0e0e2496389fd2cea23a42d08edd1c4219a43358c592cbe16d469b8793113a550c34b843305d6218c43f8803075a3aeca9c965b11a62dfc7238bd29d77540c00197051771388644f889b1dc634dc0bf86351c4215224fed48d13fa3a3ca48950300064bcc5b58b99247a3e2a747c7931b5527f6a46964529f251547c58a7b1506340448694e50c9a5c022d0c0f9286a1abc35588e92cc623d43c98c590c4e13f499485a1280a17064698002871317044fe80f911d25c4c7f583892a7241c4b2d95392a86234c5da8bf516b22dcc5e3824d086a0f3c86c45c1ae2e03e4a4685c093fb5b2cb6280f90b8336dcb7d8389ae1a5a12166c34d10e64534021815b2da61abc2f28013018e0dd40fbc5c1085d04466068b9516fa3a3c5d540f9a99a39741c481f728ea03e4088834d10e652344fe82cd1d761aac35792b71f393aee08895249ad7219c42e83130665145628a8bc893fb35ac343971114fa39244fe970d17ea2dcc3bb961c9ad71bf437d91bf0086582a62acc0d16fa2f44a708c1317561ddc50f847b2a410e260fb947501f204441a68e5d291a45347bd96b70d0e1aac35794cd1b462f5c5aa8b9d2dfa5a4400f81cb08f6360c15d8a8307124aa24fed70d178d07dea3a80f902223974a4683e711021dac3c681f72db25334a5a9625296a145427289fd17ea30249a18c2d1f2527f6a5a85150be64b6a28acbcb28522db40318b9a83ef0d348a68f7b159e03860708fa282230d34439907307b64f4459c81f72dca1becad691ab01ea51a207cd4cd1cba5234a3a851513fa03e4a2a8d6b28ea3f7c23d8111171e2d9c5c2942b1722090c3bb89e7915a392c70341118bee2d745a98b4b18aa2d7a07cc9fd0a2a3974a46947506a628746d18bdb17ae2f745aa8b6f17862f845c383cf03961ddc225907b08da279c75d815b022203e48c849e797c2112c5758b2715522f644f3821329413aee37d86fd003d368eb868b590bf62f1a4fec51528ea41cc4fe8d6b97b62f745b78b9d17862e1c62ac7772ce127f6a3a8e5d0a2a41cc4fe948d18aa2fd45d08b8b17ee1bacb494c55a8ea397428a907313fa52343268c550d0e5c4453e8a7b1c9234047ad8e592e122e3c5b38b850eee3b4262ad4751cba145483989fd0c9a52346db8ded0bce17ac94784ff168203ec083810b0c6e054c79681d700de04dc2b9856f075a315476e97152e3a5a4c5348b8f16ce4d4c5c24c558f1a) (ReplayFast.packedGroup 6 0x504ea0d959b0d5a237ca0952bb8a22143cb338c6782b24aea42cc7f710c114fe35688592cde14fc633561d8dee1e043af56099eaa310a633d59b0d5a002c0458c67251e0b04b04961d25515bde12880929417282c5fa56e7a56e35a439848b5870a22d200bc1b70366143466e40138026005a523c159148e007495d56e583f20982b6dc24304f95b2e0a3840ead6f1c0c567566384561ce2b25c2e30581504eb60941281070d2c04155e184ae50c2041c1090105577e5dd846f174d478e8f18ba2ab7b2f3c2728c02ab371ab4005959b025220d464b559ba836002c4b1553d97b62e745ec950f8eda53ea58ac6f7162951f681f8b8ea8a32ed42378ba0a837002c7b05367995208a4037535d8dfe1e2c4165309875a506c7e84c5d8fd2317486452ff889a1a5a960cbf50ee62f1a94fd3eb25232f2c944c77917fd498e5fc8bcf182e5a9c272947d182142ce2fc8baea15b409c5b74fa586465142782c5bb14ad38ee5f988d5180938869bc88768a1b143431b4259893609641aa83aa86df2c5c1b78b1296630cbc9b34af194122eda4d6c05f26b9215e6028d5118192156047854325211c8ea528c1f17251ac624d941e817f02fc7d1450d8b2a134c95d44c9844a498a0aecc130dca3012044c7010e060222043ca8916f5008e97f966680171ab40058023118e26b2011c6ad0016008c40c88e71179008e356800b10ae388440c802309921434043815d0df21f8470a887d2d9e3c2439987c31f2a492c3918b30810f023c7ce866726de198c7aa90ad0b6a218417082eb05d2310c714808682bb143426488571c42008c00588190d5a2154333936f1eaa1ac485680910a86057404587c51f4a03a459895bc8a1b132442b8e210046002c40c86ad1e0a3c64578850d09f21ac40db8cdc8a1b206461c85430cce4dbc99d8f550b1e1432358c00b0d5a206478c88570d6238ea7ced2c10c5a18c429e814d1eaa566a782c6f90fc2385481587330f862184598832f14c92156960957310a91ac657883112ae642cc33386631eaa5ada264c8571c42008c00586ad144a2064b4b86b1279e01b43f38cef0b6a218443882eb05d20cc44628e0d09911ac64178543194a1ac26f6d5df081d27d6436840a8b1b4fac3b987750df21f848d88b6c8a1b1f14170886081070f641d2400b90ae3884356800b118e3c14041954080171ab442b800b0107196ca9e400b8d5a215ca1a8e210b1a27d442b8c0b18222f3c35685c30c12008c6f6863926de198c041850d18065a9c3b7800b069a4a7c439400b9752305c60586eb16062b045c984831d6629bca5287b913260cdc7ce8365254a3e4c057800a9bdb215c6f6458d8d5a215ca1a858d069a21cc944866326de1ab442b8e210046020c286929fa526308ca92458d8d5a215ca1a8e212512198c9b786390d5a215c01180830b1a307c28695e114de3f7e696887727d65922286d3092cde1434a8786fb09e23f7a2c6d2890cca5582041c495010514360ad850d253e18dc2c6886105c20bac9544083870a0d4c9e791b9104e20940ac8082abc322344448dd52e36534aa22cb8f2a0a2ee2a00d6cb1729088e37e82230e654fae3b6877317914a2642b86ad1bd94896685806f11460bbc3994ec587c64d52536c49b2d5d215e3568ec5288a29b457888570f02592a42bcec50dfe215c356944514da2bc44149573244a199c7aa94b11dea4faa912d0b3288929b641486ff0d5a03145368c6d27d53b163568ec50dee207c3c08f191b3e598c5744ec58d5a207c78c8ec5011a598c3c492249d8b1ab4b6d881f2dca198c1f78ec50e024a221f7c6ad01221444af0940107dd3b1678c80850cce1ab43b4850f25763b1443956e5adb6207c78c86ad0c5a419485956db903e1ab40628c6d2db55b8e6028b951c362df2944d2890bd55b6ea8893eaacc7023cb3156d38e021c0c04356cd8e520032912c08f0366127495d8637003a1c042699224ad9754145df56bb8dee13c4b37887306b61d92b5bc5b510c15a9e6088c030f9a305ab52c7790ef62db2ae8c2552861515eae88b50a673515c2ed5289a672152495d806b25115a460e484b8ad0b0d347b4845505c610bab31c8c503664aec31b84d31db1578641995e09fdf238c7f7561f903e325a9cec49b273942ee1aa947687df4a44b0f90bb07dd597e1a98628abcb0f0c5a5536b90e213627e7c44b1f391ac6358882f0a8629b431b87051f9d493e0eb818326d5395e94180ef07ce395c1f38c23001a220261bd2c714de29d44c9890d186e104a392d0650f8a419439287c89a5f0e34697940ea30723645f98b73176a37345c54f6d91b22fd272ed5e5177138f6392800c9abb13c4a0e4c3788960d92334c7870cd120b6416924e95c3329c816822f00da13d251cc25707be448c78648dd8f164ef2359c82d0f91057631b862d03020572317c129003e28e435984992d82511431788dd2a32291e0ac84990d66023497c834d0c623db494796f69473007c094878711c631ec5708669903e4dd20c2c18503ad031624b9310803f04a40628e3d0e021c0c37f801f02b206ecad6401fac86007c0948e3d10e2031435583890cd2004c24891828cd31c0c3808668803f590c72e81290f0e38f437f87030e0221c40628687003e056cb058091104607dc51c8a470ece02146ae4a478bca031c1ba88809473)) (q (ReplayFast.packedGroup 6 0x2d3ab9ec8a71c5a4152092cbf3176a04945ac5739914e43941ed8e2d07ce0eb4a178cbf2e7244bc5da8ba11a021bd2b9cd73916ae2d44b9dc68b25b95ce63009653175d5cde1528408ae6b306c3458beeae6741f440b931d0f81022e2368e8a81131c0cb69808901164dd2a17c7871ac650bab97cfb7183550be3c38ce72e5d4a6e1a68873285e18ac832929aae633384758572f8c725cb43c38a4f2492177407494771f455cb6b968787121e5c32021c78720fa1bfc7c08ea9008504965d0833f07725ca496e94f714de162472892171e8a0492b96c787197e243cb95cda317ad5ca689788891be61f2c5fb86ff102e432c3b096e50f8556ee1a688e924ae116444e8d372aae55b60c0956ca4f749ec5d550bf885e10a40d985ee9c5b42fc71695baae4f2edc5e08bbf177637dcb92c8cd177d3ef67de8baa9f333e6460d56fd97ce2fbc3e68beaaa0f2f442728c04a36311ec5cf50a39a8246c4112908b0f0e1bdc654834f2aae20ecb4a90a2a3631e1c6b195070a1e1bdc3c3961d23625bf2b90cafd00dd5c567168fcc9b630c4c6d856fd8dee3e7cb0e563f81220ccaa83c7870dee3aa43b254c18876223a8d8cc87107646c28f0c6a30da9464e8bb8d69011e4cd26f0c3371bc142c68dc9193085533e66c1847b2c7e29f227dd2c709f61a1c2f580fb2162539431c85dd2296032467c9713222b2e843458b9e99f35bf467c91e0a16329bc8588a7489f713ec06485dd0c7244aa73ccc1b17f62d8c5d58b95177e5c4c7d340f381e617742ef856f09ee006c2668fc9022a23e60dc85e681e723e434385e70bd602eca0e80f3099a01ac27b48f990f6231c44083ad2c125c5447c8c1b17f62d8c5d58b95039611eca6084b891f35c844c98a6f131e3384b048881075a21ec463971511f244545fe48f990f6231c13597252a0e46746c18c931d662a7458d8b4f17421f5c32888f91cf15c86b048881075a0324b9294c12e420d9ab92cb85169a18045c55715819226cc4d7899319c24114b8a8d8317015c56b8a9721866e5c7e5cd8b4f2e3b18045d05715819226cc4c983672983112ca605045972e2eb49468c1a89f74b1c27d89b32e26264c5c09045173113ee7c58a7d13264784ab884faa3c34b1c8f08412ae2726bc67089b31ca23e2c7229702a163394448696fc9bc310d48588de0adf75bec5d056fda58e5bf2b84c1f7094d5c160dc9334ae033a7cadd88acadfb5be4b8196fb97022d3c7d38b98accf56f4b339176adf32e2c5d0847b1bd13a1e1ac8e86a2ef45dc2f55667acce5b0604781b91ad2179ab33d335022a177400d867709ed58263c995c991d221eaadec5df283a02ec00d95658bd657fc2f654f3870a0d7c6038c1b1a5a559460c877929e6512c43b559b8dfe205c67793d6aacb0cdc6038c1b13260ebc225836504263a3c5bf54438a1e13daa0dc22d00dd504e28185051861273e4e78bfc8c77477c5f78bfb0c762f829fdc89d1136116c77353b38de62752783c44b1e0d4db602f93b28a9351542a4533b896e12e419394dca1831ad42f34471864e11c4860436194364a9c10687ed1a021b946f98df71d120d8422989d5122e40bc50052bf8c022ff295dc18d0bb94a3e2788afc826f03c41f3936d026d498e199830d062210a291dc5b717e146f669c8dffa46204a269cc3df1bfe0f941f48d389bff46f45f84d39972e2eb419b8b6517c6007c5e084351ba6263c61d8dff01f634e4b2251bd99ce0f7c5d683e9075a21ec5cb833717c62d9406b88c7237a2ff44758c1b0896191488c51bda37a2d928ddcbe30bb6220484894aca2573e2c6c594e4a2231a8cae4507f889611ec72c82d7247629d283bce5105ad3d3e5de89e317251fae37c87eb0e6e08b4112932b0aca01ba6cbc47b257e53ea0cac197032a0e3257ac2a90f5922a65f188a9180d2906ade8bde80270ee45b0400b802641fc00549ab8fce2bd442f46ad845a1cca34ec6392255059e3c291b0802f064c0b390768027002c34e86ad1b2e004c4d588bc80271ab4520800b0d3a3d3c00b8012a00b1984a9a8f19845232a2727d3eb1749365e356800b2d8255947a74cdd8fa61f5448b4c39892a2302576c7a108112a9e1128732948f27546cb838a9483002c34e86ad144b3d3c18f88bc90ab20d445e46ad91ce002a29ac6f72885008e41392008017002c46391ba80171ab4011800b2c3e04a21f7c993014907beaab8e4e80471ab451281ef00460fbc0058aa7105e150c6878c3910aa0544947868522224c921f7d41b07de566cb3381ef093a206478c43efab36506cb338bf900162f7c5128c170c9a008c5de86ad1752345453a91a5121a49445b040dba00a036a0f7c0230d5a50d40f7802314824cec29a808f07dd2906356802303de1444a1a41efa836002c5ef8bf90d5a07bcacd941b2cce2fe40058bdf144a305c3268023177a290466e810b16c2568c68a4a41a836008c5de833f0d5a2fe40058bdf144a305c3268d15087611bc53489a3081604e42864a258d5a28943568c7f28361ab4acd9667002e321229fd3fb15d9008ea0d959b2826290429f8e15004514fe5209413148e209429f8f189483504ca0d959b24c6008c41785431a1e2a9c652815302b6108cb048a40a4c7506c0058bdf2826566c35685e718064aec6058bcf0ede498a523d41b2b361ab40058a472ccd) (q (ReplayFast.packedGroup 6 0x16c4ba4801500821f9c40b86ff0f92022e98c907c80831e2440b88650b62217c3e58f550fc2301c3f19749002a2f4c3f39745175a1bfc15f8761039e1de460d823904a22d14020814b29f60eec52c8a571436340461d808b1bb22f8c99880e71e2e063a15fc8170f12217c3db8f5510ca16c43e587e1180e1f8c60d9749002a2f4c3bc87e72e8a2eb437f801d057e052ca7d83bb14b2295c50d8d01132230ec3b1823901161c5426d84d98a1e1362045c86b1866222c1c58b970866022a3b1d745175a0eec3b184cd0bf22f8c99885e1019203c482257498dfe3a02ba3d74724894c6698c931cae8f231c37f8c19102e1e244d5947b1dce23d2ba2c2570f1245eaba1cbdf0c8a2fb2410c82310420052ba0d0f90be145ee37f917aae7f305c73f8c18a3c30f648114a87a3c233cc351867102262a1ab87c8e70d46230ab6cc1f104c15b0e2db92a4ad5315bc0c686809fcf0834002802106ca05cc7f3538787ae53649c35427937229a23b2d5e10eca095c6138c99036e0e9c2879426ad1b1adc35a80149cdb00dc01c8e6d15bd0c2e455830b115d45b600a86a722d945c6109866f15b2176c06484db22e156962fd8b4eaa4b15bc6cd552196f20f7c5d354eb893a0052a66c89f0cea42327b5c35f086a0d94a66968d2a453aae5b88a8917cd23ae47587e311ea19cc33a865f113a3b9c17582e5283a206c40e80151d561f1c2a3801b003a3dac439839919f95336b548bd89d5723ac3f188f50ce619d432f889d1dce0bac172941d1036205c40e94cd002a1c1c38292b72b621c143838fa322863aac0e8958f03564f0aa66c8eb107e21eaa0ec7c518a6218c26b85b10a8d2bc672889bb0dc62bc29d4d0af26bf22fc2cf88c0a3bb0244253467f9dd217720f7c8e903dd0b9e2ed85dd0ae219fa0f7c459113e0b9c0f7800b0cca007a173c459113a227c2b993a9069a0064173908d00de46cc05e935e85cf01a40c591d283df116444e889f0ae64ea41a691dd05ce3ba403781ef031607cc8e953a9869a116444e889f1992342c3ff81812aae0894ad24289921e061471582891b6d28963518a24a5531deca99529b8ca61f4c444528f877e090c040504b90d60cec19e88fb2096248c4088746a3e3188c2aa8888a24f0f1c16b50cd85c20a5a04ac8d501291d8e3c48762a02722b480992389eb70ce49d44e798b6e2632733c66f11e9292623d83af066e3c1a00ac01529d51fae3f98c4a85bf0f948724111a19a0b7ca66811085bf33dc16f8bfb16c6072c5d583b9183611eca468b43158a2e5473c833707ea1e3444083eb04d6533460687eb1ca254846f48245048e03ec2f586871492304ca70970f1f2e1bac831844708922a0c518890d097a0cac4c0898312e6399c6224a49a2ee5b0a3f5cc0d172a2d8c5d5847b136629f47b88eb1159610cc5f78c1314921faa16fce8f05bd31568bb85de94933bc43578f5a8fd704943f5912705764aa4a0e811522ed1fae2cd952485bf1e4c07941258bce17b435786ab164a47c428981f6822330345b18bab18362df41218125172a0fac0888881133e1dac3c68d1317a230140229462824b523409282df0df235cc924928f0fd50b7e6068c1b18261bac62a4125981a523460296d905be0d348a68f7b024a29240748b39a536177a16fcb7d0ee22eac1218b3913fa1a1c4cf85e718e60b7a092d26f229a04945245433997a50ca73cd48d17562e5419b8e78a99b2d8c65f9433a9c62fea9aac34b26a9348eb4e8d2305d900fe08581072b3e00fa6d8c75f28665332515cdb10626208c51556b18bca06e4a4f5313aa56527c0dc85eca03711b4b5848f986960d3c289941511f13ff61f3813701de475a0c2c3e7069639cc81181ad03093e7e37b8f9f1ff91d96613850f04ae1e1437b94292bc2406c3b283551b8a4c4cb64467d8ade0e04aab85d90cf95ce636a86dd030e0752b94c52b100e1e9a682cd0510ed119e02f818d0e0a119ab6ac05f031a1c1439b84678ade133c233806eaca313c42f0805f0e6d5646595800b168d3dfe2ee85df09e61a023f5cea91efe4af47d184f10fd6438aab9c6af0bcd514e09b8e5718464a0c2b78680a80713dc94dc56f0bb918ae8d69452808732fc3c380430c5633ec5fe4d238b6a01b4199462b808618ac76f8d228c5743941f380431dbe2d92092c34d003203a431585df0bba474c2b7808980d21a02021d0e507ca0f6cb9683e7075a50bc65f90a30f0e010c044812515622bcc5978bf317422dcc5ac8bc717ca11ecb9480450efa29bc5348a751a021ee44b68e5119c22434a018d831a4a1a1c34a85eb01f6418c1c8886b047e3804617933b089e3112092c787214650bc87283db07ca5cb4021808907ce0494526c6ff257904964fb8a4d16ae2d3c0928b5e949b2934714c601173529364fb8a4d164318045e24a4d9d6229ec6808df30c022f324fbcb5b0c022f22092c7cd259102261a692bd28ee1c04092808914f6340444684330c562c846f989f68c575b547144125a57a1c041a69477149a4a6c07496d52ca1022695e834d28ee11ec38088af115a1a1c4019573011203a4b6a96510c55010e87283e507b60f9c1d6942f197e428c3c397390c12049402195912e7b2d443008bae808750bc851878711122c343e5907d0dfe205c93e8042ab23229c7168a751a022434ac8973d20c6) (ReplayFast.packedGroup 6 0x11ec9058c011ca223d43f18a7d113a3ac4459818d17e6200c77386731c8f0b94175941c99ff23a4b3a95c90ed61e4c3c388991b0e0a4467f8ab9171e2bec5f48ba516ee303c109847b13322ee472e8995131e31944d18ac3288a05040a18c3b142f11ec9c28de910fe23f41f5893b142d2666ae4878724b646ec4cc8bf499ff226480897770dc623a4b3a95c90f261e1c6c39297269a2da45d694fd258e2e6467f84351c8e45c45ce54fdab921e4c92d91bb174217ccb5e534dab921e4c94b8787113259d49a68da7237622a4b1d534d866e2264ae487930ed623a423d8de918c603ecbbc925b10fe2dac4758b7929fa29f4724934d0bd95de614895c90f262dc45b988d300063f545b585b723762dbabbbc8e92cea57243c987871b0e2d9c5c08e1d1706496c8dd8b8b0be62e1a808c6e32b921e1c44c82910f261dac474899f1ca231cc53e9011172e2e245c096111d622584bbb8b8aa023266c50d86e311d259d4ae4876b0f261e1c44c8d872ef240445b492c7042646ec6588b9ca023266c4c88a1b11d259d4ae487930f0e22646c392972ef22da45428dbf08664042bbcce5114fa226414895c90f261dac4748e2716e22dfc23d8eb1116620145b98b792eef23ac43f4e27933e31cc689899b14361b8c121931f0426518c28b8cd09b0f2f245c28b6d17362f2c5e9833704260ec4121847b23da361c4cd87cb1322389c44e577597922e145d78b6d1eb62f2abb9cbd917622dbc5ed8f5b170d0a46ae4878711d20a440944aab9dfe19bc5558ad8a37723a48dd8efe99ff2e045b48ba119fe2eb2bb8cbc516ae17ec5ea51e7971216dc5c34fe18b763f82648d1e71922008ca7556d388ea2eca063c0c71f45450e8a196d2992332443548c84a1af435c5c655b797820ce45cb523ba4762f8aa7ec48529f92bc6963899315e23972542cb8117462a145b45525aa4a226a187c31d061e217a4e8c581055225ec4e8807f0d2a56dabb7cd011382223430f8433027210b2bb6cb790f9a2dd2bb5c4f10e6d51a61a794689dc3463c8a88ee10029392e7258a1e8a6b143c29a55f7803a1bf4afb5265a4ca1872aafc4ef00dd0416082955ea7cb0ba419940bba7ca006c05d96012b613a6e37b8e9aaed30ccc4305767904a0052ba5ce512e955d8e0759762aecb3b9c54b576387b20df233ec67d11451f7e51e87de81cb03947d157618ffe1ab26e0cdc11ad51aa635386a8ad672dbc5ce93dd2d6555ee23688bea837506c1bd5469869a0d4499584cf1f45403e37c87e1201d501e9ca90b88d531aa400a41ffa8d207dc0ff957a9e1b095c3c48f0d278e501c891541987ba50626aec7270bc10d6e603835b06be5d7a1adc35f180e224c8a68d7306b635747d1575f8df245346b9902d06b613c47d1575dad7640b236fc83f107a1b7c0d786d49037206c40e8014835b06b40d583aaa3bb023c8ee44df91ee137c6224d87866e36fc6c38c62a66f0d342174c7598ea287a8e0c33f23823f32663c7c30b321f1a490c82b198d0b361a682cd18be4cda166c34d057607dc2148491063e2c94bae8381059a0df22b3c7c30f92159c2a342cd81220d348a688730bda08c44908705059a01b42a38fcaaebb0d340fb80bd1ef645347d15337869a5d741bd837d235610a421781b3266e0052baec34d07b65d7c8d582bd070221cc3828fa32b5e02f4215975d09460052baec08f2eba129abafc429085e5d3c0d98b25002a5d7635a85eaa66f02f40be815f0d56521499b4fd59faa360abadc8bd117e3bccbacc1bb00294b3e22592ceaeaf49bc1ba8b38aeab15bc2ef4e9589223a5295dc0ed257546ee9ca88e90cee495a7dbc63923763edaba9c08f01221292ba8c7b913da26ec65883630bad5d3e21784290366129aba6c3e924615d2e53e8eb0ae931e4c43d57478932125c00a4e8591961a2c74257338cce04a2b8ad3810bba438c935c0e71f45369e6078bad16fe38745e045718dee369c399857124d5570e40884871159433698e87c4a09b1bb4826421b84364334ae156b1982e3064a7b8bbcab2b1c0428794558bce1a849f0c5ed2d62179a9c0d33127c14c663998731045a13cc037517d81e219c42ee456d8dee38c4754856ca01b4034aca4f17a7020052490c2f1046123e6a95949e8adb23e42b6408b8dfe159c98e808a90b71a2c5eb4853978e1a2c5e9484f980e2fcc3458be68f6f48cc55a47b1a82a1da4ab480848d9f24845b0917d17bd15b61a794150bd9063e2b885730bb5022e3d8875e808341243c488170082022c0c787e50b6621820c7cc192e8e0104476808b2e8a2eb460d87890dfe3a0436787cb0fc2301c0c7856d14de34b4a7d877917a5063e3c4917b01161bfc74082510d9e3d5442788170ebe063c9f941cfae2a401c962418f839e09440c746d1829a18d2367c81710c21b4436685b1002a3e7437f97328117216c428808b0d9e0cbc3c488170dfe1f04a2a8f5f0029022e40b86ff0f121d8419888170dfe022c037832f04a21f042b2818fa1f21b5a045c3310f12205c37f806b031e022c3e0418f865e1e2437f876280831e2437f8041065e063c3b1cd9f0029063e40b87890dfe063c3b0456d8c72222215fc7e50b6621720c7c041065e0cc43c48251102e1bfc0c787c110ba1584045418f9eaa214c0e790f90db901063c488172e8e306442f856d10ca)))) (q (q (ReplayFast.packedGroup 6 0x434608683e106a636dc8685259a11a116c62b8ee91135423644f8679211948c603c807b102543461d2813502660c9407681d6a0e7084c85d4fe3866e084c4c690729d230cdc1098fe29cfb112c19b8e90820f041c9ed46d387ce4a0c7fe86d31cf935566aa8364a1770b5c2258f46a033367caa8850f27c13e7e7598a490f6318e48374389803a143c7cf435787c2416c61485110f6206ec1ab887107111ec657c901886af30a4288905b03760e2464c835506ae1ec2842cae9285254ac1d093e6a03350542f28dc4853340645fa401f8f2623bc441801f07d20f9414c5019a1a22ff2767ce8f19ee56f26ffcf231e36383a673c65b0d3236ac673914a986f20843b34ab38f160f7c5594b1dac462d3c1e28b80882711ec5cb429b803e48c41ef82df2e9a1e2c00580f30d32196c8a54299a20658b432d9018846b042c767401f803e0fa46ff401f8016007c09492591b8638b43c5819b00920a641918235075a32f4a46964529f22c7453a890d2472104a14cc0490532002c00f92590252370c3c5819b05360a5c1d68205197a5234a7c8c3716390a66005801f025249646e18e2d258e1e2c0cd9084846b002c00f812924b2370c71692c70f16066c11a8299210b08e465e948d2c8a53e458e8a6f14ea394448696fb210a104a11ac331025249643c5823505021c0c98b88451105370e3c583df21760124559cab31b860ba411a51bd801646f292cc2df025148a64388351869e0d428ddc50f1db1351e0c482ef06f2118a42ac8c11a8e215424c8014a36f10bc0fb82c08fff4e4477487ff24b141fe18d82669ed72064752c6a31179393619b8da3878641fa6c3c2372dd255aa67fccff2bca2d3267fc3c5079e2d9a672c4f90b1e023cb9c4c7d90f648a443f4af18d6a31f2417c82f1062005250bc1130bd126f6b86972a91d31e446d58049053922663458f2286a30d2c1a89415236d0f26295938e83370f244748d3d113223a41e48feb03363394ae487870f2659d4bb9887f269a56f2482cc01171a2edc5ad8bf3180e10d423a88d32c9d23ae5a88601176917065b58b7f0b822dca44cc8e907923fac0cd925b23765c345eb43c9a52e23ac1e4819b2b921e4c3b5967511d22f645e18b6f173a22646ca8be3170e389cb5e48eb833657243c3929717b50f2647595c90f0e23a41e4819b276a2f6a475c3c911d24ed41e481ef03363394ae487932cea2f645b78b9d16aa2ec49ee86e3077a470444c90108793066c67295c90f0e1e4c3b588eb137a46ec5e18b6f17b62e745aa8b872a464f7437183c9008a0cdc48249bd833657243c39675137a599c5ed49bda58e23ac0cd8ce52b921e4c3b586e3137a2f0c5b78b55170e548c9ee83c9008a24124ded5c90f0e59d4b3348eb833657243c396752cce2f6215cc8eb16d90a4623791c0833722642e182911b4657243c9819b16da0a445a983cf17a61e1c5e5967517921b8c67288e924b62ebcb0397751a7a0ae45cd4291ab92066c3c396750f26339447482912b763fac6c342919b2a5dd20cdc19b275a0a444ccc5c31b450a460cd88e91b29066e2e1967511d2066c7f58fb111d2066c7f595c90f0e0a442fd8b5c852357243c988e903363fac14888eb8bf62d2a148cce511d2066c7f582910bf62d32148c5fb1eb62d4492d85f316b1066eb3a95c90ed61e4c3c382911c9a33fc67288e903362ae45c78bff15f62e945bb8c0f2c620cdc272899904261a54b098af11cba10d44d3898f0db6102c61d86e70286285a0cdd6752b921dac3c987870522393467f868719ca23a40cd8b8d29562dd45d1884f180e0ec4121925b08f659c45788bb710fe30044d3843523820fac47a84090dc219d414f933f107e206c0e88ea4833757243c38ce505221e4cb3a84e503362da45c08bad222a496c7ad961283371b8cae48ce50f265bc40cd8b9716ce1a2c23d82431716470492d8b82833757243c996f10dc613943c38ce50ed659d447483371ed62a545898b7f0d261a2c23d886f137a2dcc4d089a924b60e2cb09887f086a066c47596550a0614b44954f6b866e5bc41218e2723da58ea726cbe716e22e7c5f48bf117120cdc121941699cb0a44ae487870f261dacb3a88e910da511444c923b29fa5ddcbbc977b19ca39342db8b9f04863dac6ca91e7282f0edc71391ec9ed739342db8291288a5dc2726cce52b921e1c14894452ef65de4b3a977711321e4c3b58b9d17aa53f491d886d2d6639347138bd7275a479a726cb9d2e965aca672c291288a23a46728d3d23cd3396148944511d23faca2395c92ef259d4bbb879329fa21b4434876b0792084c7b58cb119ca39327b5d5c90f260a44a2294fd11d23faca2383c90f0e5decbbc96752eee226491d886d10d21dac5548b2715d62f542de970d17ae496c5d8887f1ed611d46e688eb132a263c5ee941718ca31cc4d192d10f9e42847f4950490b7216c5ea577b97d216dc5ed5779978a16dc5e1577797ce16dc5ec54fd96e216dc5b7544796aa16dc5ab5445a52e23a4b3a95c90f0e3fac69e95bd237621fc9a6d17707323bfc4398ee325254a5e94b967511d2365443f8cff0d0e17ac2f381270bba177c33b9106a52f23a4ae487872cea4ed4b33517197962fd43008b5ca023511c5f14cff852257243c387930ed659d4474889919fe2e345ba8ba317ce2ffc60382432ce2) (ReplayFast.packedGroup 6 0x11fc45748eb8896470a472c2051aa90d563c58a3920ba0d541a5804915650a264728289197e23aa6e7c6ff1b9d2396144835705122394673c8c71a812396144974d16d623945c18b9919ce2a8458f8ae303362efc73e8e4d176e2f0486cc78319f523961448cbf11c9423699885e29e6b4c6411682252a9923961448bb511ca066c0218bbe9df73e040744ce7851232fc77d8b99176a066c5df863f1766002c5e08ce717620a24a178b830c722a8458f8ae30bba03245244efb976a066c5df863f17660a24a17878719ce2ec431c85dd0bb60d5c8a594ed04be45ecb074ef9899e176a6bfc1f1045d339e2e18ce70d76066cafa4ce785121e1c65e8bb4958f318c4358a1e85132b1c6628288958f3bec1448ac7198b1e3465e4ac785121e34563888107c223aa566d3cd22ed2b1e144878d19f62b1c5668b83198a23bc9c888ea998b350c1444acd83362efc5dc8ac716d62e641218bc117322a8458f8ae31c5a41da563c2890f222b1cb04887b177e231c67d84fb17812b1eb62828892d34d548ea926d09671bec0744289851212cc4b488e3001d25a6259828911c65b746d68c7c89670a242599111176912ce2598b6b0512002c5d98bb70336238c5df863f2e7a3fac6ca8b991cfa2e0a49ed08d26da4952259c8c709662e644728bb51a7a3be47f582890d4656f454385e70b6235a2259c4b3176a23960cd88d9177d12ce1c28289118e3be443f83ad16d62edc5dc819b177e2ebc259939117064b1c6718e2714a6318c3e6846d11ca2eea259c2891df22ee45b588c710fe0eb45db877116a22ebc0228bb904860e1446386a319e6179c94e80fb09fe35a49a985df12d224f4064827d0966048a144c19b177e2ee45e08bb715422c7c5718ac717662b34b92828911de34f47f5800f175e50145c192a316a233fc5b591872c065a045378a7d05ae1f5c759918108fe11f49d3428985125c5c5b54289977e2ed45e0868b2e4a2edc3b89681198a0a244754cc584d62efc5da863f176e2c7c5718b832546338c87b9603078635545378a690fae21b419e833b1326494c4dc8c4106d92b360cd8bc12e4a2edc0cd8bbf17823be45dc84fb16d61dc456644fb83363a3c67b8793163a32f427d4acd97322b1c5d98bb917822edc1218acd0d0e1a2c2f385eb176a13fc07d88ef1a9e21fc51683ad134238b41c84acd97722e641218bc1176e2b3407d85ed09fe353c6398a7f1f152b365dc8b9904862f047168f8b076e528a563cef9176e066c5df8bc117722b345cc8cc516d61dc412194350d0e1aac357869926522ed44658e4317762b1cad384fd26dd33160cd8bbf17823a3c67b8793163a4c8467384fa959b5c5c77c8bb703362efc5dc8bc10dc62dac3b890d9177638fc3e68acd0bb6136c38a8d7f1432338427f8f350bce2ed434388cb1e452b363e686e30c72196c5da88cb159a3a0c53786871c9233142f350d99df2436438285452b4e5ccc9b78fa909fa206ca7690c6a1b3453c98493cd0bd61aac27c4ef99df22d445d885fb175d3be609490d917822ec45d985b7176e5a3c77c8bb90dc62a8458f8ae3033623bc5df8d952b0e2e0ab47cb991fd63a3c47780f6a1b32ebc5d88bb7177217ec5a8819b177e238c67d887f0f260eb41f383e116d62e0c67192c721b1580eb018c329e3b0834b47919a9c8f002c3f1881911ea19d477386731c8e533262ec6f918ba3c7485c57138b120bfc48f56fba4920e02b74ce2b20b6094c87c529ba5b24a6c6ed8abb244622b2b6fc8112d7d311e90e8e35188d5afe23e88acad670cf40688368ad1f21a4436809ea6434c8467d8bc0a6435c940cd9320aceb259c1255667887a1c5c38a820d09bd595638087032b5d5916b22806ea26344c47325653867e23ec47b892309025cdab27c9931ba5591611180e2a7ff06e49ff41498292031ab1dc5dd21c6038ab11c8cb2dbd31060128c40a6770f3c99d55ad870a5c4a07bc35701ed41de1d79076a9f32214a7c4d2f866e34ba28ac8a70a2943167e190c4ab43232cb2953099f865682713c77d1c4d273e4e78c189bc30ebc6f052cf878a4b3a8f0c6eb2e51447e469911e983f4c2460f4da186aa36827d1c1552b59080e1a782029d2b0d2cbb14e4186a63a52414c34b23c1057e4148e4081d303a47d1414f829e3e8a0a4c1491f4505560aa8fa281bf037c7d140e381c63e8a0adc15b1f45030e0618fa2817b02f47d140a7814e3e8a00dc01b02bd006600c815e822b006408a561396aa2d5c8e18b62a7e30d2c8f0810d1c56126c9f885eaac0f012414a55e5aa6e35caa97d52f183557262098b809f8b3f142f355c5ad1a56eeb5f8014aad72fec0e58b62a2db454424e916caa9b19c4b8a552b88de4ec2101c2250405239647288c1117e20c43544ea99d525a3aa7ec3e51ee95196a328bdaa9f34b14afa40e79f46039c2ee4dcf9b9e453c7d148eb91d62eba57ccaf9073e3e8a0a8c1511f45511610f95c4a82f176475d936e8b9321a444485c90e294f4643883a703fa49d2082c10524e903de08683e11b6e4f440c280f6a82b1a8482d53db8d46179a9c8cdb70da71b4c6ca538f81de55329a6c10d22ed3a1631f8e84a62f0cdc37183b10ee24182870c24307621dc48705297930a39d273ec3b71cf941de83b920aa0e70edc19b9072a3a347441b64c418c3e18740b484c51881)) (q (ReplayFast.packedGroup 6 0x23e2523c88503465a9c3c389050cd2291c44088c70536010c1f54a47910a068cb53890511de5b643ad8f990cd2483c4638fbd0f0e5d34440976d07ce50bc568923d05123ac445796fd0d0e46ec2f3951902b61432482c88503463504b5348f9808650ba3adc88503465a9c3c387cb0016238cb7e885d0eb65b6442a8289120a50bc7f78d9311f24db242ac8e310aa1644bad48f9875a2214334952b1f791d6e4429737034722143348fbd2af65b640d18f99103e26dc3ad846f2af65b6444281a31f32207c4db875b087619a47de833f00165bf446b83bb11f226cc4d88e511a5a34044d294fb161a102c3b58613148d23e6b6c89b70eb6235c1dd88f90ed621dc52b8c3b245a382a4dbc8e71de61aa445e48f991ce1f2c42f885d064616c47e0975b0eb505c622788d719422cb45418171136d068e334920f110a3ef41dd88d703460e5447c41a3834629f469688f9ac1e235c44286691f7a53ec3b583bb0ef218148bc936d2eda041c01f88f899fb0cac25e41a38cd2483c4428fbd11ae360c692957b2db20eec3a98cfd2e2a1a5455181a32dfa34bca17960f0bf21814b4794bb26d933f633488851f7a235c6c1868705ee33f4b074dc5a9765bf267ed57b2db233f4a88801499fb18149b686a523491d6e5dd87cd176d1d4e3eb87d3180119a63a9960f0f9622149a9875b1f325c3cb6c8669142f17fcb53475b942e143c7e193532e56044c1d582572eda37143ad960f2e4e0d5c67e936d0c025b62b93cfc302260e941d688a7110a5a9c8bc8a591a0218149b68829285e112c23a8fa32e4d5cae9a98a170a1e3f0cb0788852e551d6e9a98a170a1e3f0cb0788850eb65cae85e83ab2e5604343c3875d8eba4db23adc1130eb6232c67e96d88eb7285c2878fc326a6044c1d5875b2ee6267467e942f2db2241450e8288aee7285c2878fc326a6044c1d582572eda0e941d6960f110a5a9c8bc8a5719c222bc34390c6a6a7285c2889353002a06ec8635353942e11b444282f704be126c2488f992ee65dd4442878926a61e1cb535353910a4e9cbb688cd0ea6583c8bc8a5914ae298c1ca8d0119c224349a98d25110e15748389714aeeb5cac2f55773942e221424d8f99119a124412f846d0a1e3f0cb0786870bca0e9c1d697752db232fcb5388af14fa34b443b91790c0a1dacbb95775ac1e22142ff96a7133a0a24482942e874338649e683a10e021da2bb8c6a10d4a0052ba5ce1923764f34ba557638f12095c3b34a178ea63864b0788850bda04349e6936d23761e1c3aec6052d4d1d4e3ae850f1f861d4a3aec8212ee25b643528a168ea7221440f8f992ec65a9c46488210226200cb0787530eba0e9c1d583ad08da328453e8d2d10ee45e430297738ef223e45ba5771910a5d8cabd96a6aec72084089899d285e33f4b6c890505120d4c24983ab0eba17b2ba5c76704be5d02b9ec821010a1d9ab9bccbf2d4d4a269f59288aaf717fcb0749058d7655ec44297372dfa5db419c8441274e236431f8d550426336c53789932e7a24141af94c6920b22149d3835f07ea39744278cfb12095cf6abd976d0672110444293a711b25cdcb7e863f1aaa084c3c3960f109e547ab9bd57b06be1aec442800b15a157d65ff87cd18114ef69de84faaaf7583c747951f8c024db2a63cd41118e4e7647180028cd31e1c471939d103e587c684885d093a16443344ad1adb2531c7cc484f90ea2ccc55a8af7110a3b745688fbd109e1e4c1f48dad2e6e238c09497771f32561c487942e95a322141f097372d1e04a4b7e86452a3e2b44a698cf72be9547e1f0974a95a322147cc9421119a43ec73f484faeda22145ff8fbd04862214b538bff022e2ccc55a8af71802213c4c8951f075a0fa41f08ad107ce534cbb69405285e52ac53b83672432292c10380c91f32002cb7e9777205e33742ef85dd02ca15bc88393db0d01547e42788852d4e2ffc600973702525ddc52583352a3e5cf467b94aaaa3f5cdc0868e8f1b6e49d4739813303065534760484f910a5a9ca8f8a7b144e2214b538bff18025cdc094957b055a36b446388e31f32213c791557b97fe2214b538c01280a381cbb1551f944e266c5ff8edd022e0fa41f08ad107ce5014a8f942f1006508490588e32af55cf644296a72e7a5d8e7cc974b91c621fab9ec8852d4e48643b58880ae6f4394442887f1102231c47188ef0ed61e4c7cc94b51b6e04dc0019733a1a20a22b95c50f2e531444089959f27995c962fd968ea7670d049d948f9a6da221447c8dab2d4d23e69b681072c1e143c28887cb0bd617e42ff968f17e61a9441080152b3e0cbc071885f0d921772083c5ed0bce042c08388f8807f143c288803eae374f1c2878fc2adb35b645f95715adba30043ec8a9aadbb1f543e68696adb31f345fb568f97ba1f345ec560f979a1f345e453a7a74e583c5be83d1076e0f0cb538fbd2bea2e52b07d76d274e0f441db83c32d4e3ef4a1795f59b6e553209bc0ef1fd604dc47791d6aa9b36544778184a74f4e9cbb683cf26d950beb8d8b8ca74f2df41e78b62a6db2d7c3e68b5a91871aa4461430f962a0c3cb6c5355a6aa06c400c5355abf206c400d5353962a2c32994c0af20d9359e2879530951f359c4078a8e9ccf23b47335321876a0cdc24652a3901e336279ec337076a114c79e8d04a29711ec8934ab38d2a) (q (ReplayFast.packedGroup 6 0x176c8c985dca2273684b7450c7866e11ec8858c32a0e31bfcaa8501b8c96245a63acbab181a2df43718c751c3922ee18f88ba9f2f513427c4f41917a48043544f1b8b625ce26f1c4cd2059371612182909a5f10ccba74adda262323a49fc6ff14390bf61a58427144e29ec703901b1595075e5d18ba70dbe2d3c03b8add1a5e0bf40eb971d173524966ce884194f6289c6ff41d796d2075c4668bad19f632fc477871319e61a8c94e85e709f2513477881ab10825c3a0ebccbf174a23bc1d686e5169e2b7c54e8b1b110a2e6c0228dc51b3a24fc5138a7b1bfe2eb4005871319e61a8c5cf8289253a49ec07d85e703ae4b1427c962b0bbe29c4a2684e3019228d4492819102464784a6e4dc584820c9c13e896b1b3b286c68087151112136c73d42fd9a5e0eb456e86df169e2b7c54e8b1b174e2e8c03b826b0f260f945c082fd15eb32f45d042fd88961b9446c81cb050e30cc5378a7114ea1ee44c991ad146a243438a9189041a3dc473a84bf1302260c17e897311e6599c2628de315e934be36f8b4f173621fc477971c95bb2e8c36f8b4f17361dbc5d28cbf2e39242653787b913261c6c484836c8dbf34bc5d18ba70dca045c03b8b9b1b3a0fa41f38b6915ba1df46e691af0896580c1448a6f118e236446688911a822e84a68887b0c7226dc63d86df2ecd36766978b9b174601dc8728ba50ede21fc4638e8f27222da4b018b809a5f0f847f590e51102238c47787931b6e04dc6978feb118e43449794d2f87c222043b58feb118e01dc6198a6f1c9234bc6008bff180e456c7074d2f9fd6231c1f088810ed6580c86885c0942f1a8c67992810bcd1d4e25f832310c501de03b960e873311fc7a04211889e194468241a38d4a431a0c1d331250501de0d1888503065a9c46b9289142e3e642fc968f00ee32dca7d83991f7901de44281832d4e17e4b47860526da17fcb6c8a171f32235c6ce8a571a5a0844670807100ee11fc89388af285e1a546e242118eb622140c196a711ae285c7cc8a5719c25b7c0d192891dba297c63992a32b72296468087532e2a0134227888d0c961944b7e96d90f3e1a64b88905b0421285e50b96d9196b1a8c473915d0bcd285e4428183142d2c36439884f8ade4a4a3aec74906121d12334c47f20e113461ec91c6873322140c196a703460f4c1e3936d285e416c5868c22842322143ae8183910a1344b7e81831f7a0e649b683b9042250bc22583370cd216dcb478f1b18fa32d44718f988cd322147de942f066e112c9b681a31dba0ecc4dd968f14de3c6c75988c718f9084644281831f7a0e649b683b909a25bf43ad8cf72eda19a478d884f10da08442278cb51f321c4c1448e1d08de04fc8894cb5910a3ef4466920f22162232427c88503060e643348f1b1f7a1d6cbb6824326da0ee40d18edd1a5e213c22781c7196a1c4c7cc88cd241e3d26950888c9e37068c767c6391ce317742ed919322ee5c142f3421187324db4bb680450346501444281831f7a0ee426896fd0eb63b7443685bd0b7e08447cc8713051211bc68e93b109fe4f6cb6c4211910a3ef43ad976d0486068c3a9921923da1f344cf8aff1676344c108827a9a5f22140c18fbd0eb65db4121839926da0ee426896fd03463b743a9884f18021f6465a87131f322334031920f1022203c54d869501fe528c6c14cb58512577c8e0484f83465014bb6888503063ef426896fd0eb63b746ce87cd15ee2ccc90c8f990e260a248f18e1d08760cfc68e8e511e36405a389c8e318f62bc4ae2466987325c949b64399873250bc67b8d95272223bc334968e87331d6c0d1884f0ede22140c18fbd1dba0e6426d84e50e265a3c53b8ecf0bbe2654bb680c91a2632d428b90e08733112c3ad81a3109e1dbc44281831f7a3b7436d82131d1e5db20c1c1a303064d341cc4b0da2ea30a21ccc18303464db430096d911de291c949917710fe0e644394a4780d616cc2b791a683af179c2668ce48307291c747905b07c204346db8135026606bc0c181d715a323bc43f4a47948e068c9b695bd2e49291e69e8cf711de36dcb6c81852a3d13460d187cb001604a469796d909a2291c58681a31d9e221456897332b79364e1f083db2b7934464408d6307c256f2523c1a3025213442ed936f05921f2c6978d112db222140058f99119a1d6c6ce8753241e291c7cb8acb115a29bc57f8b3b1022530a268c7cb034604a469796d9110a002c7cc88cd0eb634440508d9d0ea6003444083ad09a23ef49078a47159622b44d98aff1676204495a962289a3068c09487cb001a22048bb8d2f110a002cb8b8d6307320e745688289143a134494993cd19e208042144d2fac6e32f2688ca7d148e068cb6c8d11269a547a688c1a3025229f452396d914f634042ed8639122650bc586ce712a3d291e0d181290016291c00f80f2948f22140058f99241e3ef47248e510eb6068c76e976d274e090c98f8ccb072103ce3c98cf71d1e03ca482c7d51e462b2c8cb8e0e91f3192c7a4475b834657d2334c5f32db10ece19b8d110765068e44281a32d4e1e1c3ad881f1f3219a44658cbd2db119a644286691f7a1d6c40f8f991006068cb53847b115a23e4a17844b247a32acbb6974d26d923e644281a300865a9a3adc88503465a9c3348fbd0eb63e6448288c711de5b6452396fd0c7e3ac453d8d011226) (ReplayFast.packedGroup 6 0x89c1a5837f1ef603a2082c00b020a0e0cb6284b08707002c824865b020a002c546950084d310ec682410580162eb48048c0f04d2041460d865f0cca3164335907926f6342ca688129045a08a443886fb18322e5c5bf9651066e5574a81846d02b646e2134c00b24c23dd42584105a012002c1c186fd020a12c4094936f0cc6196c44982290662012414b826901220c742da8858820b002c8048c0f020a306446b868510ee1dcc5e9468594b21a14a9a936f24991a166808639110a002c1c1888d08664f5460c887100da01a4a2f8685291e08b4a0b87388707002c804946b183240145cb96cf070551ae00584b11e3204a2a2fc00b28d5401600588852012112ca2f8be302523064a2585f517fa19840059009181e2eb48028ca916fe08143ba8eeca8bf002c8048c0f175a199c32d8f19195252345e984b116fe081460c87771dd940260058bad020a18e437b94811832517c5fe947b0f02534460d9009172e17d419b844b17c6199c4728ca8a8bf002c32d8be32902517c60c5481801612c437b87911e3246f2804c00b183252045fe86f70f025b3c9b79008a9031bdca9a8661045a5b32a35c65b17c6517e0058906a7ab1f2c4444f19a6de199c78c524d801652027bac79124c1342e83c8d0b0e710e0ea9a936f28bd04160058105172e0dc41d683831eea30621c1c00b020a57a21b8c4b116fe0f2c60c4105875a002ca3593d5070608b41158c5909622dfc60c83bf07aa532ca799669175a2d9402f83710ade1cc437b8104870751041c1805f249951ae005946b183253f4258546b8316002c43a9673044a08b4115806f16fe15cc2b783d529962d94a358730ace7062c1d6967306f621c4b66cd5b249959ce005805f249a1bec37e80e12cd70f4c5b25669875a002ca79926f00be4d2ca20924ca9e70eb41be8383069608ac5d683bf16fd41e6005865f0cca2ff45f194f30dee03e483c5651801651eaa79d6cd29a3002c3328be30cbe2ff4b7784b120f1532e3c09260a94344fc063546b8df603828ccc7fd2331502e3749393868a26329a6d72f111a306a368c18d03121b442a280c6a57f04341d5825f0346005294cc0e30bbd48ee00e87072ca124163e98904a3a30bbc0c4806ea2eb20743e182af28d544c6b39881108fa4a6279cc7d729a2139a6c5cd8b2615052697d81489db7084c1e1844b1d66580c6aa8a6f0fb20cf419d899323a2494a74ed757059922a62ee85db01da1fbc9c9451781de3462258cdb7096222a476d8be30da6145c739c357269a39cc82d8afd1d391b4e0cd948c8a2f59a46db88a91db62f8c36984b12a06145c6db88a91db62f8c3698b9717a63ce437b83892aa13ede06481af025d3ce62258885175a301ca79878714de293c6fb90711829145e6db88a91db62f8c3698b9716fe2eb45e98c0f0eee3ce460382130dc6145a79cc4b11b6e22a476d8be30da62dfc6078243172e0ec479c86391f6e44262ed85dd21c3049c8bb4f39866e3f3c75980c914de177c7288f389db72f4c25894ca91532f4c5b284b1257d1b6e2f385ed037245d2258cb7f17a6066c4778c1b115232fc60787770db634f45d6939104862d9402283bd198a21fc8be8c070dc628648cb84ff221244c47498d1d06ea18e45138a2d05120b34680897100ee09f46ce84b1112128662d9966a8db72dfc5cb88a9197a1e3460382130336306c65f8c0f11de2f4c43f83ad0db62d94ade804509b63b6c668824314462eb46758ad5148e0a249498a1c8db722a465f8c0f197a1e3460386e316fe084c5e987770336306c4778feb175a145e22593170db625ac51390e10a2e3a4a454c8ef1a82502c5cb81292476303c4778b7f198a301c45494a104261b8c6688a191fd657d6afa8baca8172f8c4778bd31b2a502ab47c0e30bb9254e4a981ccacd719b48d356698336306ab28c7c30f8e16642a356238852124cb07c491002957d619b898c9e733ce48bb55df81d20df2addc8710e061c0407496b6824b13fc092484f8bba213c2ef557b8272031aaa7d54f223d046608c940eaa3f1c0438180e8a9bb493c071812ea9a330b444442fd87b61dc417e530786a63dec983428da74e0a342368d612a4d2cde57d8b3715722e94b189072a60f28748a7952702b6390431a91c9002a4c1c765535d8bce17b4352944c87131e0c1c44ff98f063fe27cec78b0dfe4d7440b8d9f29da3e7400a54bb902e1f0a809c4e10e310c9e1e1832708fa2034809516b9566247c911916aa85f30748584d199aba08b468c85df06fa13c49244d5d86fe35741c153db81ba0014b3553a7acd20a3429e87e50cc618d412d815a9abb21c4b28924888c311843fecee908be1ff2230cd5d1a1603c423085e10e5e13c4b7d4d5d9aba176a259c6fd0965357627996828ffb19e47748d0b045a1ff41c088712ed649223fecee9045a19e468585d91ab919f63ff834d0ffa3ba43328895045a19f41c08d5d8e6e4dec25947fd869a357c68587fd01e23da46ae8872a6db293ca9b5353917a22fc24b968c99031a1c64052a18d5256ea907d20f17262d343028b84a41f0fac872920f170e4a065a685fb1709483e5c08b672de20fac5c782432b7a45dc440887f01f6212447788e3001a2e2c5cb95c917124806a518eb0a38f2cf464a95b0a32f179c2f686a522eb4cd4a2684f70bbd457693782cca263))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x484c0f69117140a269460c93d51752275424286eca7ab445c5028c19003e3404220888d1cb615744c8833906d6009406b870b02ea0b4490981ed1d5a0eb423a83c32c662dec3b28c0aa1df340472d89a50672275423a86ed8f423992168c9911bbe34045028339134a44b488b8475183107b64c8833908820dac680888d02ea18e472d80c91d5a281400f89a50b9602bc37682d1225a103c0ce8613028e251c49881ec8ddb02bc2e581750c7215740648025120224cc0f6c0dd079a43ba06bc991067211041b58d01111a05d40128ead01ae172c05781ed024203720f6cd010882223472d855d222e007c4d28339125a24cc4a18901233a0b448968c07081e1224309814681af264419c844106d6340444681751cb615740128ead140a007c4ea80d7079a03345818c03157e4fda06bc33913aa340472d80770f2e2644220836b111a05d42ae80251d5a445c502801f134a0d7c06b8c0315ee301c909957f05a244b47e89745081e2ffc05586ef0dda23f447f8949126625ec0f6919ba386037206bcd01088222340ba8e5b0aba009400f89a5067246748cd890112362524499897b27b6542432280d6890f1aec50040d79a024b5c220888d1cb6269419c85cb01a227540a3819d01ad07b6243848903da5b2a06bce65293a035c0f650099a021104446864b1cb6157400f89a5067240249ea53fda2a639929eac1e313a9323e00f8d010882396c446864b19ba157400f89a508820ce4647900913a9323e37987d5191d4ef646b8b02a6f72f643228be6a22f445c4128eab26f622ec679537ba6c63aaa930c60516ad493603b889098632c0c5608c30a37b235c5f651179d56239c7524c4d8df23132755ca05110a55047554c8f934a413c3d08c8ea013184c81781df2b653aae0058d01088222345028fc7078e002c6808441111a264419c83670192221488b863a991f3fa42074a059a023aac4898c8f140a34042208eab112201dc80488c72222220c5f98b1910f63b845fa879317424c5c5b94eab867211044c888832012231c31c85dd1d5621fa804cc8f140a340472d8077134a220c220888d0c7232e20f1c2db27fa078a65cc8e3103222fc2368e65053e1c942ed4c8f997200c46808441110a12c4647918b2699323e25888c72e91220e65c80311a02110464784b117e22f8c8e188c70f2634e44414c8f997228144d28d0108822214888863b1122323c3e58077118e362440c88bf08da06ec732829f0f861f143828597002a151c2b093aa997300c400584b119721e2c8de8031001612c465c878b020a264422083391e5d32e65028031020a0fd4094961b0bb528164c88d010882221419c878d10f6220446383ad1cb6223465c83670f9618e410280c90e661bdc2ee812911de18ea46ac20514ed035e03c8146806326946808339119a324c23a8e590f963994a4e829f01ae1c2c03b8031218628145ed81290dc623545ea4a058672340472c8c930f96269423a8e65053e035c3858077119a00c44c88a89293a05ac2ae912d114e007c1af83f5140a18248048a9514021aec2e050099a020ce472c8639132211043c98f2f91021774755c3ad1e5d28166808e5919261f2c4d284751cca0a7c06b870b00ee430ca4e8a050e16264419c835f07ea3aac8048e5c940b23341fa8793114e4ef2018c9911a02110419c85c30062374c8e18a050252430e37f94ba940b26446808441110a3aac5f282ad2c25035e6808e59134a11d4a4e816b192615743e58339119a44b400f89910882221406b8ccd19720d9c48d820514761f6c3cb8077211628142e185cb025258cca324a059a02324c19c89a508ea23348968e590aba007ca4e816b1322035c666891b14761f6c65c8e650f42257c0ef821904d6017450290799a0239644d28475293a05ac649855d119a0ce400389d50d76184c32b40d7875a0f0c06b8ed316e9035e1d68aae803f340406b8b3f003e2d1cac8911121862cba00fc01f164e035c59f8099132234044668c931cb21f2c31c9079162617740648de12e2e2c6a83cc475119a01d4039807100a20264026804f08822a241e18b3319720814807908b153641ec7fd5049968e444459750098dc6235630989d48f633e5427b435591aa336a06bc01f164e2644680844106720f1c6ea87b106cd007e00f8b3f0bf22c8a00fc01f165e17cc591401f9a02007c8888e59168d007e4c8864d0c8a2cbc5959009167e007c06b8b0f06aa3314599435593220ab45448b12803f170c094807500e601c40288099009a013c220833906ce0dac1d69049161e424434b82131626007c3c583552c4e2c6c4638de0a093110419c8dd286ab1bfc1aa50098c8a2cac3268b2f1322110419c85fd161e40242e59078a013402419c84410c8a17f45878b2b0c9a2cbc4c8904901a241e61b383b5151a2c6a824c33913aa3404ac888c91cb601cc038804d134a41244a38977028e07b4ad9504986722754027899112ba377c0f1c70f03c5402668086452b22232472d807300e201344d2899108820ce41e5847506ce3994a4e80d10b96051c4ea894912f207b2802c64b1a091a0e03680690d0527961a58e2b13ca408a7bacdf11111342e3929298820b002c2588793020a46f262cd36f0c5246e4342cb250bd519ae0058aaf0961041600581050cd612c432d80f28cd7002cb8b84b08707) (ReplayFast.packedGroup 6 0x1d40268e311536066c5a196dd1a82066c5a188c70086402458b46ad809e01d40288073009a01c41788a9b0d5a2c5c8248b3f1d1a2d0c6a590531665352e1e582130ef64aa46a590b4a0a7422c8248b3f1646181458785f90bfe2c9c0b58b2e9d1b1ab458b9049167e027e1e5804f00ea0144039804d00e20bc48ab869704261dec4da90b512d6027c92d88db165d027e027807500a201cc026807115361b9450d871909b6264458f8339013e0da47468b26a0934124828c19b1685412617886ad162e013c03a805100e601340388a9b1cee402280dc3ad21c9402622583c3072e3df646c88cd20910e5e1cb967e9cef01d4039807100a201343e596dd0dee1e0c39946ad8d5a2cfc73b8ecb833632fc5a188d9165d39de3568b3f0336396e0218b428ed32cfc1f390e48d5b1da41d686ad06fd1da63b486ad964617e430286ac9bdb2c3c6f0c60516451da63b48d3991ae2d0c46d8a3ba75a2cba3b4ccd5070212d62198d332cfd0bc651d84b505e22cfc1e8876916661f848458205136a33563bf8b22936b335443b476981360bc459f83d1012e1dec3b48a3b096a34e403042f194762d0c1788043096b2d0c46b88d9167e32fc59742f185e212d48058b32896b2c5c40b8a3b16861da48bd82391bc2112c68989b5013602641e1967f096a231c466846d117e2d1a6f5c3cb119246126f0c2130136025c13c877d16450bc637f826b14ca378411b82f12975378e3f090c29bc309ac532876910fa1cbc8614cd599aa42d251dca3b16661bfc3b487e90e623784bb094691c613786135876914762ccc37f87e921922994a5d4a3b8ed209ac0cd8b3f0ef628ec46383d10ed2026c04b88771a73297c689827d191f08e48bd4a3b8dfe205c3f189ab8f86217c4d5830d066527368768b2e8ed31da43c383d1167d1da63b48787167d271e1728ee690af026c04c846f09691da642b8a5f1a261da24abce2b161d215e027805100e201cc03a804d0f021a5c8c288c7164617e42ff8b27165e2c647338b4711922d0a3b4c7810ed609ac04d809706de09f411c8c5f24921bb637f850f0ed2179c9ff85ec8d5b2c9c0778b0e8cd7378c99946579836538442b45cba6c2031a2d2c6f90d5913ae06b83cb22c112c607485dc890f2ff4082905086e3428411e8d4f0b0e13aa1adcbe3020a2732168c2b5085d07b60f6864b0c92246a0f6c88d1112113c3eb891a820b04148c584b0820b041425887931a722202082c4b10f2636ac16881ed172e0d6c082905286b712c45b29717175a0cdc0cd8c1b08960f145fe81cb03da3054369826b15922c2c5a38bf12e5e121c1b8934d1e9235540698a7314ea11dc23c890d097e37ac2ef832b0792136c4c08983123e31142d287d312ad07b625886d30336306c3c98bfd04d62b2458581ed17e25cbc2e58b6505a20dc40e58b97019a0f14b8b844b12263d245d68a6914ea38b423b8337121a355425f8deb06560d6c4c08985041a2afc81795f48b973a3c258448781920dc60cd972f09621b4c60d82d1172e5c5c7e78bac85a333dc25841ed89621b4c5fe81050bba03240f68bc12b4e14f42a282d116ca072c2438371172d121e25897171bc22eb21b8c3e50cd50b460cd8e572bda038c2328f5500de0cc47be41ed896207b47478b6483db041498385dd175a12c41dc811701920414369819b18362ff467b914d172e3074a93844b0c6a41142a289912aa226c49568eca83c72624195419d89a620ec2668e7682d7356c3fb95ea81af28141af8885222e05ac60c819d2b6a1aec4c8844106720dc41b380d716fe081c83a93591616009c00f8d012896396c446855d02ea24049098a03191e121c32b86f12ac5067688b8a0502d630641af826b03da0674a2595e905a106760f6826b222e28140b58c1901ae009c00f89a51a021104442833917fa51fc1aa8e5b111a0b6c2ae890103c625244ea85cb033a00140ef8dec879b271c5b241eda22e2814a25911702d6281460c89911a0211041af888d2bd242020b5c6ed02d634042208a05222e512c446899106be3a9c7e8800703da0f32376c16b1a0211045029117289622344c8826b0dda0f1c84046ed9a02281488b944b1cb61104446855d01ae009c00f833903c6275423a85cb9a02110444680d7134a3994a4e81df0c2606720b5cd01140a445ca258e5b088222342ae80d705b6009c00f89a506722c0c23a8e65293a077c0b5891b1202376c51d8a030b962754309906b033a09ac83c45cb85b61c3c3d087da890f035c0138d011cb61104446855d05b6007c6ed9117140a221419c835f191e2754ada906b090d067606b8d011cb60b6c220888d0aba007c013891b12f6245c4ae89011292269419c82191bee542405b814700f206749fe43cda1020b4619c801f01ae009c6808441111a396c2ae81e313aa0b6c35d899106ce172c50082d122362baa0f6c0d71a02232472d82db088222342ae8027003e26944c8833926b211d41e5949d06ce420490990ef0b9607b2168c0d71a02396c16d8441111a1574013801f2012406a06bd117140a512c06b41ed8c26280206bc991067211041b580251d5a007c4d28d011cb622342ae817501ae1c2c0f682d11202484c4a489330dda0f344ea87a10812103c0ce80ab2336051a376c01f1a0211044468e5b0aba264419c836b004a035c385817505a2)) (q (ReplayFast.packedGroup 6 0x414404b8b13003e2cfc02683e5162e0f7c58d833707d22c3c1d6803d089608bc4d989b1132634041b38dd301922c9c2ee86391119013600f8b3f012e2abc589403d803e2cfc828801f1efa2cfa00fc01f1686235c026401f809a236c597801f11a22d1a00fcb23007a2c6c04e93ad0ed22c5c58f84350bf2215c00f8b26809f1c0c94c404d964609d402690ed165e2c8c060803d1636013c23d846f168e2c7c35180c5286d013e01e8b1b013a025c589809b013212f44d989af1ca2338402780fb1c0a0e3458b8335013d013e67985eb1ac22d1a026cb2300ea01cc0388051009a013c7fd877307aa43b4597803d163611ec2378b470ed22c7a3ffc7fd0bc213cc27891c52df51da647389b71de6209495046ad8966178225ac4b30e690f5601e8b1b013a53ec6949686872f053c037436fa7ae03b49c0403d807a37b200fc339136626c44c9801f06ce2d0c0648ad8807b273404e8097162604340d1905b0d0e1a8c3508b47002a2344b57846d007a5a1a13ac605161d07d612990f929d1027604e89cc826f18e42b98e971659027e07792af044e4f5a04ec3ad012e2c4c1e983bb078e2c3c58d9113162d025e09b8b3f07a209d40388073009e01d40268051013e3fec09b8b3f0eea026c04b8099013a2d0c4648cb714be298c689890d04fa08e41218b1b03ea200c4028b3b2cfe12f41178433087611b458b8b1f06963a2c78983ab2bf20bc638292bc83eb01c4039804f00ea0134028809f1ff6026c04b8137167e1dd413a809d168632dc52f8d1304fa090c58d88c91cc61a1c82d8b0f026e26d204ec09d162e07d451d42798eea21da0fac27500e201cc0278075009a014404f8ffb026e2cfc3ba88cf12de09d409b8b3f119e027458b807100e6013c03a804d00a2027c7fd8775096a01c4039804f00ea0134028809f1ff6026c04b8137167e1dd413e824316360d2c85a820506f60f64b45409d80e201cc0278075009a014404f8ffb026e2cfc3ba826b013202741af827914be29845318d131426243485a836f03ea08143f98b1b05e2231c4768b2f2cfe10cc45186390d8a180c343905b161d0bc613a8137167e09ac1788b2f1d4e2c7c3ff967685e304dc59f8de1161e1fcc04f810d28ba1cdc82d917f185109e609b8b3f04ea01c4039804f00ea0134028809f1ff61dd4468887684eb04dc59f8279162e0f445a382751686237c0388073009e01d40268051013e3fec3ba82f110ee236c5978c9124b62c6c58f81f51a6a3872178c279162e04dc59f83d1168e09d45a188df00e201cc0278075009a014404f8ffb0eea09ac52f8a631a2624341b781f50fe62c6c6288c9108662cbc46d967e84f304dc59f8b4704ea2d0c46f93ad276a59da13ac137167e235c09b8b3f00e201cc0278075009a014404f8ffb0eea09d41e8887684eb04dc59f83d104ea2c5c531890d14be344c5a3807100e6013c03a804d00a2027c7fd8137167e1dd404d8097013209f411c824316360d2c25e846d07460f6458793630c062cba13aca63121a04dc59f83cb045d04de09b9050845f112cb3f41f580e201cc0278075009a014404f8ffb0136025c1d896da826f027c135809b01323df40fa8b17045e0eb41e783b7161e2c6c6db8137164e04a45958275238629d448684bb08da20a213ac3b716360f3c58783ad013e09ac2198e0913ca08ce0f88e2a845f07d458b8f7d013e09ac117967f2d0e10cc21d846d163e08cc58d847b0e262d1a119c34d1c1227bc0f8826301220c54b11422f83ea2c5c7be807100e6013c03a804d00a2027c7fd809b012e26cc4d7896d19c208bc3b58771166633ec5a382331ac6081458d824304e908ce0388073009e01d40268051013e3fec8078a9b1ac6366458d422f92da250458b807100e6013c03a804d00a2027c7fd809b012e026485a827d040a08e41218b1b06960f6c660837f01f60324091895683eb3df40388073009e01d40268051013e3fec135835f0786112cb3f89b312da07d434b877106dd07d60fa8b3b08960f0c7be967f136625b40388073009e01d40268051013e3fec8078205216a1ddc59141f588960f0c7be967f136625b40388073009e01d40268051013e3fec04d809720121f2cb6e878d16461ddc85a827d040a090c399950b1635027e03a807300e20144026804f05e22a6c13c833507aa1ab458b809f167e066c5a18ce708964024b3f8e77136608147a3409f8d5a2c5c1ea823303ea027c8458b430f96112c46b839683eb1ab458b83d504f20cd410281f51686112c46b8d3b2cfd07d6356826b04f207d411782ef04661e04438902d0e5e549462888c711da000c58f8a1d26d908ce3568b1704f2013c03a805100e6013403882f1153609ac34b8d4b1686027c0fa82328d5b1ab43b4827906962c6c1a68b1f07aa026c04c8cd51a7211bc69984bc8d5b1ab458789b59bc22cfa356c19b1d96396a1eac27907aa406c59f43d587960efc58b834b163509e613c8b43009e0144038807300ea013471886971d1a2cfc3bd86ad040a09ac1ea8b17079626d44638d8687ab38c47468b3f0d5a081469c804f00a201c40398075009a1a5c3bd83d1136909e6027805100e201cc03a804d1c621a5c7468b3f0ef61ab410282f11536026c04b8d4b254e2c5c5118971216a09e41df83d50472255c58d4e8d85e2013c028807100e6) (ReplayFast.packedGroup 6 0xec062809b0ed621ea04dc03b018a026c3718d4315ed027645f88bd29625a3204dc039006a56e45168971013a2bdc13e809b04fa56e451689a1007603147b283ad07be39b213ec03b018a2b6c643803b15b656e451680c515ae09f469e8ade84fb031401d8d9515a6268401c8037077a0e3c1c8833f051211ec3898b0a813b00ec0628d428047008cb46403b84fa2b4c581809d1616031401d83bb15be509413a403b960609d413e8ad31606027458580c5007200dc01d86a3284a1da456f8ae308de4b541c9899f160e31cc1df427d9606180c5798b03013a2c2c9b18b03018a027458583d3022e002c577846d04fa2b7c24e849509362b8cb46801518fe2c1c9d88f1b15e509f6581827d006e2c0c062809d16160f4c01c8391133e31cc01d86a30ed22b8c1c98b07077f480c723880315fe1bac3a64393806e00e41c88e511366266c68093bd1a2a10ec31c922b097109f63018af2813b255c13a809d15be14841ea8393018a00e401a803b1a2631cc6988d4f0e962bfc57b88030fc2218c42e83230f1e2b5c1df827c8a43027456f8039006a00ec2d18ae70ee621e468989c918e6215c2908d311a9e1d242fc84db15fe2bdc3708aeb0fc2308c998873715b620e410283b504f62b5a43ccadf072700e401b899f14be0e4c57194fb1192496c58348578ee600d401d89c90a4217e426d85db15d51cd61ee8da0813b255c39d803915ce1dcc2ff85f915e62bac546905b1852068c34386a11ad2005427c809d1846176c57e8adb0c7219bc00d8b0711923414721844115fe3904571409d821a005404e8829183d02760428e2b01390a363028ae684eb0a3457940c5818a2c0c1ea80c5160609d456f83bb136909d639a8b0711be27bc57980c5160609d456d8735160e21e457b87f3139a2b8c6af87fd10ad27360628b0b1606273456b877510f22bdc13a8adb0696231c01d84752dea35cc57f49ef8e6a23b458349cd8e6a2c1c4e688ed15e5273613a8adb10f22bdc4e68ad3018a43a24e6d1d507ae3684070896f8df63b0a43cc735160e09d456d80c51606231c01c803b1c720eb41e983d115a62b5c889931515e6215e2fa8aea8e6b09d456d80c51606231c01c803b0e6a2bac42b8e39075a0f4c1e883bb15a62b5c56f911310f1215e442827515b6031458188570e6a2bac4b7827515b62bdc4e68adf06961cd40628b03110a231c47889ef10ee297c63995b90dc221ca4f7c27515b60d2c0628b030ed61dd456b822b07ae444c936950d2572094c87c85ea939b031458183d5136b031458188c7007200dc43b8a5f14ae31cc61d93512b7125be0628b0311ce21e62fa8af28e6b0314581888504ea2b6c01c8037007621e439a8a5f14ae31cc61d896f15be0e3c43583d50e9125be0628b03007600e44638e3915ee1cd452f8c7304ea2b6c4b78ad70eea56e43708ec292df0d2c11592af12af2b9c46ac60515a521e65818857875a0f4c1e883bb15a62b5c56f91131052416c45c88f084eb09d458588e715e60314254cb03051b17fc5734275818a2c0c463803900760f1c13a8af3051a23b442b8aff1a6231cc52f84a890af00ec01c80c51606231c1e38e3915ee1be4583873514b2035c50e8ae28e6b031458188c7095321dc1eac77315cd0a3613a8af3007600e40628b03118e0f1c71c8af715be39b44cd899f134226446398a631a6253ec57f876b0df21f84476873311aa2c1a13ac03b0072031458188c7078e38e457b88a70d7623c413a8adf1cda0cdc4cd899f1ca226446398a7d1a623ac42fa8aff15de2bac3328c5c84eb229c06286bb007600e458188c7078e38e457b827515d60a343c783d515fe35cc43e84f11f850f560628b03118e00e401d8d3118e629fc3018f2321f62b4a146c0c516060d7c4638ad700061dd45718877143a297c3708c732b7109d606285f51605031613a88e3018a2bdc5858039006a00ec1ea8d4f145a25c44d0946314d62b5cb8b8ade84eb238c58580c515ee231c01c803b15b623bc5798275100a2bfc1468d4f07ab1dbc573428d96161cec6398a7f051a2b8c7cd911f0d0e50d4577428d869a1cec8a688730e0a0a34577868b1d6222bc56f846d279a345a146c129051a056c07486632d0a4dba13ac19b160e1b8c39d803900761d345138c7314fe3a7c45688ab051211b4343868b15de04a4a0893a715fd052e62982bd0951031613a814b018a231c0cd88a7007200ec3c68cbd00060a241ea8d3115fe1f8443e900f14ca1be43e384cf2bc90f563c68cbd15e62b5c56d83c3160e1cec5138a2d1a0226844898e6d0c7219345758d1121c659bc566414b8296066c583414b829609d64718b0a8297052c117c8ef15e5052e39d814b15de04a472b8ad3045e21e4769422f807200dc01d88811ac60eb456f847b0722267c7288c73136634c48338aff1d6a0a220a5c039006e1e344408d63075a2b7c23d9200818b0314a7e8ada818b066c58388e316161cec0608aeb02522bbc322819b160e00dc75c96c515bd03060cd8b070f2200dc44096c5075a2b7c73683371d72266c225863913223cba04ec3c715b5026ea318ad681331bf437d9298812f0d04b6b40758696095c9fa83d727da448cb2a837c80e70af415a8155029614ec0374071811a023cb11974e80a3066c5f6404d8e6a1334653403dad1a50da00fc01f167e))) (q (q (ReplayFast.packedGroup 6 0x53b428685e68c5318a40ac808d29da1434ab946298c523cb42a28705202a4dbc15a957905e647aa6d0c49325f1366609385de9b0f4de47ba4c6780ee2222368cc19180e5184607462982b218a4a9b924b1dea46e2314cc672a6e06ec0dc86290da24052633d537011e319c0dd862902b24ce26b7cc171bee300a368c159085646e429e932d0da201ba6b3d66f2bca3e8a536c10d14da4d6a6b0c2bd1add352e0ad86349a7709d44c64d39a5f6031a69ac7d50fa62452699c6250c422b4c32089169a53005404283170405345e98b899a9a2323ec4914ce788925a4266ecf3717b52b1e6598c3b158d33561d782d71ca22bba660c8f31229329e5138c731a0229fc96c8ab318eb247c48a4857a6f621e20f6c85717fd025e7bc8a28806300c404b401f803e07b2618c01f186131c600f921298bb00c400f914a920b007c4824c538062007c9174c478062007c8b54c45803e00c476d4c418062007cb2943c9803e00c41e44c35803e00c4b334c2f803e00c4b894c1f803e00c46234b478062007c6204b43803e00c48394b3f8062007c83b4b3b803e00c485d4b338062007c7264b2f8062007c94d4b2b8062007c7cf49d18062007c4e844df803e00c426f4b27803e3f9a591c031003e504a58fc01f0062412a58dc01f0062449a58bc031003e473a524c031003e2922589c031003e3c1a587c031003e4cea585c031003e368a1b0c01f00620d8200bc031003e005a583c01f2bad2c0e00f8cdc95ff00c400f956295f700c47f84af7803e37ba579c01f0062561a577c031003e5aaa575c031003e5702488c03112212b9e018801f2d3d1e7e00f80310f3d2aee018801f15752b8e00f8031298500ae00f802a95bf007c0188dd08903007c018848095b700c400f8fe885af007c01882d6957f00c455f4ad98062007c9114ad7803e00c49b44ad3806240ba54bc031248d28ee018801f230d2806018906a887b00c421e49ef803e00c47fa49cd803e28024e4c031003e3f6a47fc03111fd23f601888fc91ef00c447b49b5803e00c480b49718062007c80e48fb806223ea479c03111e525ae018801f185d248e018801f1245247e00f8031123d240e018801f12052466018801f123101fe018801f00fd240600f89009237007c48d405d803e017248bc01f122d255e00f8c44922b007c6ed48dd803e00c448a48d5803e31c2461c01f00622e145e88aa516da39345cd4879803e00c45c68ba329562ad45ba8da31809215e5c78b77166e3032426d4f9111120e601892848eb75a9482c8b748e974a9c6028be102ba541c38c42cf859e300a335cc2104d1159e413970e8a43218c9d58332859f302c37182ce895331d460242cf859e302a24ec84d06410f561ea85da87cb20648a8916d11850f5652384f6877f36544de4393974223641a8c19b17550b3e5de8b7b2b262ea2146cbf511b6302a13ad5d317790956ae38c0e845f30645de8c0b18062ea43718fd68183338461d8f8b1b4d026e3e485970acd00ee9aa85ec8073038489f8130806f007c01889a5067e30d47c38485200647d424685891fb601fc05980b112f627547858411059e437a01ac6a12a2100c60188b0304ea03041178adf00622c0c01a8b07277a09544d08a6329f61dfc573403580622c0c1178adf0776026c01c8037051a03040188b03045e2b7c1dd803b15f600e401a80371342298c1a88b0b11a2018457b925b22ae2b8c1028ae7067e1dfc6fc4351813619bc1a8938915c50d4604d866f152e266c4c880c1275a1fcc56d8a8915ed0a3673692d51c162b6c23d8ae31616116495940c195ae00c458180c112ad09560188b03045e2b7c1dd8039006e4b54705847b15c61da458540c184aa2b6c04d80ef07c600ec57d80c1020e308c9418d191acd09560188b03045e2b7c1dd803b15f639b47288a7d0f12095458588d1020e00fc94585ea84ab00ec57d828d04aa00f2146c03b15f6207c04d809328621c0438180e32806177a117c22f161600c4581828d15e60d443018ad286a300ec57d829ba0b64f2c01e428d845e2c2c01d8afb04fb1a8c679951127a6044c84c8014845f00c458188d1045e2b5c1e8828d15e6255c0d18ad700762bec614827d021a143c85e86f71f860eac3c09084851b00c4254427d813600c45818039006a2bdc8c2877b14be344c875827b15b608149c7422f80622c0c573822f18522352117c03b15f608bc13e8ad307ba5c6a13ec031051a2c0a117c03116062b9c08688d4818b1a94410409b95d600c404d8b02818300ec3c48afa813717e4573403180762bec6a0819b01362c1c463803b15f600dc471804316162b6c0628aef00622b5c46e829b15be3e7431c8eb88063026c57b80c111c62c2c463809b15ee00ec57d804315b61e1c01c803528c6580c4b5875b0062205c37f828923765542062c8ef15e6231c04d8af700762bec01c8035006e18fc3458e5919f229bc56f896d11ba2b5ca3180c18efa2b9a04dcd43045e026c01d8afb06ae2b4c3008ae6813703045778adf018a0eb401d8afb0f06026c56d827d161639b47288a7d10f623bc7588af284fb00ec86c8afa8183031401d8afb0f061bdc06083e506a221ca060c03b15f61e0c37b819b160e002c58580c5075a2b6c736899b140a0a24439862f2a6e0d64060866a818b00ec8488afa813700ec8518afa8077) (ReplayFast.packedGroup 6 0x40565b1878d28653c563c68cbd17f62f4474794b8992f475493a42f1862a5b9201cc2f1007127f60f882628953238c76f89fd1006209441380152d1a230438f8499051233ec3b587930f1a12a24fecedf181a238c5e8911117f6325c57888bf26a65a3473b831117565a743c9878d16fa27f46028e27172a3654a5c4ecd8df64af2743c6fb099e1cc21a7c34f25991e0ea8c86f70f065d7268ec97512d5346e0bf93549973034406c8cc0966b4b149e28a6f0c3226ea47fc8ff2ce92c862858f1495ab0b8c77449f18cf234da4eec6792532058e33b8ee90cca4e540b18e868a430f2c10989f123090bf64638eff2a8105ee097817b018d0a7648d89888297112c1b691a901921c6426d89dc826f30bc25e411b8e0e052a028c11b00a244445f2904916e20a745f3819b17de04dc5c488d905fa5bf4b0142fda0922dc409b8b8907860a745f3821303362fbc02888e322222f9440c8d89117e06c41448ef32eb612542c88b9f05da0cdc53b8787131e2fa461d8b3483630f0c46c821315aa354c4c786391e76268c65c413780a2238c09b8d3d173d04de17e8289026e2fa40cd8bef00a2238c8888be520922dc40d88d9516ad0bf638980508363529c928413783362fbc028911117ca2364021411b853a41245b88be70efa2f12028c11b051204148248b71053a2f9c43a8aad00a22fbcb6981371712084c19c83c3167504de4848be520922f14477811b05122dc414e8be71b2a32fc5f486e3026e2f547f38b9f1a3a39c427f866d232d04de4848be511de36545ab85fb1789046e4848be5020a41245b8829d17ce40545f782fd026e2e240d89053119a23bc82896030f96046c2498491103600542d896790a41046e4848be5202a2fbc14e8be7020a233409b8b8920922dc482896030f9623bc8298353036233c417e8b210666346c03782b52372507491d9355103a046a68dd01517de041446682fd20922dc414e8be712122f9409b8b8911de4144b0187cb0362414c59083330fae1f645e28213155a05940bf932d1c82098cb6383e116ae28ec5378e590bf62732590c35305d642942358ad182fe39020d8c105202a2fbc09b8b8920a624245f2905111de41245b8829d17ce04dc5c4821305fa40545f78105155a23341e1844b178a580c3e581b108da124c248881b002a16c44318323096e26cc7f58a3b16ad06c61a988ef1d9a10a421582b50576498c1998263075606c440d8d1b00290cce3c3881710bd04de17e829d20922b441f382cd020a2b441ed8b9f053a41244848be505fa46c41f3901517de23345f38b710866115422b926f11de32fc7aa85b317d2469c03181370aca200c19982bb0f892b464848ad117c905f61a6837d06f646ac99b807101ea05f400c801b01c10bf682c8b8917d640545f7890917ca041446682fd1641416680a829d2dfa2fac5f7890917ca04148248b7117ce4144a998c6514e2324a828d04916e20a745f38771164332fc5f449098d760414824887500a22fbc46589090512000c80e8bd50d7641245908fa116ad2c86082829d17ce21d40288bef1196010c5f48909051241245b88aad27065a0489883cf2b421a3c348864f0ca231d20abc8cb02ad2426082887500a22fbc465829d17ce40745ea904916e22c845c482130786112c829905117d65bf437289091bed414e14e8be720922dc45568b9f23622d0a828cb21203a2f541a98f7b20921aec49f8a1d0e0e434456695bc964340745ea904916424e445ab42fda0922dc414e8be7100a0bf40318b9ea09341247478b56a0932c848c58be4a03b17cc5e24d43a65e22b214ecd43053a238c0824b2bad8a36dc73980f6853b350c4638aad202a2fbc14e8b71203a1e348248b2b21462e24825905d173d412e91e8b3f115a08e44018b1496571e3480e829d16e240545f78be9121e22045c483e11655412682e91b0a03b350c477901d16ad40be53292e0a03b2c845f2501b8df22872595caad173e46c41218b3e853b224c14e8bd51a862d5c2fb88ef17c90a76b628893009240545f78d43118e2cac5c482df05392cae5ab8b9f077246c4556833722162caa80bc495117e167cb4c9349037206d48c8501590ea0142804d36b2a6d3ff6491896504913fde61789148ff31fe44524ff5854a0a841e44ff19fee0bb27f4cf871c8a400a7f3c8ef1a793f6e7e193cd24e93f5eb609176966b090c63191ed08da2cd40824a79887629e228bc3e70a2d3e866db8ffc9f3f272c48a4f9d9f3a13c46c94f9d9b26451c5664f7d8cee3ba444b965c9ef303bc77488971e353d961218e529e8f0244412976887f3247c1fc408980da022279bc34f28ed3cbe10e95549e5b0d2c2684f1b87c650e2588c09110e62c44a144e2397f21a1c3458e2317d93c1e2878b489db703bc1f1822b1ab937be6b58f632c7e16d22bcc4f31bdd153e7d0854f0af218044ab8ae683c701fc0f14ecb978e1ddc5fa4e539d62394c8f64e9790f623bc67d811090b301a442c82e919513a3607783d91a3125a63c783d712d139de24d94ea9cdb005c25c4e5b81e212cc99e806e8e6f351c39b4e578eea2db2726cd9f10424ba400a4e0b8372144a704c01d046137e637d86fd01c136861a98da1002937be3fa87389bdb083c2288eec9bc32b2455c88051579376e93781f68ab315646d14dd185b2368e0bb89cc8a1b)) (q (ReplayFast.packedGroup 6 0x319c21982cd08760a2242bc333057200e44778d950dbb215c3528f5f0db9215e00a86a12e710cce0468091057200e465f88ef1b2a34f419986870bce3e5c2f543338072444415c810506664af47c543338b8604a402886450b6e0ae453d89c10c3e4af419982888bef1f0c97788628213074408481348573170c4d08a2d1f62309c42b80510c8a16dc2fb803911de003c5168c7d14de27b44c982b90426329c9678b52994f1c3c3be8c4498fb01443228039222239640824c27945a4a02272c4e515c31df47c44a2d8bee00e44778fea90af170cb2180388bef00e44778c7d007223bc2fb89a1110a170c8888105197e36b4094940503da215c02886e30b6e1914225888d118629bc27297508bef00e4888810517022e144d08b8d153217dc2e188ef15c2200c5168cbf1b5a04a45c78ddd280a2d9cb78805123ce5a04898880f0c8a371479c8289194e4c7c8a684ff0bce17b434392fd227e4bc415d87051e212b8601c88ef22220414ae489a1115a29f47248c7d11de32fc6d68b8f1bba5014b0845f7934200e48888105145a17dc5c68b8111de32fc6d68b8f2856018c5b345f7807228b44d08077110a170c888810511de32fc6d681291dba1454a02885700a2580c2fb8ee4945b00e44edc8ef18f926863c68cbd0071266619b847b2af9262e132826720fe0c74789470f805200942eb435791b2345201cc70f06ae00e2487d52b169500e63878b290071232e49b86890d1a25ac080918c8bef0cdc5b44039921e232c2fb870f001601442db80390c9a26644c587131dd52666471800b00a21b8476e8d8910321a1cb469353013a22fc18b8ce30f961f2444885232275262e387800b00a216dc01c864d137629bc489490f93b600e2484c8e31a11232e76f870e91074f2cb46483995b620e23a5c8e3202e30e2387c3bd0bef170c01c85f30bee5c5c07b8b5289570d4c4558d7312c10ef61de8105007219342e188850f1a17ccb868893121e230a1dfc0ab02d205121dec039020a232c2e1864d077a40741df8d01095618bc7168289025204144658b9b067e418c1d7972d170912ae2f980388953051c4a2896a877b0ef408285f307fb3ac45cd43bd820a232c3268a7b1a020efc1de8050877f170c44681290c5e5cb467143bd8c9a041434592dd0512170c3268105119629ec6808609111a10cc2f9844b0bee2e145a98e8f02f90cce53d8d01111a29f41fa83fd239a4494aa241bf87f21b120bec3e702f900e62e189bd0b8600e45c581bf11c63b7c6d680f70e260a245058883133506fe2e18885020a52340df8ba12e2e03da0dfc03917162ac423d8337075e5a4c59f8b3b218e00ac3878bf517e600e45c58ab1110a266486c8105291a2cacba68ba116e611ec82540398072170c3c6890f137900e62e1888517e60ccc0948bf500a2477c37185b706ae0414a46899907ce3654747890f01ee2dcc41e92db17424d3c23d83b705220a240be843308ae046c7a481bf00710d5e2e188e3077d0cce2e1972c864b14b429282a1198109de0cd809682232acc185896a812f025c13b83571b6e5534088427786ae025c13b835302222b847f54277812e04441f083571b6e04348118c2920b60e9c19292e281f3093c6b0409782220ef404b974d16f9025e1de8bab01f2025c5f0950717a230143be84ab066e084c48485f317f60ccc477878722f608e413b4333980a304c0ae898b0e9509de07c8c0504260ec419b84a9183647b44cd899f14362754689909b02ba09dc3e583230665242607c8c050426025c5f088690b6e1c645f78a230c5e33ac54482888af724240e644ab972a0ef404b972c877b04445d580f9012e2f84a838bd1180a30342f98bfb06ae2df42558b9506d323bc6ca435797a2025c5f085f317f60ab4088d1bf012f15ec1ab8e970f2603e45e88357095215ec6138e71022219b48cb84ff11de21fca978c0d180a1dbc5d586e316c6306c5be83bd0486345c1b4833f177e3a7498f94e1145a025c4d0868712fe0e4268bc57b1756309c606824306ae2d8c1de8bd11ce203e460286e30952306c08891ed0cda267c8cb8c7309fe4c7a2bdc57b17f623bc0078b7d01f230146138fe72a522e541ab8c0d2b7a136c5238cd12526288c6758a89143a2efa613ccbf17f615ee1ab94e316c50fe62bd83f894732afc38c4909923225521abce8f06ae3fac4848ae106a628e2570c4a9118e23bca484a3986ae0f8482d8c29021a408c2cd83a703760212484c35707c203e41a5823381de4e3c1198ace86af0d5c9c8836996fa2eac60682430952306c07c8c05172a29ac7138bd086af1e1c5d58b7d01f2301425488812a5e0eb41f38b952a522f443be80f9180a0d5c606833710f6231c2548c1b06d2418a1c4c6ff20310da607c8c051322417c54486e120322efa1abc3371a2e318a0cec6f714723534613819d1f8503e607c83570f1a1bdc6cf8e9727c2143c841435781f2428c5ca8f151b6e1e3465e8bfb0952306c1ab88810da635045d583ad066e0e2448497351d62394c67c8a7d047203ec4c98b15104220ec845820506d23edc2f5438986ae0e243c686f71b3e428c6db8cbd046a4f84acf803f29ba2b8207ccf1516fa1e3465e8bfb17a212a460d8c0d0eee40544878881172a0eb41f08bab066e59c47b28c1317de1be43f08e1501f257b411a91750029) (q (ReplayFast.packedGroup 6 0x30ec3658e051ee2245c054835c8bab0eec23d828d0d7a360a146ca83121a1b0a12dc5ff1795051e12d8c0b194e051a12dc26b17fe0d7c31c887526f226543e5825b13222964a8a88c711a24fa414688a5181e10cc0058c9127425dec7238ba51dba3f8a12dc26b26f226543e58bff04260f0c1af86391cba31a48c2825b14b2303450d8b3717b617d45fa88ed114a10cc8d485d4966f228c21991a906da31ac38c425b8786461452c89911436084c31c8ab908961f641b291a906da0cec19e8719019205d458b84db0bc62f6a0a3c3c317fe18e455c8c2703362fd4606863f0c9e1944028800b181e2cdc66b898f1322264c4d189b114de30cc8ce87cb00ee240412d9307229e25245dc95e3014e5414855814699af2ffc0cd8c0d184e421c5ed844b04260f0c31c8c4fa0de0db24cac639189e09ac1af8639118e329c60593e918d2265472e4ca7984e066c63ecf6d181931a6463925727d126565ff82130c72265463296ad0e2d313e5ff8213078609ac1af8c4f235a29bc63e899114b2222ca8a8c6898fb084c1e191a91c36580c634cc0b03363032627cbff0866112c606819b1816386c6278edc984f0ab413b483190625a32577cbff00722f6c43f8dad0dbe0f9c5bb8e7d171d2a160758df91951190e29286430c39153e2fc884a8477295c61d8ce114b2020411d803687f317fc425420b820a39645378993055a2214a4688ab1b060d7c4618003051233fc225805107f2082c14c43f9915e11b467f8a09066a0d4c5028a848417041472c8a75121a29cc5098a6f0f7222ac40188af08fe0c2c22580391bc22bbc48f89810416015c02c8165039239d436284bf0b460fe428e83230a9e1e349fc454fa84201dc76e82130e35082e088892f128a39645398a1314d226e45378993115e11fc185844b14f2001419d814506ce0d9431080dd0416153a577c0a11016302253cce5914d226e4457847f0616112c0888923128a2b4c30f83bf14f12826a1785dd1412177a53cd119148b0cf40a248c3820a0ab4442948d08960d7c01c97170eae291434385e70bd656f473884cd01f615bc31c8eb909ee230c88a4a4580720ab42258105110a52343ab8a4514f634047678e58948b0ab40828885291a360cb8f4a3b8c022d3a3abc12916aa2e7442d8756945b005435c85eb266a2c942ee85df2d5207da504c56f0d0206046344a058f1a5d7a461c4f10f2636ac024810509f639c48bb95372bca3c649b78b2518b21c9c198850d06360a5a1eac5bf11a90ab6888810506be221466288c3055a462c0f642ad91862ae46629111020a0d7c15695e311de003c43f8e5d075a264c16b42ad82323314156835f06a63dec4d088ef1fd628741ea866d0ce24cc49498f55056a177c60e8431085e124c175881b2839230e477811911863fac8888105198a23341af95bd148e4a4c8838a1d0bce0a243438a052d35230e8c58cc5280a0464477887f10f60ab4888810506be276c5048051066618e48844333889623341af88851cb2230c43c8a6f1a021ee44cc8d7d16d2084c1994a0991de21ecb1b8f911ea9268632d962d22064c1cb0b42ada3160ab48888105198a01dc6498a6919c229bc72487b9119a50144d08dbf1bfe2de24d0cdff18010ab68888105198a01dc6498a6f17fe0ab45bb9405235d0ab61af88ef055a003c4ed4857838611fc83d483f889623345378a7d1cb2222c1b986f58c9634d2341d06f1491046666281188a2b11ec59f4119a31600e48888bd902522f5408c86490c9604145ed844b119a2aa41af8b6f2a4636941e191312d022f0c480891512660dcc53e8993147639821b9cab32302247a199c3c30dc629bc53487b9132639246708ac306ca2a3c5598b1e82334444082803917b604a45ea844b119a2aa41af8e5914de29a43dc8e4919c22acc8c0833311de2f0c3b78119001e2dbca9183c31aaa2b0c58f4119a222041472c8a75121a29bc72888cd00722aa45ce96bd15de3ae47e7847b075e0ab408c9446866700e46628bd8857311ec5ce40c1919a041201cc0392222041446680c085071c0c38080e12d6d0456054838c818300e46628039057223bc6ca8cbf050634f413280c1022a023c35292b70bcd09962f685eb0d424ada060c2b9007232fc88888ef1a7a0a0c43885c3025201446ca8c87110a041459282650666024404692b7266a51342f383810e121a1c21991c314d2338406088af05764c12199c8ef0dba16c4199426591de34f46ca8b25197e321c132887f197a21c4094911106e646ac118842f00d20ba434184a1234e20fc2d8832106674adc00a935d25f50a0e19982b9007223bc6438cbf280a365488881051a7a215c2d985b1002a06444d087b914120a0c8ae8edd2432375c28a42838072444408285c3057232fc094805111de34f442b85b3066616c400a8191134228249858d011ca221fc1d68d95190e0a2471682830dea5692504c9a11ca20ae401c8cbf0b8604a4028864511de3654643888500ee45741418a0914f634042fd8cd6941300e48888e2d020a3494b808289057200e44778c87197e44440828a0910220bfc1828b7714f22e92504c0770f2e268401c82b911de36546438cbf120629144098e510b8604a402885b705120a0c50486e30bf626ec19f8b4e93430ae401c8cbf0b8604a4028864511de36546438a6f2386) (ReplayFast.packedGroup 6 0x3120b8c05117da234440186870d762ab41378bb311565b4c53d8a831a02243440e8bef096a05c468a92eb256a157424789cc903b09bc5d9805117da234413993ad171109be40e826f173e1a1c401805117da23448d888b114fa34b470c876b1506243453d8a311a02264c5f58dff24b62fbc7148be72dfa37f437287a9104210cc14f91e89c5301445f6873b07762344556870b0dee389c5c4856d069a3b12713c44b167e0cdc7d64e1980a22fb446894fa9bff01445f688d117d253ec0288dff17d909be0288bed11a2200c3438353096a398c70a825704de208240ec81d2ee103160628be89c2b2fa46ffc7731789375e18f97589ba32fc441386a89b8b0c7c0dd859f002936b62fe8bd49b57400c90b80fd11a9369619b91f4860f0694183879e8a6f22b41818da4872f01445f68779178901ce15d82b500e6005429b931b072d36963d487ab0de2154c2c08f9f0a5d34360288bed096a21dc52c8a1b17ce38046808aad17d601dc6338df71a1a4a9a6a0c0511a822fb26c8ced117d1353e3eb89569a831dfc5e24d0d9bb23742672ce1907425d021e0cbb3187633840288bed07820cfc8fa4af580a22fb43028bc4896b2bd43ae84b517ca2f5263fcd0d096131a61bc85dc97cb01445f683d107760f4c5b88b9f16ae0d2c04f4b478dc62a3c60f4af5971201441e38bec940b5dc482d46f38ed22fc223cc47912d512a672f834107150c1668d842884e701445f68a0517e20fd4b6981931d3e10d41e38f9b1a4a0be413984b885f310d419c89b31362264c4d2836708125414182819f015605a4254427380a22fb45028bf107ea5b4c0c98d251d3e10d41e38aa30de609cc4d884b705fe314a139c435067226444d283670812541408f8305002d064e21a8339078e29f453d8a83132634b44d2890d1bbe0d9c43b84092a0a12e436584b704e605b417c8193214d29e63ba8be89477239ca124a05996a1d765f286f380a2415a2d2cc8518fe39da289c6ef11f512d60288bed091f17e45e243e997ce002c603439386b236421a8c6f311ed0cce03f848e846b492475441d78dc6353c3ae8ffc83631924634400d801a28145d6400d86a208d400683e91d9e0ccc11a8ba5096a22144778b9b07d221fc1d681d71746229c0d88b690ee21b8c0068b4f153a0e4c4ed96810a261c1495e8b991c5a4b74a7b927b1a2a3d244078a6f14ea06643dc890d1c022c3a289c333046a003447785130d0e33942f34513836212d4199800d07d2276c477887f03ae4b74289433386662e6a289ce9d051112d63c6800d036222041f583e9046a003450284b51fae45dc2898e71227213cc44083ad10f6231c5d68ba5169e28ec11689ad07023da42d284331c5a2e9c83d81cb15e928ee00683e917362d3c998971c896b2204ade85df06ee12d2502cb9b22220cce5d0800d147508d61c981b1001a066c3c38bab008639ba0d8c1b123162e820d8c00d1c522d3a006c1b1001a2e020d8c3e927221e4c11a400d846a1e4c11a878d16d20d7c11a876b0362231c1f48ba303362eacb0187cb1f7a238c4778787175a2e840068ba4846b0fa411a888083630d4443d878d140a2e841f48d95170236b45b48ba30dbe0ccc5d6800b0362335c144433397460fa443d876b1b2a2e041c98dad16d2580c3e58d410dbe2e945028ba1114e00360018289229a0ccc028800d1b4a310c94c43338ed618fc1994a059b2a2e0443d8787184d0e4e1c98277222223345d643e9973a00e41a8423590f6231c0cd8bab14f223bc5a38639046a0f9c5c0844b111a34040058bad07d22da45cd8003051228143c18ba7174a1ddc4204d0ba1c617742ed80e301da13cc37e9224968f57b42ee85db046a438c6ad84f32c8908d611a8ba294f3066c5d58e8f16d22e7c54e888110f633ec1d683e7118e23bc5d68b811742445431f970714de29a44c98ce113722d1c53c8213174529e6103820503362eac54e900f174e5c4437b908b19521f2c0b2844b25be39fc4058a78968f112c6aa8d5306da21b419d861f0c3a39fc0b4858314f108d65cd819b175622041f38b81089621ec4778ba119f62eb446383ad1d1e2da4109877d0c561f643eb8235173e445431f97071aaa29bc534886d06760cf44c9925313722d1c1b6423583362eac01c8b9d19f622041d683e71702112c43d88c717363a3c5b4877d042618ac3e5870b03ae23bc0018289046a453440d8da51886342a6d2c2bb056a53b4b4b4d7d8696317a68bc4f3233131065608b93088222445378a691376268c2de85bf081639940a082a7188126d64dd89b485fb231caa0955312c60bf44f8c4a311363b542ee44a3a76a345c77189f11dd20bac2518d611afa209cb468c849afb16d443144a39dd20bac4f893b51a2e3b8c2518e771ac34df463f44a393e242bc6b08015252a128a6b0c5b52755345e9c593889a13126424b8015104a1f8c63f85970f8a105444e4cd795e23bccae24cc3918e4ed2653cbdf0b6e292a187c7812116207c1874c6b91162244a25800b2e8531a64fd8a6f23e130f66618ad2966f091c23b838a832b298c4868a57187611e40ca84b8832f12dc0cb84be8deb1bd43228655155a34d237acaa90dea2f524cac3d10eea090c43b8c3d25a90f065ab8bb30782121419f921718a51b0e6fc94408d7b0eec19b8a5913220d9c531890d14ae))))) (q (q (q (ReplayFast.packedGroup 6 0x330638287b5029e10ba64bc339028226ec9e44c5f838a11fc25c4c19804a009c1b64bf185122ef25f7c10518312fb62968525198109be13785dc8b3359643e387c32e9e1664b114beb878e47da5f4c33105e92776a9b89dc8f5725cc4e582a9241a1eaa3ffc5e10ffe13cc3979682851b236c456828d16592f9e3f086f90f861f0497b944e97cb1c1c80f4bd58ab62bda059c0b31391092612481e50012379a5e2c26b0eea0fccb518e0697670d4c50e8c5f0e061c047d193cd27ce0eaa08ac0ad022912be23a8a97095e25144ab82cb22392e7e1ec834b238a3a54a0d4acf84ba2b3c68380e0806f349419f8037000a27225c4c47511b60a348944b7189661c9cb1a4b578dfa1bdc6fc936107b2325a57ac0ef29bd2ab638196f6912b1becbb5481da4b2225440e4a79914620766b682b51dd11d7640c88df1a1222fa37ac33d11f51bce52c8a571a02338446e88aa8bcb122c965458d8a2230da2accd45279e0aecb4641638cf2058a25ac76b0b1900660bf8018891f47d456f405180a21d721cbcb230e8909cea1e85e6818b01dc962405180a22fb42478051072e2fc40628b89096a2fbc8de82730ed22eca25acbd5072e2fc49cf92b2818b2f541cb8bf100a22fb406288d7285a2fba062cbd50ab20e5c5f88bc5018a01445f684b510ee18143b5877319e6179c5ab803f17d112d61cb84b50de62eca25aca591a022f542ac93ad0bca2f9c0288bed17de2f1435d8aad0876345440e846f096a2e7a2f2c05117da2fbc5ea8559072e2fc44738bc5018a1aec556870b0ef221dc52c8d010bca2ecc21d8d15258a2074b7e846d2bb917961cb86f28ab301445f683c70bc90e5e1cb8b9f018a2bd482d8b56896b3a3493043c196461d221cbc05117da23441e0839717dd0f0623d805117da0eec4688bc517aa2ab42ac9331078229e452c8d2d1a022c6c5c486f517d622243e584b50ef21dcc5f28be721162fa225ac05117da23445ea8bc50776156499883c114f22964680847b072a297c52b8ce1155a34b458d8b891942200c37a8beb11121f2c2268c7316e212d42ee933101e201bc7d585b301d214ec615857496e31f2c556870b27ae03c4259806f1af215347d78b711b2231c25f5c44d17aa4cc435d8aad1b461534b4a806e97cb01445f687791a822f9c1158b708deb0f040288bed08f60eec4688bc50d762ab440e86f494f301445f68cb70ef21dcc5f38be921c622a6a9b8e30903b29645318a791a02243495a888a878301445f6847b077623445e28bd50d762ab45d983c104e60cfc21d8b89103a21dc52c8a791a022694896481d80a22fb43bc8d410ee62f9c5b88be91db615b22acc559087620745d945598ab218e403482c900a22fb423d83bb11a22f145ea86bb155a22a45f38d5b14f232dc3b586050bba088c87180e316ad29e652c83951a0247bc4e648a98ef221dc52c83951a0227343eb888a903b1564164805117da0eec1c288d1114e2f145ea86bb155a10cc2258da317120d3440e8be70ef221dc25a8a590fce0ad450d90bf0f861b84700455980a22fb41dd838511a2229c5e28bd507821bd4219844b17120d3440e8be70ef212d42ac82b5217d20761a6806900da356c1168e0d1ed212cc6bc46f580a22fb423d83bb11a222346828a6f14ea1dac3bc8d410ee6264c486881d17cd0f060288bed077623445e28bd50d762ecc139843b1a2a2e246828a690ef235041e08be71db62dc22acc7e700da0ad467787c510e21bfc37c87050a8e4a240488d2f1a0912d625a805117da2f9c35d887714b2286c680943b17ce2ab45f5807718ce37dc2ac8f888d9b038c07483f282e3298c4868a57187629644d2846f02e117965f28b8884df22a407140c59a422fbc0288bed0d462fc446897710d0e09bc0628b9f1b0629f46968bc5096a01445f687790ee645e45f38be916e21bdc74042b790be1b344304171867e10ec6b88fc1081208e47d240c59a422fbc25a805117da1a8c5f888d102e21a1c35d8aad018a2eccb698f9b04e610ec96e92df15062e242ae890d105212e495a8b570bfa071c4e640c584de5dc40b88353018a01445f6941f07562dc412f8a78818b09bc3b580c500a22fb42f2974b1c2909be6908bef096a01445f686a317e22344350977102e21a1c43b8e6304de29648d8847f2da634046868b891cb230cc31c8dad1a360aec15b8beb00ee4f3456c90e30de9346e1a996231a3610c26d6c6a317e234840288bed17de12d4468887714b234045c48c330f9605c4bb8868704de46c4b6983530d4203141d5823904be0c545f496230bda390c67890cd17d534360b897710d462fc40288bed11a2348425a868704de46c4b6983530d4220a45ab8d0d07560e9418a962308aa0dd49eb8dac9a1b5dc43518bf100a22fb44688d2117de12d43438e6304de46c4b6980c50bca343495e8705261134360288bed11a21aec5f5880517d2424c71986e11a1a2f126e8d06910ed34860288bed0d462fc44688397a75a2e24139925b176505c6351977106360314343805117da05c41cb8be7162a385240ecb711c522fa20b8c05117da2fc4468846d02e22e7c25083bb24b609be0288bed17de348465b417180a22fb4468831b09222ecc1398f9b171229f47158d2d16ae0f4c43b40c58b3e375c6e8817116e201445f683d111a2200c3438e630eea) (ReplayFast.packedGroup 6 0x4f647ff41ef83de025c166948d008503ce1668cbf058a1e2c10580f30dee4062162c2c505cf00e413b42c584ee0b14166c787103e587c4718c7b2eb621541768fef10ca166c1428766858b22143178051041600340828cbf17ae18ec7588a7b1a025cb44898b86824f010c65f95828077049c662812704ee00e401d82c5059a0b7e08c88ef190e2e1a166c20b001a049c888810504ee00e401d82c508f62aa43c582df170e323c59f42c5824e09dc01c803b0c5e082c1628bdb0dfe205c4778787057e1d7c1738760858b049c13b803900762dbc5ec820b001a4444082873b11de04645c388cd00c6365440182cd22ba115c3f285b3234e218c36e830d05890b9e178931d0f91088637f82bb2196022c35941b989be25aa093c713024d05f69938100824f066c04b80390076560c317863b04160034082885b1b0629ec6808eb3170e22342198eb519ee00ec317817d0599017e4388cc0807706e402f820b229a088401d8127029e1052093cafd00d201ac38284f1099e133436d95cb0bda179caf680ed27ae3f14085859f0d7100ee110914d0372017c01d806f1672049c1738415aa6e1eecaa842e7a29a088401d806f167206e4401820b1ef61c14276853b069a176c8048b2118b6572c59e86391dd24cc427f850f002a042c2f586871062041436988ab1d1e29f4a028e4910f235440f64127817a3dec382853b1e4100ee110914d00be0ad401d85db0bba107c4389537099e55e201dc05f044200ec22d82b500da082c09391b910e254dcabc8c4308ce134c34085ed0bce4d746cc86c910fd049e02f82210076116c22a82b500da4534105841b1ef635cc20a812680770ad4214842d10e254dcabc8c4309a600ea110c1b900be1ecc8cf842d1eaa01a490482e68373017c1058f1304420ad415d842100a21094438834d2a6e129c3e5818f00de2bf427884cd0bda179c7e286db03725dc408286d301da177431c8ee92ee2136c04b8e8f14123c5c0f68a6f10f2501437194d4894f1f04615853b2e4111ae2ed8b010ae615943e0442580be3c4c1058f7b10e61bfc212968f1ce1109602f84250856088415a818d00de15bc2ef822100be3c4c15a842508560634037856f10e61bfc7bd8efb01c656f2212c22100be3c4c7bd82b5029e02f4037975500be3c4c7bd80bd0bb9108615d82b50c525a5c9b780150b2e47246a584251ef5088602f8f130442105443896b92a6d10567bd815b0861088602f8f130442105420fcf7b017a10c220ac41510e254dc77c87c8882b088402f9209058a3d547898d6d0f8649bc9ca88710e0a02f485842218bba0884162c5730aca1f12110c05f0bba48240378cef00be01bc91b8f13041621c438286f91ea61774093c5ef0d0102262a391fb0aca178202fc05f084245344398f7b1ae602f4427405fa29a088402f820b01123dec382841f1de20b143e484cf09a615042ed8afd0bbe179c2f691c72e8e1ae4364812710fd0226a9b9551082a1efc217808924b24e5444b85630bb50226a9b9551082a1efc217822100be022467884972d1a4c742f34415aaa2579420a846b1172213cad785ea88d710542539352882b129caa895370416477404485b91dd211ac00a81b7278649ac3f78f5d082a1f12235c31703ee315c3e2408984164774af295370442017c2f780891de228b2044d5370416038cb4780c7011206dc23597088bdf276cb4791012531129e1058ef1058908861a68f7b0416453495e8eb51df6031c0db8221058a129c15a841523a5129e99b87c526ae49ba162c82f0bdd08863df933724de15942b185e080bf4534314800b0416129c2f7805f0c6a1514aa8968f0dfe082c738405fa6de27e4aa881ff0dfe017c7e586270589082e1a98d0d041618a41108f7b229e056c7208d0f002908860cd83531a1a21cc3a5822107c20f6c3a7942f109d1d3e11083db04161d2c1f083531a1a21cc248850d183a213a3a5c22106a6343443986f71f390886b8b835304163434439888110fe38f42ed85df15fa4dbc3a584d50e9e4adc2cd8fdb20b6088464a474b9a1a082c314953b0bce1244b2f446b831a11aa105c74b04151b7eba68dc2882f250c48a420b841609da1c9c70707250806100887287370d4c7bd914d2799082e105888512120414a9f839b00a234341c284170dbe5c5c492868b00a20414442953f00ee4f6453d88ab28422b345af860110952b36028863f110a0414a9f8df314d23384791899d96ba18045e549259dba01dc5f98bf717ea2dcc3b88924882f0e6c1a98f7b143a1c1c5668d0d082e287438383531ef60e6c94c95bc882f082c50e8d0d06a63dec77d884e872f105c063420ba03624241cd80510f1a4174105829917ee2fd4375810516b22f1c55888852a7e358cb8b8cff17162dcc22583271d96215c41f89931c924624850839684170414028863f0f1a417444289092a7e358c1058a7b1a023acc255cb4d0c022e12105c78d1ac60414028868b0c7e343482e8885121254fc1cd820b09550e6e484899d110a0e6a504cf291116112c5c5439b9a1a1e1c82e835314121e1c440849309220e6c2c68014921332fc66282ad12123f9c5c649098e16343450e8fe7197e23bc7f595bd148e4a4a3a5c49512121d2a686d7170336025c07b89bd807223bc65f8d3d055a2e1a07bc0f713793426047808d1b41)) (q (ReplayFast.packedGroup 6 0x4a479d8d1514de394470e80f7001902de0cd8097007236dc060803b051202dc5eb958316de04a45ed8bc317b23cec68a8a6f132639445448e1d170e00340c296ea816f066c6db80c1024e514c8b8819b1b6e03040939453024a501401d80b710fe238c08281cf03de26c442085a12ab507be082803b051211d40828db70182514ca028097290a00ec14480c1124a01dc76e8d9d16ea2d6ca628c00839f02dc43f88e3018206e60f7800c816f049c06083db001a02dc0f74127824a030401d812717162e3c97980b711c6003443f83e10955049e09280c100760a24093939d10fd049e01d82890336025c06b8a7b1336049443a83ad024e00341f581ed1fd218e45f780b711c606e4577412780760a24092940501820f846c984db024e27dc4ce83850336025c01d8ce301820a24b15916f0b8254844718ee0824f2fd45b9916f17e504960cd8097018200ec46386d31eda21fc05b800d07b6364c8bb8fd7073a4d7c00a915100ee3b7446c9183178d0306060918b04ee00e40928127170e32fc6134127824a09dc01c8b6f06d22d541e7803b051210ec888810508ea2aa40938cc5137a04a45ed8bd9001a0144681806304865a04728880f039e26cc53e87d715662c3a092c8ef10fe0eb40ff8fe7024a00320ffc8ef10fe0eb413b8cbf055a4444082803b0512082c97581ff12c1082e13b88ef198a21fc1d6807703ff00ec14482772222041465f8cbd198a23bc8c582ad0ed621fc092800d1342364c7f58d3d00a2291c8838b4d171e37745c68ce316ce2a645c285e72d0211d434388af25ba334c5418649121a4aac587412591de21fc65f803b051209dc8888105070a0cfc242906303da340431c812483df0e1401d82890da607bc0ff8cac83df1b4c01d8289020a07bc0ffd391000507be01d8289067e12148318d01070a39c431c819b012e049601d8d15051102de0dc8125016d07b62ee85db21c239c205bc03b0512002c0289111067e170c0cd88e3165233ec04b887f1dba01dc3b58793075a2de45b98a9516da2dd4237843b11b254ac487863f06ae3d2459a962b278a4e444da8a6f0392137405b8b6713262bea092c125037344446c488e31032463c5f388bf2d1a0c5c1888725140e2bf47aa412584ee09ac888838500760a2409281b916b24e445058b8b01ae266a0dcc03b05120e1408b8e710c72387421d899b16523404926412580760a2400580511c3a23644cd93d9165201da08cc1f32c95030688880c104ed03ce68e82a8807703cc01d820b001a046476e81ef03361c4c04b810500ee07fc16281b9284252d45ba8bff08f60edc3b582431b1e22b48638881197a18e453e8b8d07ce2c142ee8e4906ea04943a641b9823207bc079940503de00ec389810501e60b34b30820b001a0b7c1db8c0910162034b18819b023207b46f08097058a07fc03b8edd1b3a266c4d88a7b20c64e14961971106861a1c2f585e701f60e440dc8c6514e2222431c85dd0bb64a0c8c941b98e2e1c5413684bd02de2a8c0dc42df83de00ec389810501e60b34b3082c503fe04640cd809700ee082c76e800d100a090c3b8964d1b3a0edc4cd8a7b0722391479342cd859a066c04b82c503fe00ec08c807701e6082c389810503de3b74006847b00c65bcc6c788ad0ad62a5431c8a7d14f6154c2ed86830f72340451884db111650ec3d4871b02ee077c58342cd8336025c16281ff0076046403b80f304161c4c08281ef03da58c46c78639250639c2162c1ff007604640cd8097007203cc1058713020a07bcb128bd883ff066c04b8713018107be16280f3023207bc8c5803b2c12025c03b8edd041600347478cf70e262c745c8942b2cb6041420981ff1b1e15ac02886390a46452431a42c5ac12025c0798e8f076107be07982e703de0b7c13b41ef85ce18bc0288bd7023200ec105800d03361c4c04b810500ee4b2208cccc5023207bc31780f30076082c0cd8713012e04141de953910b62f745ed8b6f17864f743bb8e4282330b140f780f3041621d40cd88e9012e00e45c381190896560c3ab82cc87631c4c46142c5998a0b1413b42eda27e5172166c71317dd0b164498039041607bc0798bdb27ba2dbc5e180f300722f6c3bb803b17ba18bcac18713020a216c72141ef83de007437d84f1058a145c449878d20590b160f784f10bbe2bf437d92bd167907beb3781ee83ff03cc105810500760034863942b05da2e2a0f7c1ef2a6e00ec0ff95af0bba0b14034818d236d0b160ff95af167201bcb2381ff2b5e2ce403782c50bbe44fca9b820b059a58e473742cdac121e4465e8f7e858b07fc89f95af009217742ef8b3903de54dc079803b041652b47698c590a1a21ccb4294ff06221c9c14b83ea83ff03ccab241ef81e659bc05e95f918a903ce07987cb03de1bdc1628ff909e255420f7c03b01e601dc13b40f383fe0b140f780f30f0507fe65f82cd0da60ec402887871102082c0798787149e082c07981ef07d60b14314803b0f0e0b34a8c841b002a066ca9b815b03fe4a644398cf12525106e0488b1110e21c040ad960a876307bc0cd8097076222245348ce10f0e32fc079820b001a33ec082887908f63ac45588b8b16862dca1d8c6090336025c3c38cbf03de03cc105800d160a18fc5588b8b16e60cdc10983b119f6041423d8b3a83df32fc0f742ed8d16) (q (ReplayFast.packedGroup 6 0x2d042858ca5227d026e40c8c6d031a082c0059747002a231415d809b0f92133c16242218dfe08821cec3bb0eda21dc52c8a1b26e61b8c38b8a63121a295c61d89c1066e386c106821513aa413459b85bf15a623dc4a38985122e0cac31e86030aa2379446581450c41017e006809d180620640c6820b2a823d543f28bf9182e002c7e380510f963ca4537899314ea243402f83bd0dc6302c3708c6d19ae2124110c2210ec5017e0b2800b00a20e741ef83db069a3e0402f887287b700345d485bd0b7e16dc4368ac109060f6a1efc00d175216f42df85b710da2b04219926f07b72e4c3918e7d14ee2bec106821503962b4c94b43bd801a063460b800b00a21f2c105954117f23ca453489b91f8e1f947aa8819254a0cd41ce8ba9066e2e4c93783bd057a1ed475443bd885e04e43118523194a017c3e443b1ad1a22e4798439da79e1564568968c85cb17cc5ef418d8fc6314446f88f5073a1f8c3ae88190016063423182eb05ca358499f87051b7a4dc21cec7e311be1d7440c8d77113a49548e288bf0aca4c921b4c5230c410cce07b928284d3235c1344013801a4eec0098ba8855b184c205409d813a082e4738f6a813b082c37c88190fc21f04005809d11be0c14156809123f60b162358f60855b20643f082ad0df21f04162800b2d1a231419991fb080d0cce40c88c50fc20ab437c87c1058a165461490ae858b31b45f282bb002a5a341624305801a3dda173c603225d082e0068bf90df220643f087c100162f3c97b82e70be62f7c235820b14b90b9e15687e11032237ca2742c58a82165489f85f0855b1f846264259801a3b8408685ed20b65a3444186b5117229b460592b7168220a45bd95cb17261f2c3f08da9180508060068f7711ce0f920f7c00d0016340406b8bf10ed207bc7e3888c836b01dc5044019855a12541a9800b003202340da83ab04b20c5412f84290862384c0bf801a836b003400c800b0122125468d8319279e1a8c818401986a6002c24a8019036a080416242cd801a305c6088c03090658aa13bcedd1c42296451887a916f2300470d8b9083fb003460b8c111936300a0dad2f9059a0c1200cc0192d1a00343b4954106a612541d283dd07ae0eac12b83ad055a0fd41c2800b00a24f3c4018825002a06440fe8077141229bc6968277090606d213bc8771612098e3b6964883fb301413b8c0c836b0034aa0800b00a2229c60b8c1118065a9c6058bf91f8e2d844458c9b039629c47a48a3506064784199401986a612541d5800b03fa098c0fc8019086206d49e7883b1871098e1a984950756098c40f968d279d07f61a98495075621cc0fe82630ea21c043ac8fa3279e4dd42c890a510c10ab61568353092a0eac1b48f2b1a8a0c547a882c100da01a41708353092a0eac17392b126ce1bec6b38015104a4f3c2c8886086d30d4c24a82ad07560da40fc8315083a4be21b4c353092a10c415682df055a05fc1a984950756002c048808d04be006cafd42e784c6207cb0e8781279e166c3f8937485bf5a342f542ad855a4f3437d8a1c859b4be4160806926a90b16a338018855b0d4c6414293801601445f0863b22c50066214801908610a2619e8bec8507136c70b4277801a200c60b871f074a0eac46383ad129901ce3e180730f81082e2ca90c081bf037c06341ff918e335a0f7c00d136e55020f6c77917a1073e15d849116610676b87935f104e00520cdc0b50a5a149441c4105801a2b045de8c11028604fc5f640f7984615bc57a92af262a49bc9a540c186a607f455b83aa816f306c5f7925b208d025e006925b0bba177c33b867909e254dc0b1913f28ba031c0aa924f026204bc096829326cd010e19f913c8077425c3e2403997222a245bc400f95b60612006c00d0f0e33ec01d828900860304369800301821b4c082819b012e00e401d8289008603dc0078b8701ae26c453d8fa71f361a1c4cc90f4801f00343c38043016e1b7c0ce800e816f030436981050076066c27d8096801b00ec0cd8097008603dc06081cf020a1b4c05b8e8f2e2e00349638b1d2b5a230c93941cf99f61e4c05b404399ee010a0dcc00b00a1010e02180b6830b34cc31e86208087066c021416f8bce382c2f641298f523fd43d34043812e030476f86d30085049e438828281ef049c05b803b05120304093819b012e05bc08284750da604a407b8b73022e1e1c0c2824d17160fac06b8a7b037222c43438a510bce5ca42f541b98f0e00ec144880323763f0c0dc8993151238c45f941b980760a2423a819b012e10ec4d38a6f0812324c14f879d0f96430c5fb41858336010c04b416f9dbe02da094c12721ca02da093caaf04ee03041ef803b00722f5c3c98cfb020a1b4c27d40f7833603da092c9b314fa05bc25e8d25156615ea07bc0c116b2025c01c8bd7024a03dc5fa93910076531c144412581823a3c5ac40f781822d6404b803917ae1cec01d80f71336282c6db8e7281ef03045ac803917ae00ec14480d71f422e2a05bcdb7018200ec144819b012e00e405b878d01ee3db45fa8bdb16ee2ae44408b29075a0414af18125001a07b419f86392b5a2c2c9288b8f28a62d72092c0c11eda00ec1448b2b1ac62e3ca4b80d7136103de0cd809701ee02dc3c6803b05122ca443d88c71102030400183db037103de01c80c100760a245eb958316de) (ReplayFast.packedGroup 6 0x30146068b95067210d43b686e3078e31e443b8a5914c6286c4c889a513aa413448693771bbe16dc2df820d15a623cc4bb8985125a542473a81cb221d06ce005805119c6024c52c81b30c7e2c145fa8b8b0eda40da0d9c1ef17e606cc5c541ef83de2ffc5c683c704034fac68241ef8bfe2e140d9c3c704c634120afc00d010e09ac03e818d0416550404e8819001601445fc8c1718063f1c0af8483172607bc4d881b302e22ef412c820083670034241888d14de264c5c98c0b0dc62b045d48723066e02944dd820d042a0f6c56981c9252d05c60438819279e073cb46415f801a002c105818d182e3f1c04e8bf9010e20640af8bbd06ae10ec5348a75134624345e785f317be058413a8ba908de494420483df16c105867c0800b07ae0d2c7bd93cd1df6031c1d2837d036605820afc00d179e00341058bf905ca00340c68c170016082caa0808717f23f1c40c81710d0e4f3c462846d02be10cc1a68af50c022d820afc00d069a057c167801282e3003440c805f069a335c005820b031a305c7e38bf9010e550404493cf02e2004c5e782cf8be60ccc5ef4171801a20640c6820b2a82017c60b800b1f8e335c1a68089118a11b40b88086846300344b14171801a0d340058fc717f2057c2198f8d001a2bd47bb415f801a0d347a481cb16c20f8c5e785f317be4abc07b8c6924b9022600580512d1a0ec415d923f08661f1409c888d0a46509c3104087801a01f402f818d0416550404e8819001601440af8091011a56ac16788c50d0e021c15d8d6d0f861f1421988710e0a148c2a3923f00da33c409c80bd04620224a20863b075a18844fd89bf1a5a29cc710888d182d021e00682cf0016014440c809d0416063403e815f02e20c5404388291eed021e006808717262e545c193791fa209a2043c00d2a820ef487b8a6f132634b41f08c03010e2ef21f0d3792a290ef60068c17177e30148138b7c862b0034005805110320274105818d00fa057c16781712a820c541de863f182e2efc6028b7d204e2e521dec00d17f22fec5da8b7317164de4275431584160634005863b0c72057c048805f10320234ad5834b1ef612c20b8c00d2a82481c18a8fc70c7e30847108bb502e22e8218ac31506ab00345fc8bbd16f614cc190d00706ad0c569bc866b2b190b3e006815f0122017c40c808d2b56082c00584972962476c38291fb0a8e15942b093ab117217ac2ed913f2019088600682ce82bf2064b4688c502be088477a80148443003403e805f013a20642ca858f0f2a1f1443082e11e8d057eb4685e680fb017c40c800b00fa2f948658c6d2d1a4fcc11093cf24823632045c417028901f602f815f10321bfc3e1800b00fa2d1418a81f900da4c7483e8789011609820c3c99101262efc6028b7d15122e52049cd01001601446718355176a3aac5c5408bad1a2a7c462407d801a017c0af86ff031a082caa0809d00163634049917b20ca134c3b5808b182e300c5de8fc716f634545378993151201f45c9408b801a550400580512ac2022c52c8d01132201f467190f706aa2c145da8b7326b22e2a045c00d2a8254547bb8c231ec101f6924887280bf002c3f3805f00fa2c64424808b22f62d14284407d801a017c7aa81650f9606341059541013a2064005805100fa0c840c38bf9182e300c5de8c0b1f8e0b1421d86e314de29a453a8993134624341de8275175234ec23785b707b610245ef83df98460a7c39243bd801a017c12c8bbc830f0ef408685ed1ec2416c07686b5281a35a40c385e2877b0034aa083bd07be2964680884d297d0f7ea9e85f517e62e84a878bf4877b00340b2954100160144ab082c514de29a469683bd17322edca878bb8877b00344d18d2d13261ee421d83bd07be4b1c391898d10ee4fac6ee8bff0e1a46a21efd283184621cc31c8335254a1c9414f840923c61b8c8fc43bd887621b41de8c2309b61c9414f840923c64dcc8fc43bd801a002c02885bd0b7e21b421d85c3022e1c8caec887727d62ffc5d28afb171d0c8604e820b031a1f2c02f820101370034aa0800b00a2026ca28945720664f6430189b1177a49445d4409b801a004caa083211612427c1628a6f1a5a21dc3b68e3680fb003440c807d117e11b4770820b031a017c38387050fca1f2c04e800b00a2026c89f80130642403458084db1c6e0034aa08b090eda3a8c9b94321801a2fe460b8bbd27622d8204dc07d231e5b8203ec81900be1c1c382809b00fa1ad446290af279a17aa04dd2fb0d6e17aa03ec00d10a21ed4382870710e21b8402f87e71eaa1f2c0c6820b2a82027440c800b00a2005404d8c17177e3014606876d00fa2eac19f94fb14b2286c4ea93730b6e136c5f0926b0bbd01f60068c1709364f34598832100fa0ef4b71409b801a005442887b50e0a1c1c438805f0fce1f947aa87cb031a082caa0809d1032002c02882c514de34b404d849b279a2cc47f9832100fa0eb47108c0318162dec3b8960317260ef6072838102fe031a04dc00d00160144aa087cb058a29d44868a6f132629a4382870710e21b840b2809b17f2300c5de8d3b1f8e2ea41ed93c524a2039409c94a116c10b169628f291769026e0058f610f6a1c94580405f9eaa082c40c800b00be31b466b884904420b14ba3801501363c4c15d88710e0a053c21842c5801a1ad42f385eb1eee)))) (q (q (ReplayFast.packedGroup 6 0x142330c66100a1197e32f80508cbb1974028465b8cb601422a1c54300a11aae35580508a8b1514028453d8a7a014235ec8db0d7920b623d8cd486e300241b8400180022c9a1c3ccb3070d0ed61da8da48bab234c2ea4819a46630d240ac09114551ffe31f973a87730ee4a9547f1876e3d923f7c06b14311f264768aaa8f7f54f40c647bb91a2365a3dad6e303dd1eceb1781b28f635234a81402b805614523cac6b51d251e4e3c793668f23234c62f478d8ffa1ffa321c5b70c851e2e0128cb88f0f0f644f2439991a60e623c1c8d12dbd19f622c867c89bf00a426f476780522c5a3b1c027160d1d8603696848ebf4c8c147475daee253a21acd24916ad03e61ac80f88eb31c1459047578dfa34a23a8c70128110ebe1d7928c8e9f1bdcadd47358e6a5ba23a5c6fd28891c9e37f89208c4f1bfc41643dd87ba189a392c81f1629058e1ac816284071bf4101472391be3242020c00b0081059e37b81668e3f4b0416747139c76026a36fcec701391b767a6828e8db749dc5f846d3a0020a3a368d58d17e11b3eaf48bee8d9b4ee414746b7a4be07ba35acfb517dd1ace584809a8cf73eec173466b899a51b231dcfd105cd18de41085f48c4f04343134633878e4412317d59d1156200c63046298c660142313c257278e0ea44388fc30a1e50246e285f0863f18dc0284317821a416c614977104a65abc2f18317063e21c47e184d30f910ab62f788d707a62d347638fd10aa60eb45c8862700a24414086905b0d0e1a8cbb895e92856094cb5791a31156178c2368b8319c629ec19a94f7134a0ab4b19462787a62d342a98a8d220917d63c48d4d10e23c322f7cb95078e07ba2cec59d21ba20dc18f83aa8bc704341ee83a68b8321c4381825f0e0216e20f2c1e5197516e69e683aa81bf44fc06f45a1848a2802006c00d1789167e0068c6a8b2f003487f42fd801a0bf22b9c00d0d9915860068c408ab300346534553801a1c8a2a8c00d0da114ee0068e228a6700346b74517801a34ea286c00d2b9d142e0068a6c84eb003413a44fb801a30c2117c00d045d12ae006915489370034b584041801a010224bc00d2e7d125600686ce890700344e7446b801a3d3a231c00d1481116e00696a6885b0034b504425801a14ca096c00d025910860069470883f0034a37441b801a120a20bc00d2aa5104e00694a4880f0034a8943f3801a481a1f8c00d1c190fb600690c487d70034a9643e7801a55021f2c00d2895028e00680a287bf003492243db801a25621d8c00d1b910d5e00683f0862b00341f942e7801a2dea167c00d17f10a4e0068ac0851f0034608428b801a0fb2131c00d1751082e00688f083df003460b41b3801a2f3a0c6c00d17bd05c60068b9282bf00345b0409d801a302a04dc00d180502260068794810f0e64185891e80fb1874311819f25d9017e5ca863f1715012e07482ce8017003410581b30016098c7bb400b8366206402f809b02e2335c0af807d031a082c04e800b00961c147ca8b2080170034005863b069a31b4aa09747002a231491f8687027202241498c0513f634b40f7404b8d6a012c2c785e680972064105805f013606cc043800b031a19ec35a8be5013a43042f585952b5e012c2ba926f069a3da41be828f05162182167c4b12a62177a0d9c00d013605c41fa815f010e09ac03e818d0416550404e800b00a21e5c39181b3059e296443b93eb041601f4b24815e859f0034391800b00a2340417282cf17ea36145c742e5970236145d042cf801601446808a091322229c3cb82e5111a18fc3258649160a2ac45c587d924220cdc00f891714860b3a172cd011436002c02888a70f2e112ca69844f089a2a646ee87d70eda007c48b8a43059e0d040188b0715862e12167c76d10ee295c61d8a5f18e6275459b8ad304b309147928e390b0e20520d9c00d0e4655045628bfb180a30345d58b950eda1b8c19b887714b2295c5318a1b132227044ea904d187624349bb85bf166e0584224839d15ee180c2aa855b0e32083456988f7128e2614465832b030a37940a241618b7e16dc19b8eed041a2b4c4c28e750392072c57d409b801a057c043807d031a082caa0809d001601443cb816101364b1c39181b3158a2efc6028c0d175640cc5ca84350eda1b8c43b8eed14b2295c10689a513aa30ec5698409166e4eda0d9c00d0e4606cc00580510c7e17fc5e5800d0e465504671820083670034aa08bfb17e62fd4049876d22c1026e006809d0416063403e808702be05841359541001601440d981ef14b2295c5318a1b1a0230ec48682590eda35ec04d82c5059e1f645da94511742007c21d833f0776262425b8b370655026e006820b013a0634aa0807d010e057c0b0800b00a206cc0f78a591436340412c876d1af61b8c531890d14ae30ec1358bbf175640cc19f83bb0716275459b82450b6e2b4c5f0898504c6026cab592b519f90b3e006820b013a0634aa0807d010e057c0b0800b00a206cc0f78a591a0218fc1ab94af001a082c04e818d2a8201f4043815f02c2002c02881b303de2964680863f06ae098c1738b5084c7017c04e9283184615bc3d84259801a55045fa8c0d0c7e47320f7d6490eda53ecac041b3801a55046028bb717fe2e8c582843b077608020b0c797036605847b041b3801a09acaa0800b00a206cc5628bbf17f6) (ReplayFast.packedGroup 6 0xa4c30e8621081a16fc0e4808a881b1a2c50785a7036504f61ff818d001e2fc4167853f17de1a2c17e870b08b60a3c3e887cf0f9604f404e8f2315062434206868b1e460a4c0e28a0f14fa392420981b2838b07240e28c7488271dbc28c8d50881b0a4c31c86411146357c48d8957086605c44c4896b08fe07143c884bb07860caa09ec70b08b6003c5f882cf0a7e2fbc17e828f0fa21f3c37287cb086e1404209813c834f0d4c206413d859e07245f7868b05fa22c453e8a8115061ee4509890d0d8a04f403f89031312277c2d5851d0a3e0c1438c82050b4a05c422482132cf504f61678bef0d16064409e81a701f617ac33a85ec8a031f2c21b868b0526246c4ab898912d6064423f81c5104222c453e8a8115061ee4509890d15ce1b14300851d0a3e057c38c82050a02169622c834d1e3d14060b88405042633f221bc68b052618e432088a31abe255c219896b032211fc0e288211162101470843ff8e16116c0078bf1059e14fc5f7868b05fa0a3c3e887cf05261f2c401880b0b2e20343cd83ff082610dc31086390c8222bc4518d5f12ae2a0c219840512d624343c84437859e1a2c17e89c128e5104e236841f06a60c14206cc29021a309450e43ff851e1e6c29f8bef101a165c40588030e16116c0078bf1059e1a2c17e87d10f9e0a4c09c83ff08da11fc20f8d1f15b2248c0b884051302245432081c9089205a4206861d13f627fc4c9890d1c5e39d2206c35305262b4c50e81db0b824be21ffc139059e2fbc34582fd031a1f2c4578a7d14f62a0454189931382284c48683ff1abe3ba43b080ef06090ffe345829302e2101467383ff12ae3dc421988a30c0218e4573440582e20eb420983c30bea0b9a1ffc68b0002339c4ab891712d62b4c3c88e1f0c39003e167853f17de169429f8bef08ea0fd4167868b0e16116c14787d10f9e1b9414987cb134a2704391800f0f46202421b86390c2a228c219840c801f14fc5f78475059e1a2c17e8293051e1f3c3e88723116229f451889c1134a1b943d7800f054e19040c2840507fe14040d9472393822694345880b101a1e743cd87230c82255c4b581410c4a21b420844378c3e10dc973480990da186c208400f8f5e187415385bd001d1c8e405880d0f3618840a0813f18e91b3e4e089a5228a04fc4fa45018f9e1f4448b89570dca102420587a3054a0a9c0a08adb15a625ac26e8501129519d628886348b4b29ec88f453f8e16116c3e588df093e063477f84a31895127e16785f3036510de5f8834502090f564e083d50a5a18721eac9c113aa458c1a28ada8743191413442cb906658742c783d48383008c1a582cb0382352473b42cb87420b2a1eac1670f025b3c7a343a1916e22e473b8511074217c2093c7030e020d2c1ec9361278e049a165c023069607064419195118a4c4429f8014804720dc5c588e70046065e40f8ea48047002c5c28171004631cc52f81970aa60b2c156419782e22e3c0cb8b8d0eda21dc46d88d70bf22e2c1ea8b94804705c45c78197171a1db40118a5f03822e5415683fb91ae21da0e0c02314be05c45c78197171a1db424f83fb02e1008e0cb8b8d02e210dc33a83fb032e2e3421b8675146a07040b88b8f17221db41638023093f21dc46d85f917160f563e48b8680472e0c0dc8b8f1532296452b8c3b00462e049638d71149641341ea402391be008c2d2443782e22e3c0cb8b8d0eda10dc24f8b9511ae21dc52c8d010d9d127e0b8938d242910de0b882ad24b644120e0c197171a05c433a81c107f7154c165c723220907060cb8b8d0cea06440b881c1118e236c5c5872326c6289424f41c1832e2e3433a8b8308e606e40a08b9102e22e3c3b68a9910ee296452b8a63134a27044868199086610dc21c81c110da16dc2df8411170e0a9c9598bed17161a340c241c1970610e421b89c1032e2e3433a81b9172237745c78a991496502c1a383fb17da1ebc3128803190106662398141081a102c25b84b905960a9c4368347038206645f686248ceb2e440b88b8f0eda2e5415688d719c637c46fb4197971e05c454c81b900162e444208b831072239c33a8b95055a235c6718b850ee621dc6828a5914ae298c324864b1a0230ec48692c50faa255c0cb8c6e900f1bac0178808858f1bac4038cd8832f260c4a886bb022e213473a81cd00f20cac0cb42238f1e0cc4111885f058e213e1148be8858f0c64163484d9c3a50945c0467590722e0c0058b910dd606e439187f31d321facbb28b8123ca3b8c33a82ef170e16dcac98b670f1e1e4c39c86fb09e921264e093b314960d0c5f6807c90831da441c483b8c8a16dc68089c125a520e65c58837a05205c2418c5b72396470a1dbcc2104c60edc173482f8672595a093c6f7024d1b3e0dc800b19ae239c0da458d8f12095c2c6431b9c560c6c41443eb87d65992253c705094d0e0e1eb838286e31dc41b840018676000203ec86d00f91ae6a128a868d031b3c82243e587ca5392039cbe500e5013e380804e86b31bec1ac46098c121a0231ac6090d71006e304801a8a9718242a545478c12151a028c63500a118b631680508c6318c4028415b82b601420a8c15100a1198e33180508ccf199c028414d829a01420a9c15300a105660ac80508ccb199402845398a720142357c6af00a11a7e34f80508d371a6c02846998d32)) (q (ReplayFast.packedGroup 6 0x318c0b683558432257458142fd9dae18a2165c00f0f96479422d413d9f8615ccb0a405d8a16416a007c05d17de003c118867505961f2c09e421f984613c49248c23250615bc30495570302089406f413d83720b3c04d84a303de18fc17e821f027a1ac41aa878f05160ba489f96012e451ac6b3786b12a6e44fc36246b19d9a22540b8841b0aa6239209ec13d02bd0b7e1be838104560d5a10fc1b90136128c00c821f0f1e0a2c1748fc3279a1ac416f421f859e07bc31f8bf108760bf4173867d02e20f0c6aa8205112a06cc10f8785985257fc82d467d9d1a0c12251c8df0fd6128c74c463787b249b43c3458f836617cc0c642cb801e026c37b805d17de1f2c165878121161c9440f961d0c6e163c815463790b221841408d7e8597003c04d805d17de1f2c1af81c104c3059c37b878121161c9440f822504c20b2c189902b10c1017602e82308a930c7c31885650a9117665278a510d5e39322e5c78f05d1155e17388a704c6107c12185568b170d4c50e966f0b4a07dc21b964116820c7a1b5ca7d1c920dac768455784c60bf41db8e5486d71ddc0d942e98dfa3bda079c30301e50a2e37d84f10e61087e300815e81631bdc3c296ec80bb003c1478675043e04f4145809d0b2e0bf44198a83121a2a0453d8a31134a29f4728815f0136017405882e917e10d7645193df27290ba650e810d28b902c60f782fd01361f2c23a80b10ffa3ba40b88435000e1024114829f17d21e3c7be40b18136438c2ee8fc31906038a02ec2fd0136229c167829304c6107c1748bf11c3a0b9c76d81710aa63fb49058de919ce10d459b92b5215602c412284b708121e8c02e832b0366155c4c08b23123e1a3c2c542e9914e107c13186eb03de0bf404d82cf05261f2c33e81710aa6339c95a8c6300ba0b9c2a6909d272a0a7c451884f1dd10a2e09e815f043e07bc007809b0f961bdc14587812d761cc2145c2e90dee1f2c1ae86770cf21e043c987311b6e13c42ec91d721060a2a1aec2e90f96228c771915723a21772174c0ef0f19087e0078675059e0a3c14987cb0faa1f4c10f8639110e18fc32889171262257409e82fd0b860a3c04d829302be18dc0b882e9013a1bac4198a7d14f6264c4dd80d717e22854524836b06ce098c10283c306a6225410c81db01c6056c2e542e982be229c442820b1f5e1e048458f6305d257ba10fc28f0fa61f5417e800f0136170c33a82cf05261f2c09e815f0c6e05c420d891314de29a44c98ce110120b9c3c78833013a1bdc7d7908b0f261cc4102821f02ca13c41b580a706ba245a419cacb1e4611ec1ed4809922629a4670829307862ccc6aa83db040a3c8c845809c8c6f06cc453888504160a3c76d863705ce02742cb87771d1a098c20f83b71e051e463c787908fbf045c00983cf12d20b9a31bc16721163ebc3c086368f2308ac6bc8b710e711cb611587fd2bce4f7c8e2472382b6031a33ac3050cea003c04d8335021a1b16a2e88728d57345c5cf4675893e063419a800f0136098c13a83370c4205c2320c4f31ed21cb431bc22d1bdd1886077887316e2177a30ac33717e20064131405d80ba1f7a2fac89501d1178e719896f1fb516ae2cb8e7e8b4f148c31645a582b61bec439453f915a203429d4119a66e07dc08c453b873234944b5451d811a046403845198ede06ca280c171052622b46928501100620340e28915080a5662280c39915b222b2268c2a709f512ee064957a886f1abc355801488270d2c1ec8829063638ac0868ec9159d003e24f800e87ff23ec56b407990520c6c2528ec92349003e385845b031a0a3c29f87d10f9e1f2c007866500f2177420683ff0bb510363168db300a10ffe8448ed72bfa18c203cc665114610cc1478d5f272a01e4045815e85c71c0c38080e2854705c41318553250d022e33282fd17de1b9438582cf052617742ed81b320ca13b4316853b01c61aac357801505ee01ec04e8d691e461dbc6148a8319a6107c2a9890d038a12e203dc7032aa101e617e8bef022e01ec236847f08fa107c03c82a314f901e6332828f0116027403c8f22854705c41e289931c92462414981b3011602742cb876f145235440338b22811728745d987030b821c04355815b1b4101ee0b882cf022e19945f78f71135e338445780798d0e14ec31885631f1d003e17e870b08b60a3c29f87d10f9e0b3c3e5800f07fe01ec045813d05ee00545f7868b08fa22c453d89c1031a2a0c4868a3114fa264c5f8828f0dca057c03c82891abe11641a68f1f1dd20b8c038407982be2fc40c6828f05260d4c216840d02e201e41d6902281170b3c5f7868b05fa11f44588a7b13822a0c4868a3114fa39244c98bf1031a1b94149808f027a057c1518353081a05c403c83ad07860b9c31b809d03661dbc51482390bc501e64c986e50002339c480891712922b4c0458078881b0d4c22c84d08547057c0c68bef23ba0a246af8459069a3c7c56a92788513098c345829302e2154c7ea800119ce2b4c48b413d822e0c12045c289137501e603c87af05462b4c0c28a45137501ee1ff870b08b6003c5f882cf0a7e2fbc34582fd051e1f443e786e505261f2c09e852b115629f453d899314621ebc03d86390c82228c6af8901123610cc0b8893312f60aa4002833b03be0d941b583c501b901ee147868b115629ec4e0852b00f6) (q (ReplayFast.packedGroup 6 0xb84227886d1a6a168472a40338f96003c05283ef0a06116c0dc83df03de0d3420f828f17de07740c68263052600cc34c8e310c6218b404e8597159629f453d8e491a024b6469a8a0103b63c940ad876b1d0d00ce3e5800f014a0fbc281845b069a01c401980c907020d3c116850b023101c614787cb001e02941f7850303de1f5422d81b907be0d3420f8bef07ea07740c68263052610cc93785b3025607cc74d84c90aea01c404e85970a7258cc596815b0682195421886311a6a349c4b982f7055107ce0dc841f17de0a3c2b184ef00a2056c11282032bee422c11c876b013a165c4f3412ba4de16cc0dc8bef053e1074038856300a101c61478e9b0aea02742cb85230dd658f456540338f96003c05283ef0a0607bc22d81b907be107c1478bef03ba0634131829303e619545818071053e04ac74d809d0b2e1bacb198acb006229ec2608a3100661ebc291805082570a3c28181b907be01c41a6841f085e00cc0fb8e8b23ba349c17e4033869a108c0a9815b02b21bf4112834f00663cac15894bd06f604ac03785af0d361b5a217c1b917de098c14984c10df6133c26680311af20144b1982f102b202743c08c3680e30d340dc841f17de098c149842900e210bc8ee875702b613040189633013a1e0474d84cd2e7907ce3e5800f014a0fbc281845b069a06e417081f3085201c421791dd0eae142e0a9815b00de14e42d984ef0ae907ce17087cb001e02941f7850308b60d3414f850b21163a6c0f9811902a614a6aaf815a8a170fbc0dc83df03de107c1478bef03ba063413182930a150b863e5800f014a0fbc28181ef03720f7c22d834d083e0a3c5f781dd031a098c14982e1045a0bd4845829f0a1702742cb86eb2c662b2c5968341068629f453d844f13da28c469a85d70f5e272c47985292419140e32f8d5e87df02941f781ef09a7496c00742e185c20cb4ba744cb8bf606ca1f7c4d307de2fbc0ee818d0c8a0a3c03b88850b6e02941fa82930f96107c1ef83b70996165c3cd8e9b09b6140c69a8505a5b2113c5378f4913da05b42eb4503901a2b64623869524c9132e44283df083e2fbc32287d50b6e098c14987cb09962cb4456809d089e29f453d8e9b1a6a27b472889c12766136c4a185d7022a2fb490d44d387de2fbc03b81dd031a16dc131828f05261f2c26985970f32059c579817089a701dc1f78bef03ba063432288850f96134c0b3841f07be106c59644d387de07740c686450b6e02941fa828f013a132e5f787d5110a098c149841f07be2cb4456844f14f634d44a1884887df02943b4800e86ab02ac2eb43018bae132c3c5422389a64092052c2230aa605c41318bf108de07740c6828f014a116c0f7870b01ae26c453d8301037216dc06b899b0faa1c2c21a826308de0a4c90582390e4a027421286eb048a16ec417898f01b20d5453b430183de098c1498bef07be0b5c56589931c4d029600787cb11da0294165c65f113502965f8822302e210d42a9826308de09d40ee818d051e0a4c3e585b70a060b2c04e86eb0ab2145c64b882f1376010c8e08a27131e032406c89a701f6091c12280a5080e102410282db02721e7418087cf0e221e2c48a87450a0e247a180c09b0f1e0ba439988710df6031a165c50304d607740c685b717e2088c0b884350aa6098c2378275001e0a3c149873b1d7e2fbc1f78fdd0b7626ec8e08a7b131e269c052840905b60c043e782ca87df2fc41118171086a098c2378275051e12ac3d09157081208141f789a68a0707740c685b717e2088c0b8843504c611bc13a828f05ce12ec281809d22ae0814052898f13462bb42dd45038dd6564a25dc2e7031a16dc5f8843504c6026c2558fe28447003c11193ad08b50b2e2058409028204fc3ce82a5122a22cc349891e8447098c5f8846f04ea07740c6800f051e0a4c3e582232116027416586eb05ce1e3c6bc93ad05d21ce443886fb03de136c21d85030372239c9d486450b6e26d428b89bb0d0e27a44d388c1117a175c20588bb0975140e0f7843b051e0274375846f17de0f7c2cb8acb1b8e20c453d8639134a1a6420583ff827218c2111c22b05ce2fc40ee818d001e0a3c1658223249238c2165c26308de027421286eb2b2639442db8a7d03724eb45f783df1595088e3c08a4e83bb003c3e582cb03ba088c37b87811e6a422a111c1dd0596003c3e58223066a09d41ff822d044a4cc487184b087ff1e441f8926f08aa115c33684f30d5a3eca111c28f013a07743e5800f04c60b2c8f281ef0fa61f540d982930a162fc421d85730f1e35e476d822b05160ba425980490026088c05383ff04720a5c19893d687ff11bc3758d711336267c4d28c73081610243ce82a50e9a141428183fe8ae7098c237809d05ce0edc21287770486266c78089a52a35142e04e81b304c61e4417383b70eee090c3b4809d04c60a3c5f7841f0b2e3c02111c46f03b6091415380e9081235744d383ad1ca235c20eec28f0f96003c13182cb23ca07bc3e987d50e160a4c0b8841b0aa60cdc0ee8bef0372239c3b48bf108ca11bc06b899b0a1629dc102908b013a10946b882e7048a1e3c11182190af201bc4af81651235142e5f88293131e268c2058409027e1e841538b0315a6145a0eec263066e1f5438582930f9611ec28a88cd14922cec16b820503ba3944845809d20f6) (ReplayFast.packedGroup 6 0x4714796837d06f603c4037822721a90e9e47687ee873f20241cf86ab02be0f3c39682e6873f50b4404834b075a0e7c43983a705ce1d3c9e883cf021a057a1d3c66510120d2c1d69315009219fc22c91c50a721784797906509da4f3431683a704a610da29cc34b1a8e1034188853901d119fe404834b10e60eb41be94230e8d0e7e404834b075a19fc07880ef02be01241e782e7226e3ba41cf8459270e36e41bd8f5d0e8e46cc28ec51d00350e7e404867f01de057c1e782e701e20d2c1d6839f06f62a4c10e883398fe01ba412c23901461dbc721439f901219fc077815f079e0b9c1d691c51a8e20942ed4311849e0c441cf4825869613b463f8af9049e0c461d38295036e0c44252467f86960eb4a7a837d05de19fa404c013262a0eda3fdc45f1e351a361dd95808ce73e646198c1a89770d7c5f78c7906da38bcadb8337040a2dfc07c8bac88f31a2c7314477822a0372196c68d12d50c9623b8478863b01bc77485dd0312228a17ec797001e0a4c3d383250f5104ce23a88b3063a29ec1508a3128f104163cb800f0c72197c337818d0b6e041404e882517e212ec339809b09560bf43c482e71b6e06cc23184e51442242c2eb80c9092a04340998dcd07b205c217ec4bb0cde0cb436382fc865b12ec77387fb0cde23b4433832d2ee20bf2339c105013a3b9c3fd867311da202225dc105013a3b9c3fd867311da12ec404c6f70f431e046cd44bb904a041404e865f0cde3b9c3fd88ed0f4206342db82750f2e12ac4c6898f137628cc04d826317e2003c149835f1012154c81d84bb100620840c8812889771fec476885f066212ea412cee70ff623b49fd48098ed61e2474882e68f47505421692be820b2014375865f0cde06342db8ee7059218e43cb800f05261e8c4dd89a714661e9ca3c852d24b62fc423a831d054e1a5408247af8ede3d623d1cee70ff623b49fd8ee717e20ce43d0cd7502e11e6e84b862c8f33240450142f39136227c179862d0c623234820478d8a8618b23c5c01d1f5632940358546820b2fc4147800f0f520a943d38293025214ac0828439219e13ea3abc78f2cc51d3698985e68e971b841d887c28a5f1eb43d4880b0a5d1d1e92493af01d11ce643887070e0a577a388c9a5209e19242df8613122e23ec208c2a708211bf632296c28d8b054c3588fab02b51ac62a287050f81122e2458811048e350a356c157185a3802350c70314b515d628885748ceb035c97a466b9e4a1d1c3a282471645190e569914111f518ee86582c28b5f5dc42d746298d0e16beaca90b68b433d2c3288a108aeb16446d844ef8dfe20ac27745738f8233bc29e806e85875dc416143ff87fe3c2a2b3c7150e3a1ba416c87628ab3041c01f85ea8a1700fc083414d829a18c2281c8352ba113be2a187c089b31bdc6cf43cb80de054c31843198a861a6c316430d8a7a18b20cdc15300a102ee1af83cb0c7502965d58019177d023e32f862c80675864b6483a4801f00cc007828f0f96023c05d845b22ce07bc3ea819b056e02940c642b7a0b617740d190e30bce4c349cc84f8814b0a3c019808f0176116c3e5800f22ce07bc3ea819b20b602920cdd16703de02741c2828f05261a1c35197710d322fbc1ef85971e4629f453d8e491a022704269818d0ab216dc32288eb0936458c30e849103365dbc0f3830d063252643b582b689a71a842ee85db21c635a48a395b0899f1bf455344cb82b618c2264c8c11e82209473b44c1a0b6068c9f786d888b7003c22d808f0f96459a20ec66b1d3502ee3e5800f006602ec22d841d0dee1e040d1842f90423e0c97480150b624f94430441d8176550c22d43d5834607ca170c0151042424a05dc7cb011e459c007408f8066003c05d808f0cde0b821d5d25b17e10c762db8475116629ec4e0864307a9023e22d80bb0122023c019800f228e1d72170c1b3012206342fd8a0502bd080e23f820285530f64934420388fa1e7a05dc6390066003c3e582a90d921b1c05d865b0cde19b4998845b0a96080a158c7812c42422a101c1ef0d0e0a3c35197710d4a2fbc1ef832d03e6218c433809d0b2e0c6418e876b0dd63c8c53e8a7b1c9234043a28e5909fe05c45a485ed04064f3205dc00f05521b1c36486870c7200cc14782930f96063434c86a32ee21a942db8bef27561304773867305920cb443188671006208418c831d013a1bac20e833507560e8c08680bb01361f3c21740bb8f1e0ac418a80bb05c113063e593ab17de00cc147845b03de0f7c0f9809d0b2e3c8c24d8a7b2ede0c64a27442f89a62fc423a83d525c9108e9c98910883b26ec4fd861f0c3a04e43cd92e708da11d45f8835323710fbe38084d885530aa401982fda0b61252170d1c51d750ac6101874b062907ce37b81f2855300cc00787cb0cde19c4998845b20b617ac2f381a3291607740f9c7811c99077627c8d69112a177c1168b3c825739dc2b340a58996057a038c65d0cc201ba033c1590d3e18c2019c0a5001e00cc92d845a8067098c019855307de06e420f828f17de02940ee818d001e1c2c033925b03dd019e0b8833705261f543e9841b05ae145452489932152019c06c8afe80670fbc0dc841f051e2fbc05281dd031a098c00782930f960d34281845b03de0f7c01986390cba1984937806f045a422c1c0837b013a165c06483ad165a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ba0d3c33b0de90496230843d016201843e4863301162ac45fe8bf50e3e21dc52c8a5f14ae298c696899118e6338461d890d23022acc3c1807f1312121c3cb86f9143a2e840d3833708f6557409286cb0655121e38f8bf517fa2fdc7918e0f1dde1a1c27f80e71741118604587f306bb19941ae40e7ac822872058c0610f92022c37b87f31f5e1e0414584590da2000c05882e90f263ba4073445981161e043f9828b115110f603087c9107110363f991571f5e199445182ef06390ff60a09546876b141c293892a8117022c1d8c7c911be27c477f432f865e5a7214cc20d15a623f44c289331cea0724994402f805e23fa144c8af115611b44018a7882fb045c18a40c180fe3f9205bc6650fc6228c396939481171f24243808b00c21f2406080b7036605c404d8bf1059e05f41d6855307860f14173815f07ba30a4086905b013a13fc2cd8635223e1dbc37181bb14fa36bc1d4417d80c205c45f88339086a1f2416785c302fa0c14614810d20b6166c31a81af281a03241b3898f19c2447a137c3dd02bd05f63458bf108ea05c421a8f8b04c61cdcaa78a7d14f62a0c67c8e510d9e24340548477215605f205bc5c300c21f2404580c1051218cc13780b705322e145d78ea72a9e447c5a98a7d07ba3f7a1c4d3eb10ed0a6603087c901160304319826f0bfe02da144c63304de02dc9638e2d1f1629f453d8a831326394469689a5121a180c43b86d10bfe1d6c5c28bc9173609ac5f584352a0a0aac1b3910f1e6624d4195426f8c661a2c558824d17e62ed45c585cd05c610d443b8a5914ae298c4d28ce1121a102c15584b90286186454b843d1fb9030604586650bba176c832840c816f2ed41718dd08117221405b80c108c2022c50e893f0e0a1e12045c06101160304137809b08c2045c3e482cf02e206cc3f1855304c6107c75883371ca629ec11c82890a9a4e5418e88a3056a1d2c35589dd0dda0a643b7809c8533418482f82e7040a2fa2144c55302e2098c7588a83121a339c19b8a7d13261b2c14985c30512245437083b1157e33bc5f284a7014d09be06087c90fc6022c030863308c20a64137876b27d60e2494842e397e61de45e3426fa4b221dc7318a57100633845f288af04de11b444b881c85331a1c34588530d261a5482d807b15622fcc5c5928917422fd443b83370dc6122c52c8a5720be2634491820d15a5069e5c596f9174203f419b847b076a29ac2a08ade8183022c03087c90b86069c0d9809b001e0a3c25582cf08c2045c14c8a1d20b630a4086859b09aa18d4060842d1f450a660b8855304c6107c758833714fa29fc5418993121a1b2c14484e30a4a16a431e855e834f022c03087c90c6611642308299034e29f469688770bfe1dac9f58bcb00f6041c28785112aa218d41719142834f118422c88af08da0ff450e905b1852069ca2d43fd811611643e480610c66118414c85ff07f901ee2f385eb0a1e01ec89f429997e62f1c3bc88771cc6295c14c8ce1115e1d1c23681a688c31f24182445980c21f24319808b0d0e1a2c4298bf30ef221dc52b8ce118761164774867902c611844bf96f888c30d4c50e846105321c2445684d508da17c48dc81130035118650e8bb30e02124424993cd27e617c222cc7c901161a2c5f988530ef21a1c18285dd0bb6416c33784608117221405b87c90cca1e6c357843708b21a1c276809b001e0a3c255874f14fa1ee4182806102e219942ee85db01da136c24c871b08664e5410a854d01151d3e45588af0b2e11b43a7841e88b3199415d84590fc614f49cb44ed80c21f2431986650f361a1c88283050bba176c07680c9093210cc9ca84ed01c601ec3c2971114fa264c696836710ee0cdc727474f8b8228723a3cd8317411cde15182632e62263a396c53d00a21b16362815910350ff61fe8bc68e530f4c676471d91c2285a355d06525261f1a337c2e30bce1334aa843a78bb6342c2798729272d06260c4817f0a3a1782030ccc300c2471433b9283074d17365fe847517690e9e1828061074e47122a0d04d11a914e64cb871c8a3b0144844863088bf117cb068bf6893334dc451439f90da188a030c5391dd201843fe86770cf219bc35580ef0ff636dc61184f7073e042c2e6439f8e0a206c7d4933f0a820abc00a4061a85a01821b4c4990035018629c87fd0cee19e477486650cde0da41cf86ab022e03bc79687fb0eb6308c27b851d00c221dc7168a5719c233d4821406197fa2fcc5d08b73176a08ec030451d869a3da428e87608d5714e4337830487df0fbc287949b0a9511865fe82990f762e8222fc68b2b390da61b484610cde3ba422f8f2d060919fe39b85e088c34eb4941830487033dec77d838086d319fc49e846104c6399ca1687e3059e2fbc35580ef250618e43328ee9112e3de4758868b05ce29f453d8e5113820da45f884250dfe205c3e0906518450da61a682b50ec242fc09c836926e11aae33f8e67060919fe33f942d17dd19fe9d682cf0cfe19941318eb114fa1ee4230800f051e026c1828c23262a136c1738f890d0b1df40d9467f8d560e7c94182cf04c611ec33f8eb10d0a18c2355c26308f61a1c45782cf073e19fe541890d2506057c0e584b9086614e645196951a6d0e7e1cf93ad06090c461a5821d0621116640d9370873f0e7c33b9282873f0e7c404834b075a) (ReplayFast.packedGroup 6 0x4eb40b88553086a40eca8283fd1ba604a40a1880b139103f607e854d0822123c0a04411a75a1f8c476925b0df2332444d84111dc6128c773448f891e153407e93ad0aa61e5c003925b1c5a4b1c2a084bd17462e745d286e31cf11506468855314ae1efc43b85f927d62f2a25ec8d119c230ec0f497011a4a2acc3c197030716248c12287430e821cfc61e8386891f03f4230c7e3102e1bfc3e1841191da23d44e394cc83d323446708c3b1566123a07ec0fd0283001c9a040fd8822153492d8e2d000e03f45ce8ba7174a23442db86eb159629f44dd93ad258d03f62ab84610fe610442a6925b1c5a1aec00388d1275a4b1c07e88770ed605042db85f910963954b808a7d132626ec370873d0e6651f45dc414195522f745d88bdb170e31dcaac84351fda32ac72a8a7d20f604fc0a08143048a190c4a940fd91a238b452c8a57097a03f44c88ce10dc21e3cb8087331c7e40fca1540fd91a238b452c8a570a82338461d886b15665c046929703071647d471f8de1006e07a4491926701fa1bc447d4557800e13b4208854d24b6001c9d692c70aa63b7471688d10a821efc2fc88770bfa16dc26a8baf13aa26347ea8435133629ec4c786930d2a0d9cb8080d113911536476865f05e71a6417945419c5a296452b8ce12ab25c042db939b1c7d104692d8e2d000e4d0447684110fe61e04283c6f72a4a3a6a208c223000e4eb427688d1258e154c2088507132221dc27c85b70bf227545e486e50e1a1d7c5dd4507a58e154c83144f997b21de45e144ed8ad22e72208c3bb11a21cec52c8a5719c230ecb808f8b1a4a2acc208886b23ea2b7c37289e0882310442db89d5067e1b6a208c9a517ba2ec4406833f1246275461e86190821088e47693ad0cbe1a6404584ed0446179a276cee30ff113569818b8c897b296452b8ce12ab222b42db95892855128e1778cc70f8e5b542a3449991da197c47a42bf8dfe205c3f188ed219633bc77388a5272a16cc15f84878f1217da230d3ad0aa5117e5ee86e517b11176ac7863088b30eec5d6443d87762e6c3bc8ba288331a6482d440d86a64d942488a0487630f141e1815f062e0b9a1d3cb6b062e2d421aec729062e3f4216ac2d516b90c76349857f0c390bae34c85e685ab0c5c5bb4289862a00ca12dc4bd05aa12e2126c0f3159508a6248842d10561444672872682c70eec6b841398d3e005205bc1510c6102c65b683171735029e35d8c52811f337c5ce8a7d1a5a21dc24a83d1078e2dbc39a8b8681171a6404740078762001a030ca1b1f11001e00387c9082d001e3e4808b0946001c5f787c9059e01840b8808b014e1fa47dc86f901622fc419c843508ea02dc88f8a7b134a102414f87c70f86331c41e828b0e6213cc2a340b780c2001c0b880b117e210d419c87c90116029c37c87e917de199420690b91dc619fc27880b721060b9c04e8475084a155c092c99b1006269489040b78df21fa43c7879321920ba40a895f10c624bdc4ad843681631f2404580a70df21fa40038bef059e01840b88459013a02dc50e8263066e1fc4173878f21921cc411484f31dd2501a053c00717de01840b8800f051e029c5f8833908ea02c404e85971d3e1bac7f6856b14fa26ec09c85230c36199402840b1800e029c5f88bef00c205c404587c9016204941d6855307861d941734125859e1a2c37b81710fe63ebc8ab8781040a367c2da8475086a0ce41b293bf131e0c8c67091ff10c102c6206808a814f001c5f7828f001e06cc3e482cf00c205c404587f308b202742cb86eb0162226453e8a7b1c9228c43d38523024a1e3c053828b0aa60f143c2815e824b001c04e86eb00c205c404582e70eee59c43a2826309fe0d4c6148b4919060c547ed40a7800e2fbc3e4808b08b2165c007828f013a1bac16787f30162226453d8a310f4e01840b8878f05160ba405381250f0a0c12092cbef11322a0c4868a7d1ca2264c149841f04c6482c6738337048a1b2c5f640b186ba022a04bc339087e05b41b340078f92001c058808b012e237c3f58e9915e23ba433b82ef05d616d444a886309f2209cb4680152ad23212058c08b0dee001c04b88df1f5e1e8204bc7f30115001e04b843d01621f24092904701161fcc03087c90c66058c4c78a5710ee1b44182876b000e377c14582e9040a44fca2e873282c701843e4808b02c61a2c670911f08be3e2c37c862f168230a4b4441638c6609345da871f086a001c43b878f14b2295c4c88ce106ca117c10290c8824b025c21e808b0fe602c403087c90c661c2c33288a308663b8c092825b14b2297c531816313222694639890d17a62f04a8195b7181e1dcc6ef90ab04d61e3c2ed82052192062428e8c1500de04e440382c70592103c49181df1c05096e3328877060a1dac685416380c202c404b866501161fcc4518ee314ae33840b186870d5e10dcace881b0df21f0c157831c82c718c4316817f27810496030809701161fcc33288a31dc610f43e48bfd176a17342ed8007032622b427895671f36434c912868702fe18c204bc125208601843e4808b0c6602c42308125012e295c67087f30d1622bc455825b08da200c37c82892d6a1f0c677939508ba106424340978fe621dc182876b074e0a2c0b1878501c6025a12dc25b024a11843e488990db9096e09280b104b5121e7d98f090f1e)) (q (ReplayFast.packedGroup 6 0x2ec5c38bd917c233745ed876d05fa2f8c473846119ae1b6c06b8a5907f511861e38b8685fb2f6c5c38495078e001c5f088c90eda2aa435d8cb714b2297c52b8d0101ae0d846398ce1187646745d88bdd151e0acc60f9321173a043423042b382ca23e42298f550d32341436282fc8177001c06880bb0372002c76e82b3180a01dc26088d70df91306003802329560ce400c8bb68567034405d800b1dba06e42db88e700464a7c24c8077092a509466b8553258e1b6c8d084410ba620ba05dc0bb05650c0631880fd82a63d5436240bb893202ec46489068177034407e929f0932130481b8a5914be295c06b8c7319c230ec24a85f90db62f4c68092d7233a4a7c50d8d7b0dc62a3c60f932117360434206841101760c02260c5f9179511865598410860319144648cb71b0e296452f8a570fb234046398ce1151e2acc96c8c1e81a3001c230829303de026c0b8818d098206e400587690c8a16dc007828f09562fc40d98463088222445378a710f7227b438d87150bae083410a851f0a3603640688bed0abe0c02260c00708c206340b8809b03de12542608263066e13543c48107091e00fc00784ab08220f7c37e44d58136130417384a3800e098c5f781ef0526128a260c007036607bc14983dd021a0b9c208877d0c8a0f7c62244a3883e2d0a230c40708c11266003872088c3001c24a86bb08c22aa45c38bd917c62f841e388c917861de465b8a5913220d8406b8bdd1762123c49f952314ee2e72230c007092a118407e83c70bf2123c5e88bc917a62a945b688c90ef6084c6f58a59143634044c88f1d233a4b5c90f96b3122a1d9c51c448f902e1e2431386a10b5d1186003849501fa17e45e88bc90da62f4c03b86e51192386c5b6878907ba041c5cd803f066e1bf4208c6990bd5101e473819687c3001c602807718650ece405852b1a7e32243d3426f919e1a3c4058e62830b16f42df88f712e22fb4137818484f725b413d43ab92462b4c3cf43a7863627f4715438b886e0b52196d51f10e50bf631c863085e7151418f42d58f1a18c40ac801485972edc5d88dd9175d0a463168631168255ba11fcb410c5908664ab891b064a25ac4af838b047e0862099d04d0a262752014c7af0365001e0998007031a00a424f426f8d120cb20a0c6a70d5239dc9f14133800e3d84014c71d0051041623d8a5914ae275437181e88073205c58a40278d1e1a440134029800e00a40c68039093d04060b88bef059e11d4001902104dd00a601c80071ec1009e03f81c51312096a012c029004a009c93f8a9881171d6400a4043883e22b201cc00711da010c01c818d01161f8c08093ad013605c4230809d0dc6496c5f88339086a05042db8f5b10de0b9c67583171ba6057a045c007007206345f7804311da0a3c0828291013a165c045925b17e204cc34386d9092a074c69b91668117001c0c6808b07550a4601c8bef051e0414003818d00860b2c2db925b17e212549d683dd02e20b9c1489169013504ce2db828f0dd611d4007829302664b9c4598647068a0d1c53d8a3105f9022e147809d0dd6165c00793ad02e20ce421a808b0d32148c82d87a702be593c51942cb80722fbc147810511da0bca148c6e51fc1088e1a987a28073001c01c93408283197c34c84c1114900e60218039028217e411185fd02024eb4468829107c20b2c13583c710ee0b5418b876d16b50a460218039028217e4111925b0932234408093ad0f2e23b452c8a5f14ae298c4c889a518e633844868ab305221e0c8c0896b12ea2e141e383a708ea0afa1d3c991199e286c2fe8bb7299a1db437183a70866023c1099013163d0b2e26a85ac857f0ce421a91591bbd0a4646895e317722e3c56f88ad05fe0aaa111c4610071050608093ad0f2e001c5c388d1078e2f641118bdb19ba1db443b8a5914ae298c4c889a519c2243492d8bb108ea0ce421a8ddf1fba3e6ca8285930281088e003810117b24eb45c382bf2e8a42b45d841018fc623b4080414188120d9c10680af0c3205a465d408f93225bfc4ea4039828223b401c87f30596023c92d800711a2088c9d685b70bf2212c36d8e9f14f62f2c5c286d30dd63f7213ccbb90ee62eba111c8d10072023c92d800717b631dc66f8a7d1a5a4eb45c383c710ee1dcc5e1412987a209e2047c78111da1fcc2834039a4b6153401c8043000e23449d6808f253e16dc4688edd0bf217f409485ad14b2088c5c88fdd1775088e40288d114be295c6398ce11c1e3a7c27f8c2916a104a65c786df17723c1443b408f97b22f6c5c38c770eda0f1c7578cde8073010c003925b0a9a4eb41c288d1011e16dc094875b2a2a296452b89a519c200e46008bb7171a55dc74f843506723f743d28408807326442db90b300721b942dd80fc82530f7424a408f91a22aa45ee8bd917622e1c5e186e508ea0f1c3bc8877011e2964405880d132226947ee8ddf2a0a08344b8401785fe005a07ec5f91709010e47680fd083e04a43f180430203226c208865e8087098c9d68171066e154c3cb8007031a026c230809d0dc6496c5f88435093216dc4dd886f0522010c1d98c97134e33ac123840708123ab40a1810122a625e449d412981fa2fbc476828f020a59b407e84ab17de0a3c0078263083e001c0c6829324b62fc413a82230b6e27544c6886f1376266c4c789a91466) (ReplayFast.packedGroup 6 0x4fca079c007180a21dc52c8d011116114452b8ce114623dd4328864f156a09bc37988dd0a6e1a5a05dc75b0b8621dc7ba8a5914363404919919d111602ec229867b139a245c10985ff13863c3a05dc157243e2dca020c05f0176010460394f105aa2f241f08d010c0a26645ad83dd1745010605d80f3208e001c02f8041182a2b2460d80290b861aec5e9877910ee0d8452c40f38176017c12582f710ee1de40798bc7060a18fc1ee89132e322e6a079c6bb05ee21dc3bc824b017609ac02f80290b860b5403b8bcd089630cc0798a6f0f72264c0f340f3986629a46708ab3089629bc4c98c1914ea24345388a350dca06fc4a7898103c239d402c8525039a327c3d6811f101a202c4f18021065603cc91c42f7800e092c05d805f14b234043c482f7041628240da87cb0dfe205c184c85d25ee1f0217bcd0105aa01dc64942d58f12565440b907d0c4e1a849f9977125f617aa144cc5d1735092e00380bb0512001c52b8ce103da001c3c4824b17f63ac488f8cf508f22eac5df846d10060d4c12b91bb0d4216e2125c00704950a260f6887684971e245e8824b0d0e156484a424b800e21dc52b8ce10f12398c6c188af10062eac23697631f061a840d185c127e502ee003805f01763014603824b192629bc696875b10ed097e02b820f065234ac1b684bf067a07349a280dc84971d6c0038c0500ee205c37f87cb16ea2ad4014887709d629646968bb71a0201cc3e08eb305ae317431c846d17460d4c85894a88177017c01480bb0d6a001c60d8b7f230a296411bcd0114362644082c213029502ee02f80bb020a05de3ad817683cf0b2410a8efd266246a40648dfb0e3507864c089f3122a39d40e38606837f2acc6238ad908fa32820bbc87729122962082c0070176017c0148ac50d6e2df4a9487b510ee14e4370886910d6057437286e90dce296426d8521102e264475e80c9086605cc0bb83bd020a2fac6778bab122a0d4c47980cd16c6423482d8c290a223d5c31a4177800e04ae2718bd08177017c05d875b0fae1f6443b8a5914ae298c6968a1b1a0226444e080d719c2243447c80251236255c48a898912a2250c22582d71d662acc62e846d08fa18fc4b585770d26398c2c1812b16d22dac73a8353039a045c144412b842638bc1b283bf10da189205dc00700be00a42e18ac50d6e2df4a948877077a296452f8a5714c2298c1fa8a1b132227046898ce1142624345598177017604ac05681c901a21a2c0df40bb800e4ad405d952e82ef01642ad855d0aaa1c6493f88690dd21b9c90d8623128e02ac47d40bb800e2df435b87cb05921f4495a8df5046e304c236823907261bfc40b91d924fa0fb2056c00710ee295c6708ab314c6243452c89c11322286c56280bb025611249088e2f06ca1c64056816902da21b419d839f0972187c262847d0d263442095c00715662b1457b891515b25afc62340bb800e2b1405d80d182ea05dc1b640bb8f32196202fc05f04d602ec5cb8b8d01a25724095800717022e3454c8b9510ee296452b8395143634046708c3b2876360c4568d250d0e200c0f08f7509524b1431c8b830c62054c12f8e890ec61c5a068c05f04d602ec5c6812b000e57245c08b9715322e5439d887714b2295c6808ce1187650ec6c188ad003e1a1c4b385eb01f64b541c6830903ce092a02fc007171a2d9c8c28a571876338452c8d0114361dec05d8b81172e2a645ca80290b86017cae4943b1b064e144568d25072a1a1c40181e11eea222c962863919c618c40a9825f1d1202444ab853b01a20bdc1c5425f8dc2435c7aa807283c3200c0148c3b19c21cec3e580770f9a1f5c37f8915147e204c17b91f5258e15cc33382d480bf001c5c68b67230a295c6708a591a02286c3bd80bb172e2a645ca873b2b92483ca1d805f156600d4692839505862e1417b8adf123e1b947008914837f0c2c2ff81be81772e3405d812b8ef22e1205dc007172e2e3454c8b9510ee296452b8a1b1a0228c4a1d80bb04d65d145c890d700ee319c9538dfd1d1205dc48a8763139600240f081df131a14bc30887ac817702ec88240d1800e2e5443b8a591a0250ec0ab8a991eea194448a895714ae33841cc8a3114362e4481c826f0a7e2b6423e87aa80bf001c43b8a5719c22e2c1cc8a61142629646808b9500be1a2c23c8cf5012a341418580c1095a43c205dc00710ee29646808a1b14ae2e5c5c68a99172a00a42e186bb01763dd44458ce301a202443708a1c81a3001c0bb8b9519c650ec6708a990c92245401a81a31042005417b825f0922311c3a883ed0f162e4205dc007172a2e3443b8a570f9601dc3e6881701761ac46e740bb99c22e5c39d8ab3006a068c00a82f721962b7c23a8b82812305dc38b8e8905b22732014c091031a00a424f40919ec200a600380d10176026c0b8809d0052154c0d98463092a1dbc1d882cd140a0f7c048812a862f001c0f7871b185a167a014c0d1017602740c6817101360c5c0dc800b001e0a3c2608028862f001c05d809b01a20274371818d02e207bc14981b308c612543b783df09aa0b3419b8263062e043420882e70c8a311226ac00702e207bc1ef841b09aa0d9c88c898f0b8a263226ac5d10b8e472c75944c1800e0ce430a44618ca63ce206cc4530caa036488c43fb88a2085431542fd9022322a05dc00701a2))) (q (q (ReplayFast.packedGroup 6 0x2ee0039571159602ea068c1730eda21dc52c899108a63414052821301a105ce3b6887714b234043718a1b020e295c6708a5f18e634b45a3847f163505867a282470aa1052e3eb864f1ee9051e33187e50e5904ee21b8543063d04ae1c580fd1c8104460038c0d151e248c4b2890313a6304ca7088990492381a023ce770b621ae2020cd0111ae222a00fccb5000e011c02086bb000200a42e183df003e1db4371887714b2286c68089911af6041c0888b9701ae19cc6198eb317821f5c31c812b01fa273403386311e7a206c34d8bad039e0052095c76d10ee29646808c330fae035c5e0844b0dc6286c083899111f2245c0a5820d15a6275419b8363175a12ec0d1875d023b206c0e7411184d602963b6887714ae338452f8c7305fa296490e86e3143634040838a63121a0294551847f072a0a7412d40a58eda1b8c54782fd168e01fc22789890276341200fc00707be011c0008c0f014a00045c7844b15721aec01485c31a02035c6fb919d192639645dc8c090f961f5c31c801f139a019c07e872d02ca05d440d86310ae601bc524869b10e246e4b078ba4803f00045c78029253e34048ce8ab919261f5c47c89011292007c521891712ae264422592111bee035c4e08a1b10ee052c52b8a631a5a0834670890d16362b4c334847d13aa3fec19e81a70d2621dc7318a57246233840a281110a4e1892083c7d911160b6438b41058eda32dc52b8ce114be31cc52c88c9015a111480240ad9a022324aed876d0dc62a3c90e8c1f13de3122052ca59253e21da023c00707be001c0008c0d0eda306c020826b0052011c00387970eda21dc52b8ce114be31cc52c899114362e5405280ad0cb61a64180805a815b001c371876d151e0bf45ca8ac51566248c56989d5066e0cf40eb8b2317a1029600386e30eda2b1419d820d00422fac1b28caf0e3205cc5ea4047800e306c43b8a5f18e6538489a86568083001c1ef80a5008200049bc80291c42296450d8d011322011c0828b7e808f010405280470002388452c8d01233a4de450d8d7b14c6243452b8ce114be31cc06b8029015a08dc5b582b3089619a45a340ad96ee051c72c40a5808200049bc802915322e5c5c78b67196e296452f8a57143648746398ce11d4238d4125804f996e295c67088c906e624542279004808f001c02080010d7600a42e1804707be013a04bcad31309013e03b8edd26f2388470d8a59152a0d845bc404780ee00049bc8b97171e2e445b38961119232dca308e6304ee296452b8241047a286c6808a3119c24dcc52a888b193e22b41fb89d08083001c1ef8007000230343718c1b2a522df45ca93790d7600a42e18e210f6a296452f8a5714c6286c4c88d1318e633844868041000e1e5c6068b7d2a5233442ad86e3151e0bf43e58b950d76170c0238bbf009e2acc32d86990d8a18c2027c903147a1f74223832915163bf412f811d04fd011e0038ac5030e41d457b4041800e303450d8cd10ab61b8c60d8a8f05fa53846098e63115a4b440d280ad0f3d0006003800107ce32d400383df00030004a7880010082008c0038c050ed22edc06b8a5910ee1dac5e4860516b61a8c2ac4025800e025a000c047000200943b580410052207c55691bb060a00f40718e812806013a012c0a5000300a40208001004a1de40238023103e002c3b488e700ee2ebc3b589e3019217742ef93310662217c8dd91fc804b1aec0128022808f1d6c02380a58002010443b8a591a0206e400581b4808f1d6c35d80010082008c01480258b8621dc52c8a1b1322035c012836100161da45dd4001800e01040118029001605740238cb503da000204bca5914ae27542dd833701490006003800117f609ac0058c13158a06e443b8a5914ae298c50d8991121a1c5438b87ed041a025c5df801917560cdc82789d515a60584224812b122d025e003826b158a06e42dd8ad3130a2f442718435122e025c73a4001800e2fec2e181ed000e002c60987d10f9e09ac56281b910ee29645318991121a041c5df801917560cdc82789d502c2112448b8ad30c060002083c00710ee298c4868a591322295c0058c130fa209ac56281b9067216ec21a904f02c222d45d54047800e0104005802316fa54a435b8107008e061c5df8019175611247764187887e24a2023c0070d6e008c005815d2a522df48c28a5914361c644c88a5718261ed43e887cf158a06e401485c31202245c49989c3030e00645d583371aca413c4c68a150c0a011a0c3c00716fa46140c38a58820f001c3b483bc8177001c5df9571057d010602080bb208d017e28584108083001c02f804104de082c3c48305020e1564288843710460cba09cc78904ae04e4410858d065e00520c9cba108f60b5a0bbc65b08ba1b5a09cc35302b2044c3578493035a06f205dc04104dd016e0038ac5177e55c419c843503263a7c7cd8d2505f20aac33484b905fe30bc4c0832b00ae016c365903d095d017e003804100be00a405d8c05027205da1cfc47b1c4d04e60038c050272082c1df4139800e301403b87cb16ea196c09c875b09d62eda05dc0070052010402f826f04160e7c05d83bf8f9601dc37f88170f861f0497b88a10bed0e7e020800704de5582185c66707150bde003903484df00a4125c69903cf196c3cd4139902e13bc35890cb17ca04e426541e19f46) (ReplayFast.packedGroup 6 0x340406b888b00fe2fc2050c001013600140438bef059e0e640e781bd0836105c0b8802717e201fc6198a6f14ea264c728890d02ae0284345868f03661df4173813904c6107c1518043066e04547b889c88143028419e41578e761dac0de829322f61a1411c80a30a2a098a03fc7cb00fe003a043c519013900160e78001037a106c20b8bef059e05c4002808714f6055a043c09b037a340406b82f917e2021c147415780020b3c20b81cf000a2fbc0b8809b037a009c5f88087001e0a3c255960318660a1c1738a75121a028434581b302721ab420f850081431e246c188af1156098c23688031f065d8c35091bb0b820782043c1bd052601fc3e5960305ce1e24ba2917b04c608e428a407f902e1bfc86587c106124bdc2434027873206f4149833901ae3a7c23a8f9b133626c42c490e716260f6c08a89c8800b00040de841b17de05c404d80290b86027400283f5004e003c1478597059a30cc3158287193a326c5378a69041a392467082fd13a23c8a013c1bd08362fbc0b882930b86009c53e8a7b1506264c7288d01121a46740ab8f4b1d66240431c863f12660e2c07e8e4104c6107c1518f7108ed009e5f781bd01420e640139603186618ac1738a6f14ea0854724890d05fa247c4c0832b1cea48e40e5846d083e057c1a99364804f2fbc0de82930fb21f5c03f86870d16051c07e8631063e18e433385450a863964037953714de29d48dc8e49121a11b421682fd0946009a03fc7d70fb21f2c1cc80a12cfa22ac04381c512d6200c48a807f0b4229d42d1890d0ea501fe8ce81571e96255a002c171037a2fc400287cd100a01fa19ec68505cd087e06b899b0cea1cfc0404007800e087a19dc0070c110cbe00385ee855b001c1564019800e0062166c007059907f600381fc8603001c8af411b800e046a17cc0070a650b66003952e857f001c24d42bb800e125a159c0070d010aae003950682bb001c0ae429d800e500213bc00718f909be00384208493001ca704247800e0fca120c0070f6108f6003958a846f001cab84211800e521a105c0070d6d080600383de83df001c7b741ed800e2b120ebc0071825073e003820a8393001c5d541bd800e07ba0dac007172906b60038b628353001c5f041a5800e30320c3c00717f505d60038c1a82e7001c5e84169800e1192095c00708d1047e003880081e7001c60240dd800e2df2069c007177d03367918e4314f646d4acb407f8dc60ce406b84410cea294c5138a7b0c562a3c70382fd240a08347fe4005800e1b8c0b881ef05262fc419c80d70882289c53d8a8f05fa4814491807f12d624c44bd8005019a222c235862b14de29a48a989bb134656cc0b48a14819b110419c87d9003e3d2c3288a69223235544d181690351001600381ef02e22fc42208293000a007c445846b0c5629bc06682150f72206200fc7d91a9d001622083390ca2034c88c4001800e00040028bff171a301400f800b00ee235c6198a6f1a5a0e22059c007180a2fcc3898f28803f001c0028c0529a6007c35d8c07119200045ff8b8d156a02cca108edd180201dc1f08a7114d229d451a8ce1121a1e9c3c18f230cd21604491879f0a5a185c0d3898c8167001c0028c05180e00045ff80b314b24fac65b40d19626047ca0740b3800a00045ff93eb000e00146028b8d01ae2edc6808dd5180e324c2ae863913221e5c014801f29a6232455a82b318e20b6c6274057919232dc7318f7514b21834395401f800e00146028c07119200045ff8bf329a6007c31f8200803f001c0028c0529a600045c68bf317fe4fac0038c05180e2324682801f0c722e242ea8bb702562e8a00fc007180a301c4649421180201dc731869101e500160038001003e00140dc805718fa30345fa863f001601dc94f8f7480af015c00f8097800e0f9a02bc007000a002c371876d004606e400f80010052170c43b8a5914be298c50d899118e624346bd805717f6304c01287ed10da02cc22481c9100e0d9425f8213041a025c19540b3800e06e43b688770dc6002c012886d14b2286c60987ed14c6243452f8c73146227044c88a5701662efc00c8bab073a1f3c48b8ad3041a0914792879d123902ce3b684351bbe201c106818515a647843e7891680af340403b8f2906c22fda002c01f00025924003801f291a000401485c30eda21dc52c8a1b1a0235ec0028c1b172e2ff406b8f4b0296244c3398bc10c7218fc07e80510c621514a9b8437000e296460d80d71782112c72082bb175a10c423686bc800b001ca46876d10ee295c6708a5f18e629646808a1b0dc600145ca8b8b020e0e64010c211168d0016003948d01a22fec002876d10ee295c6708a5f18e60bf43718a8f0732247c4c0896b13ae248c531890d14b2264450d805700b211240e48e75042636fc66883650fba069c2618e0e800b1db443b8a5719c2297c63982fd0dc62a3c1cc896b125e298c4868a591322286c2e18005088e08549bb8efd1d7a0cf48368a8a800b1db443b8a5719c2297c63982fd0dc62a3c1cc896b125e29644c885c30c0602cc00280dd004102ce0038b630eda21dc52b8ce114be31cc17e86e3151e25ac49789231876298452c85c302e621b450a852102ea11ec45680b31c0905d60038bab22b6075a0b9c00712ae286c4ea8337067a069c5d5881909be30a42aa84ff1255)) (q (ReplayFast.packedGroup 6 0x416c3d98b9b14f60cdc047421384021aec63b949508962f0c3b98cb71cc6297c52b8a6318e6338448692a30f0619a43cf420d80b6000c00082078fc203f437c82010d3218c418f86390cba198403885450ae60ad4a9b880310361664218843308da124c59687930275016e0a6835b029a000c35d805b02e202740c680d917e107f62c0879e83df18e408740d9837a035c53d89b108820ce4149820101b22bac23a8e9f0cd212e469288110af5016e0a6805b26fd064e95a8acb18e1016e001814d00b6338c10086990d76064c36d80d714f6567424a905b03dd016e1008699036a06a402d826b0bfa04ec82d81ac83df035c53d899b0672080471681ef174a34948fa93210f3d07ce5dc812916d507be06b8a7b1362570c3348c52821f1a6418c862d168215142f88113021e4f320c9c14d0326065624c81a8832700040c9876b196e296406b86da83271f8437c95f2829b04e400141018eea1dcc5b640278d320a42002c16b0b9658ea001c1930462064c1678bef00061a2c0de863f02e20a4c00080050f021bdc39d84170e163ebc20d81cf1d660aec5378a751006264c486839f040e098a001c193059e2fbc0b88293037a001439d841700021c2c001818d0c9a3acc5378a75132624341cf82630202009c5f840038002064c0028417029a000c0ca8bf083273d840f781f3030e2e2c2258bfd1562001420b8001178e07f45b981930efe45e45fb8d0514b2295c193864b1a0233846238d35141107f6000800503de073c0fe81f317fa2ac40c38b8b000a1cec20b80010e162ed42e680d705ae26c453d8993115e0e7c1828687226507ce7b0904303e60bda103d5e125d23fc4b0e41f3800200147d781ef039e1e0437b8d9f102a16d40f98d2310063a143e582b11ad507ce31f868b039e1e0437b841703e607f63c08faf0dee367c020854b1e0e22a20f9cce3225639fc4018d4c82b3205c4d540278f021bdc01381f30d5e05620f7c001000a105c0f78003032a1b420f7cf61000a05360008faf0dee1e4c33387811b3e3a0421b814d0029078669a89150c9222220acc1591a1200742a441958f021bdc2ec88a88327378c532900a804f03f4013413b85b209ba013ce410276064a002c005004e08c20c9c3531c820e2c00a81ef092610aa013cf61000b105c0008005037a0a4c0b88bef059e027401382e700062fc420d80df04c60d4c0de81c51ae61a2c31f85aa81bf090c28a4027859e2fbc20b802717e2073c04e82cf17de06f420b8041051e003c2cb86eb18663a145388a69146a33843d38f230086148c3438353063e59bc2d240418f1e1f8443e828b09e60782013c1bd01ae29ec0134005882e00040028041181e05d45fe8b9716fe090422581290eea3414328863f0c9e05d452c8d011866295c61d8a5f18e626446078b7f0eea112c564870b038a2f4c5d6833714ee37b40ca820718e20b1c10c4041882e001400180410002037c5fa8b8b030e2ac45b9812914ae34b467081930f060d4c0e2883f1ae62fda06fc417000a000c02080010066073c20b8a5719c2037c52b8ce1082e07f40e286dd0bfe1eca0feca5719c21a2c1fc88aa838b0d4c50e966f0df6522c09e872281bf2f9c40188ab115a1a1c345846d01fa0bcc20a404180021c2c5c180d319c62a845dc8bb516d61dd40948d0514b2297c52b86510c9e26440208c7319c21e0c4828bbb18e21be46748d2a810f199c037403390ee17fc33d87751795001688280a1208e00040e781c5000a105c3688033010e2ac40c9871f2749021e27984f103c2037c3e58d5b010e1a2c9ec8a7b2e21037e27984f12a6e1e3c1748f63066201bc0a780df06090786a9b878f0df21f84184879305d2206c0a7926b1a710716000878f022b0c146148785099a00ba050c2f7030d026630181ac810f054c333851c80ff1e3c6ad879305d20bb2019c78f060a00be04c8afd2e15001620b80d714b221dc38f85ff17a62f2c10f8b9a8003000465a800480030804017800117de00140b8809b037a0a4c014841b00fe2fc40198293037a026c5f7807f17e2098c0f0800f2e3230ca017c02f0002021c04d402f840200040de841b17de001435d817101360a4c01485c300fe2fc4050873b038a098c20f84a3066e145452482d716761ee4728820d022a0784007828f09561c541b08af31362131c01741e1852606f452480c92b3507160008005052606f404d817117de106c100807f17e20284019c353006a088c0d1842d006600542e08e810629055e42186d6823b1c142a340a18002027414981bd013605c45f7841b040201fc5f880050052028408e82e72c06003c50e839b04c9047614981bd013601fc5f88139013a1aec2e1840d02be0474007828f0b2e0fec315836110ae32740fe820d14f614ac126411d8346206c08e977129d200542f38595194904e632d80af8d3208fc17540a184022fbc0de829304c6107c251833709161454524882d167609140578215014216f456988f3130a0cac91c89b11a02222c47c87d71229028632d868280ff0ce406b8475136229ec4579239115a2cec3348c2f05fe084c10a9234800b025c00082cf037a00140dc863f02e2026c14980290b86002c00784ab0982319c9528a750b7e16f4486841b244e355410982150531001600281cf000206f420d841702e2026c04380a114f6) (q (ReplayFast.packedGroup 6 0x2fe0de889114d2268c5388a3517e2098c149809d0dd6478428b85610b7e16f424088f701730a9c207861b0f5900ae665838e800b068c0ce400380020014001802b017202fc24a40118926004205fc6a5011a1e0437b81d1021616bc2f4943f009a36dc0f8812f162a3b040c581570db102e6000878109b21bdc4108015293e567c8dd8e81062600043c086f701721fd427a902c8173000402dc781083a2182015c7810dee565401586a50bd606ac97d94ef0f021bdc8458193261d00ae718878109b2567c41095950dee02fc06193d70bba17ac3638858800b016c0018001005600140de817117de080420d80b10df2027414981bd017206342db882d2036098a05cc293037a287413180df0d060b9c33686710f2502c604e8293037a0a3c00785970dd630cc5388a69146a3384a3c91e10f4e2acc7918acb060614b43068923034e28ba047cd8b115500363758a5914ae34045188ce111121e9c3068f22800b080402d8003000200343528005181e05d45cb844b17a61dcc43b8d0514b218e4322899117c60adc0a14005800a4dfc0028d57000a0034100802b00b6000c0ca86bb011e040465b8a591a0223ac05880b902fa05a2047c0d90929001600682010056000c00081a3000a06d45c78b852b921dcc65b8a5719c22b2c6508b9110061be43f08be519de07f2002c003001a068c000800515720694b188ba505ae0cdc5248e511a5a2cec1c680c9196e081407d85dd0ed651740c94005800600340d180010402016c3858005020204ec65b8a5914ae34b4680899119c223e42258dd518661e0c60c86390c9220fc62e85dd18e22da4064820f06d90016001800d034608040008005011e0c020b4c08d0226124c7ec400d8402016c0018001001a303c0ba8b9708962f4c3b988771a0a296431c864513222f8c10681438bba0324159400d805600345c78b850ee648540da8cb714be31cc5c78201000600040b6942b29262e42006c20100b6000c0008143001a2ae40d28bcb16ee112c8bc877f1a0a34b431c864505ae2f6c1069630801b050c100802b00b6000c000810102d254540b980dd0276297c52b8c7319c2081c1a9820102d605b412481d7115a11b4006416982d212540808cb714ae338452c89911a0234b40b6844b1baa1e0c60c8639107e0b5c106964c82db1f8440d816d17ca07f69eb9381094e49aa0b4c2010d76045c0b480b90c8a112c68285f91cad05a6100836f059205ac22581690ee632dc6828a5914ae19244c88ce118321e0c027416d8df2206c677416b86de05ac1a98c2920b604341068d730b3a5dc436386c92601050e0018143179630fc00080051aad050e100802b00b6000c000814302e61dcc43b8a5914ae298c4c88ce1121a1e0c5598373129e26040fe826b04021aec08b840d000a0b640e481a904b60cdc7e981cc8287036424a80d90002050c047c08f0c0a05a65528b9b08f6112c1448d2d0d06145465b86390e7e2cb2047c44b16a62a445a78773011e1a0a0a1c20d0cda19c43c9948b04c90366000840d000a02c42db85f9154a20b45cd40b1978602c43b9910c800b1e3c002802f0cda19c4278807e8177013c4b5855b0aaa251490d85d681732aa45b7844b0eea04a46828a5914ae298c324899119c224343c18ab304be013a058caa918ba2e72047c6391a0900ae02d80030d76000401581bd052605c45f7809d17e20ce406b8441136229ec100816901b211d47cd8ab31d3e06345898b3b281e12dc2c98597019208140b68323185e24543f093d705ea192414f8adc8057016c0158175036a08040d281730ee6034c43b8a5914ae26444d28ce12b86460405d8ab31a3900ae0158639011e2e3c5c180b11709023e0158639011e303c5e08bd301631dcc134408f919200ac31c805b00061aec0008ce307ca34145378a6914e61dac4c98ce1199e09e419c8d53223208140a18193092a355c04780b123021dccace86950171064e3388ca882870ce44d18ce10dc21be4132898d2b3a522c30c8e2d293902e606b8a7b1192570c05c8922811f232408b85fd011d02e64ec893908820ce435f8607017220c437786428057016c000870b040200ac54c8b97036a2e3c5c18b850ee611d465b826914b2295c53183950c9204ce6808ce1121a064c962402b840200ac607817517822f4c06b877322c100ae100805b005607b40d280d3046e05cc19c877310ee296452b89a519c20a741fe91812b863e6c30c81430266248a015c201000600ac36d80d7092a296453d8cb71aae1dcc058884b1d3d02c606b8a59196e1dcc3ba821f016100ae671820100b6000c00085dd019208349638e2d06ce44644c78ceb19c2268c7c5860f0c1652744378bb9154200ac5cc420d89a60ada103c5f9035107f630281ac81a3212c2fc8c76811f035c4d8833915522d5423a80d080b7000c02d80010dee1e04047869907aa1254208865b164a18c2047d455007e104202dc08f037a106c100809d17de05c402d80030d76000434c8207051e003c2cb86eb1866053453889b114f628d433488ad11561e9c23e81fc829b340451888890f4e18e42d3408f829a4d04047814d26fd023e100814d00060004385808f17b6069455c86990bfa2d7482d9631174a0b5c52489930ba20e7c17d8eb2811f05340ca80030d3208340a682130bf22f3424a844b0dd6) (ReplayFast.packedGroup 6 0xc02010c20101024de443b8a57187602b46d380ad01024de443b8a59143635ec52b8c3b19c2269468080211f1602c404a8037174a473421d860f1e1502c67c5868703cd02b604080a9079a0084049808126f221dc52c8a1b1af6298c4868a5719c2340404a843b015a09a204ad37914b2286c6bd8a5719c2297c6398bb916d62edc90e8e351d42013a049c65b01261772040c021012a06940ba820101e61b8c3b680d303da1aec43b8a5914be295c6398ce11876570c54780b103920cfc7c38081091a275412283aa81630004079876d10ee297c63986e314ae338454780d32b86298c486917d013209acaf38433046e04ac33484b70592078a04cc001044e08749988832806f00a408291811746536c19f8485010200dc8268daa812b026404a8201253e0174135887714b2295c50d8d01134a35ec0588c0f180e1b8c083843b1a2a18e432586490bb6136c38c8763068a502c0ef8613081d02c6531890d14ae338452c8d0108763454056d2c508ea12dc25c864b0c924ad44ab8a96813309ac5dc8aa117822edc46480a4812b092c01040938d32068ca6b86308043105c04c80a3012a38849bc8a5719c200840498b9917823ac45da4021a6f2105c7108a59143635ec52b8c3b14be31cc6808021015a303c5d68bfd07d22dfc3ca86e3067e052c86d8ea1143e318c4ab8587090102b69bc84171c42296450d8d7b14ae30ec6708a5f18e602b45ff8b75251e2e8a056cd01082e576c0568bf5174a09540a590db240a0cfc8fa868f18e902b668095db004a2dcc9478ba080434de420b8e2114b2286c6bd8a5719c2297c6398bb917322f045b58bb5176e3a847a180208147105c0d280d302ea03cc0c381c9047a1db443b8a5914ae338461d88ad240a180c01b409584d6105c033929f000210ec04c8e2d082e21dc1348a5914ae298c1ca863914363404670890d1af64b1425b84b9256a15744ab8a970905024e20b887714ae33840498c0717e62e8c2428cf48127105c43b8a59143635ec52b8c3b19c2297c6398d010126110c22280a3181e2eb45fe86e3067e052c04a816113aa245c48d8ad314860962051c417020a2fd434582548133105c05181a502ea03cc0c386e30eda21dc52f8a5718e6338417e80ad01520262056c17501a621dc52b8ce1240a297c6398a5914620e14135807f0221028e0518305015300041d3938e8147105c135929f10ee29646808067258a01fc03b4093882e21dc6828a5914be295c31f864b18e633845fa8ab117fa02b45f9407f80020f5c1a58f7b10e6453c77d8739279a0e0c063817f0255019e5dc8aa1178202945db405d86be0002020c64d059d00f6324864b122a2b6c4b9950880671a64038830d079500a62448c4880470ad4038400380ce0c6400a40018002154c001873b065e008c0b8840507860f144018817103e208417380a302be003c5f7941909264bac5f840238002154c0018fd107ba1ca2001c0010aa6000c011802911ce0f1c1e2942502bd00a600085530006008c31983c305ce0f1402e815e800700042a98003005206f40b88bef0402106c1d883c5016210640af4029800600042a9835d078e0ab2001c001000605c401483c502bd00a60148003059e2fbc0b881bd082e00042a980330786106c0e782e70ffe02c45f88041046100ce01982308053000c0b880010aa600a404d830517de105c1c283ad022e043482d8c2907b6166c0198635011a06bc0dd813121fa408c1d48ff31fb203b41a981fb04d606cc5a0833b104a01b40c7932b051d00ce82d8c290b360e145f7811707b606f41d6843707860b9c8d18d690bb62fc431c92dc804b340486d9205168d000e3198001800200cc3c086f70006207c6cf8025060a5c3c57481b719e5009600080330f02000c40f961d007e33cc08b80010066000c3928239004a06f420d800b001e0a3c01184c1052606e404b8c33244e29bc728829b04c600f4905838f031a068405486bf0dfa42a41a88936806700cc03f83048067000c01281bd004600cc4738769284a2fc413180d708de266c9168de88067000c0058025051e027437581bd0836003c01184c10372000404b82cf1062489c31f818d019217742ef84f309e20cec3c280692576060401980be804b000c65a802480ff32d40014025860a0094001829b1ec200f60008003103e58743c0803f237600f404685031946493c071812c805718fc5eb4025860a000c04b80230016009403f80930392075c0d280dd066e1dd4121812914be295c6398c3b00563d9a049c07f004a025c0018023001606e40498e6b2b7e0cdc22596050dd620c45eb8b6f0c7e1dd4682409380fe009408b80030046002c0dc85c30dba592404b81012a2a29646808991141223e40498337199a2c0c5258931142a0eba049c09705c901fe05096491ec200043c7826b004a045c00180230016170c01784f309e201fc0b2806901da4aec2ee863903021b7437580c3012600cea9b80328127025c671809307d6341488c8d55133626c413c8773142a2e6c4998fc1166e261c169832a81870cd47758033acde46da012c003012e008c00581b900320434061803303ae069406980dd086a1bac19c87750252009463c85b7019203640d440338186000c0058019012e024c52c8877020200cc5fa40c38186000206ccfc90f09030e3c781151ec1))))) (q (q (q (ReplayFast.packedGroup 6 0x14e000802502ea08dc0d282010042014c02ac1c9048e15f412487bb0ee605ca029c00102ea06944b4803781ba04a452b8ce11596029c0eb4025800200941008021006e303c5e0843b00a62eb4716833f2aba2dfc2be8c150dd620c45f18edb0799014e100805317c61914134876b0eea02dc5bf4053800210ec564870b12d22dfc3ba812904d2296452f8a630c92192c6808d1318e624349628e8d16ca2f4c02280b100a631c44ab8807058e25aa029c32905b609fa01bc025040200840298e2d006e2ee45d2843b067e01545ed8645238620c4a7b8a69134607a43d28f8480ab00045e5860516ba3b6c5bb823b22f100de0298e2d004a0804010806500aa10ec02c8037196e037c53489af23864b1468a8aa9173a2f74aac92b50c960cfc53d87112c650166000843b0e161e5c2be805902522da45b7833f238612f453440658002014c71680250402008402a8065006e32dc3b580df14d24b1468a87cb0c720a2c26784b080cb0004385857d014632dc0328a5f153a2a9454a8d131b0101560298b9900aa38fc13c87ba80ab00040298b99154238b40128201004215f40f98b6b01462ebc52b955d132a2b1c670886b10da0d041a1838710222acc5914053800200940108053177202fc02a8bdb0c8a09a43b585fd016e18dc5ae4055800225a405182690c720832029c02504020084029809500aa00dc65b81290ed602dcb308b6f0c8a53da05bc00104564754542849480ab000401080951762015411591d50f1e2a14a5940958002014c0128201004225a404a8037020232da01bc47514b2295c53180371a02338448692c51a2a460456580292b864ad42ae8a9a812b00941008aa11c7e2eec0f98b6b14be00343ba8c730faa1f4ca2c804e80a70004012820100421c2c3cb86f90fc215f4029805500b232dc094876b16de1ccc2fe83a71695016623a843b14b2298c01b8d01121a470c9628d151552016202ac02504022a845d881f316d619142db8a5914ae34b43ba8d051eea27ac670844d089e46045598783009e24640d8855b12920d540a24053800200843cb802504021c2c25a8cb714b2295c6808ce123022acc3c18903147a025406192c500a601543ed409580022ebc7468ae4804b02540129340816311cc9554025804a02546ab402581ae38b405886bb012a080405b80d90ee6037c4d7802514f61b6c369884b17362f0ca7b833f12f90096b808acb1022372c01240df99c230ecb808acb0e7e38fc0b18ba6816f000405880d71c5a080401086f90fc202dc53e8d2d096a32da05bc6990d765c047c58d251006204435887c30f821e7c29e8543032200549d182af00e202dc03740d78162025406b40d9840200843858cb714be295c6398ce12b3a03643758e0715962a3c18340d9aa962eec55e806481633d8404ac0010162196c9418094818711d403240b18002080401080b1181e2f045fe80c3175a38b419f86032aba2d9476d8b7e818700045e0896916fe1dd41348639090502c60588e2d0186000405f8773175e2f1c25a843b10960a32061c0bf016238b40e7820100421c2c65b8a5719c222b44018be71c7e378403240bf9772578c5fa843b17121b0496e40b1800219f401040a78df20202051c10117961dfc5bb40958d32024c32d829081033b0c0004067868e23ca032ccb704d2296452b8a63006e3404670890d258a2b2c02cd2b50aba31c201bc4750729009633480a6804300840ca8025004223249a0402580b200840328e2d004a2ffc6038bb7156a2f6494f80b0804b01640328e2d004200946078be317822eb4371876d08760cfc418887714b2295c5318395143634044d2802d187624340838df70812102c0f28fcc804b01640328e2d0042019c0128ab90185009602c806500ce38b4010876d196e296452f8a57143634046398ce1187635ecaed8e35006e009405f808080cf38b45dc8aa117321db40338cb72d02265452c8a5f14ae0e546398ce124422d1a032c05900420694069817501e6028c0d481c90dc61db435d833f10ee296452b89d50b6e121419f8ce118763e1c8fa8d2500c902065ce9011067e12346294065891a1e7a02cc201012a03cc0d2876d004206a40ba80d3010221dc52c8a1b046e0164155937280b3017407981a50eda21dc52b8ce115961b8c52f8c73151e570c531890d14b227ac50d81a903da4ad406b85b700520dcca0589d512d624b451b834711ee1f7427080591d12019206bc4190929025600080810042080404a8bff180e2edc55a957717b202c49bc873522c902c643b826914b2295c53183950ca604ca04ac20101021aec0108095181e2f8c5648bc10eda02c413487cb00ee18e4322810e812b0804010809515722ee4af180c397b64a7c05fc43b10ee09a452c8a5714c60e543298d0119c22434aed8f9b1d3e19a47fb84b6812b080404086bb0eda21dc52c8a1b243a35ec05f8105012a01dc08286bb0eda21dc52c921d012a1f2c087863904d102fe10086e30eda21dc52f8c7314ae338471a8a59143634040838d7b243a02040108bb1009e1064a5940b18dc61db443b8a591436139c7ba8645012902b63e580771036218a04ac76d10ee296450d86e31a02041c52b8f7511164dcc2228da309c224542e4842281033d84010c08100420694069817501ba02540e4823d067e0804aae40958152) (ReplayFast.packedGroup 6 0x2f6422f809080bf1e2402f4127800200140288077069a027c76e8699024d04ae2d986d6824f02b46ab86d3196e20140a68a5880a300041a68a0d01fa01c4001c051000614f46ed41158d3218b2080c41901f33d840008005069a024a05fc00107c600141a6876b253e3dcc12b812722450216000821d01f1019e2fa8000800b019c24a800500ce004c86a83ad020e0c12033c005010a019c05f8c20810b00040428edb000a0eb409580ac810b00140428101025e17e41e88b6c82030004042800518420d2c1d68232810b00140428067001602b40008085000a04c403b8115087a03bc9eb85dd0bbe3c6c31c84db0866224453787b907765612042c0010e6a3d84080800080f300041a5808480cf001403c8066823f1a1c2ac401580021e248dd86a12492038400a821129bd00563c4813b10ca21741988015023d04ee2ba85b480c301840004133821600fc89f88211db101e6000834b00f200141d6807521aa0216811831b2ea63b240868d07010901d600093f527da01d4ba988ba80f3001403c80679c5a116400281151842004c0988067015b0eec27640678002027c76d80ef2506308c92493d7099a179c1988f1b0d0e1a9436486c7015a019a098c3bb03910456346800480f3001403c8115025a4352097c3d116dd04b6000831b140904ae000834b06b2030a08ac079022a000439a849482530f4c5ad411580f200141d6810682230f4c5ae410780020d2c04f81a322fa02641bd812b0662581c12781f481a70f4406e407981a601e2082c7c10f8614f42a185b5289d01e6000800500f24352069c00501a60f4c7b08001035a04061a5809281a73d84000896900020d2c002807f00ee024c36683d316ba2d945a8880525d5024e199800080cf10cc4649342802f0c7c31681811f51001600b88c700ce001440f8ea5012d019e1008017802e019c0b985ff196a061a03ac00107ae095c9f683dd0ea2012418893cc80cf0014029801702e6081c000801701a605d407981730ef221dc52b8ce11f361a1c00285e70a1e3cdc025406580ba00043e581c102ce0984473830e802f005c00280538f02000437b85350e9900e60e78dc11bdd00a63c080d91bc62d1401c4017802e00a40dc80650eb6014c47381970009019600b800500ca101c7b040658002001400b8aad0f12207c030d1bb0095005e0148077000a080403080651362296453d88770eb6019c03a84950da63d8427c92c5022e0f7407686bb0bf229a47168bd31736268c25b84b91a7e22b400b8f0a80cb01dc50d8d011116372c21d8bb70dca0b2a030c001005201941008077000a3cdc03080930ed61d6c9628a6919c2012caca8100812700040028f37005201dc7ba86390bba4a0c025832d0a1e0d2c0b74061805201dc0028bbb176e019c029887701c6296426d806080eb10ec0334065800208040148077000a01d43ad88771eea296431c9283060a024c34c8357020a09cc0324075800208040148077000a1e2403a8067258a29a467081012b2a196c94186990bb605dc2d984f682031e2410082e3060a17fc2ac83dd17a61a1c7c54075800200143c485c3040200a403b88771eea296452b8a1b1a0233843db888b0866372c03a8105176e040437286bb01210416100802900ee21dc52c8d01258904061008bc1176e2ed4b808f8b2876193c4068ae281db1e247b0805f0929038e0008f370bb6012c33683ee80cf2ebc3bc8bb6807b192c324891500ce00f2014c00b01c603b4080875b0db600a41d08be28053038c005820102021d6c43b8a591a0203b436d92c514c6243452b8ce10f2e001439d8d15005219144438cdf08ea3e6c25b858905fe0302080c0ed000a0b547b040ed8002001440b80e302021d6c082917d1eaa03b2082c00b040221dc52c8d01000a040440b80550f9603b2080c0010016205c37f878905aa367c8bd86a12376073cb4e924901d20a14140837e806b000440b86ff006a45f40d18f5505c2143cad4804a802b00047aa88170dfe1e247408d9f0d4246ec921801501ca0522015c645005503b600086ff1e6e35f43e1823505e21d42042c001105238ac12e808501c25522071c00501bf000440b86ff01be3e0411a8751237615143c482f10a11037e6be800081b3000437b96ce816f054428e4055812e0b12026c13f0c8e10e46da40218c72319a002c00506020134002802102e602dc103404d800a0282023c33f1f9a0e3407f88d4800b008402a80d9000a028c02388e7009a1dac35180e281b30c14026c00500420364473804d27522894161404d8146011e00088e702821322002c001009a015401080df11ce1a8c02385e7000a45f494e8d5b03ba4e02023c04d0929001647380470009038e94e8001092a179c8be8d5b2dcd037e182804d81be036402a80210d4602dc0268d57004206e436d83a116de2e74aea88d7067e5572026c00104561e3c1f186c3009a179a06fc021147603660008055004206e406bc0071ec1030ea248000817f4fc400040b78002025447386a31846179c94e8d68812b0004077938f1e5a0bbc9eb40558042002c65a805480cb00045db8bbb11ae109a02ac02103724a7c029c09700ee21dc7ba8a590c7e34040628bb4806f2fd413b863f1ee900968b99584804300040128175046e0694100802100a601540ba81a5040200dc02cc78f016d)) (q (ReplayFast.packedGroup 6 0x7dc1854095812a001a011c957028a0c94254402181ba17740bd8020800700140018769004500061d3800083530cb4000405d80ba159a0d3c7df0001046608c8000834b1e4400041a18eae00020cece5b0001066e1c08000832f1ce400041958bc600020c9c3110001063e16f80008317104c0004007800e00020c3c31b0001012e025800081ef03dc00041838afa00020c0cc7f000105fe77d800082fb12c4000417b949a00020bbcedb000105d678d800082e714340004171869e00020b7c9690001027e04f800082db1e1c000416b896600020b4cd190001059e95e800082cb48a400040e581ca0002074c0e90001058e924800082c320a4000415da2fa00020abd3190001054e99b80008297059c00041498ada00020a2c05d0ec5050e4d6800082835b44000413b884e000209bca0d000104cea6c800082633da4000412f87e2000208fd3ed000104266118000820b4fd400040f9a4de0002079d271000103c602e892681df01741a440eb9c660002070c0f100010376077800081b70d2c00040d786f60002069c3750001034602e821681870df400040bf86fe000205dc34d000102b622a800081570de400040a186ee0002048c22d0001020e11280008103089c00040698456000202dc3d7000100be1ec800080470004002834d004618847b04023800a000c3b48001000a0d347b080ef0bba2c342ef400380060014011802f012a0652017c0a100070014011800317a600bc2fc809517c500be0019046802300040e7834d0df203f48f981050b3210dc3de831e80070004002834d004602446db80030ed6028c0088001004600141a680910006028c37b876b01b200e46ad87f501d63da4397802f1ec1000e0008005069a008c0488db700061e040408011802201a4afb80010f021bdc1a680911b3e293c2d7813327c20384411831302f6356c02d406980021bdc3c096cf0305004600087810dee0d341ec82a90ae21fd4041842e800700040018005069a008c048870b040202040088095184221dc52b8c3b19c2297c639806915522dbc5e18b9d17b60ae455985e504864e14631886b06860f0204ac00101de308c1b784f32c8d00460008003000a0d34011809104020f641ac82a91d1a1fd43c383a71c56408c008837b2c5207e42368433198e025453e8a7b1a5a340465b91c3025d0256456854f2ab10206001802301ae0002001c001000a0d34011809101021bdc3c096cf012a422c74d8039044a03b40389517000614740cd8528812b00043f08d5b08ae054c075834f236502060008005069a008c04882010102308443b8a5719c2025407680ab115a200c06886f919de00ca055c6bb184221dc52b8ce114be31cc002846d2c6202acb2697110f660b1c10140ab80020d3407e91b90065025601181cf1ec20004002834d012203bc61192830c82199c6ad408180020d64040409180020f8c11586c3018501ce02e86450b6e00141fa8a5914ae34b44f58d0113823384387930b23864b6455982dd00e501a602e887714ae338452c89c11a0227ac6968117000a0fd42db86450e1e4c2c8e182dd15664b6403480739a4a2cbc63881b10ab615542eb921b0156036a034c87714b2340496c8a5719c22acc98591c305ba16dc32289eb0e1e270400283f508fa58c48c080ba8047008c0ca80010402008c07980ad01a603748c28a5719c2296450d8175041600140778db700d201cc16c88ad0bba200c61193d70cda136c7b49293040a33bc0ae871880e700041ec90f2804703e49a0800101f20804056875b012a308443b8a63121a295c6708a5f18e6296468080690d76001401180911a0a3dd463384330f960b7405f86ff102e01cc74591dd0c7502fe4f08a1b1af6355c55980be8123045c322864b0c922aa45ec8b9d28762acc480891508f6360c4aa88ad039a04da011c0010eb6308443b8a591a02001404880231a0902463ad8c2110ee29646808a1b0d76001431c800300ee222c04889e10da6173c7c440f980020804056875b012a308443b8a591a0201a400280ef02020004100834d0c724cc46338455135a532415a94cf2e9e166402584d709f903b6000865b2505025603480ad01da02549a082011b6e03e4098800107b20424715810d0636047a098c001012a0f64002834d0f0e408c086831b074e0044236977106f617a42198b4119322cb46528d57100a1b4a07cc001040202541ec8005069a03e4715810d0636004408fc25d217a5d02080d283000103e69bc86450c922aa45b78bd9025e2f6c027d6812262013a011cc67086603f4011800380020d3407e800281db1064034402380464cda034cf6101da02b400080ef000a1774611856f06763da427b80691c1103b67b0800101de0004002834d0bba177c331929310e502fe2278b468107124c04140ad800200141a680ad02020284056c00101da0804002834d01f2027c9a08001000a0d3404f80ad0ed64a7c05f84f90c8a17e42478b9b00ee047c97840ad8002049c002834d013e09ac0568cb714b2295c50d8d0119c22784a1d8131091e01dc63386d32466192c0df81e08263278465b8a591436355c6bd80a4824f1cd400040ed800200141a680ed0142040604f819481db00041008005069a03e404f810126820004002834d013e049c076929e824f0004002834d013e03b409340918f6e) (q (ReplayFast.packedGroup 6 0x257400f84e1062e175c06881210b2501ce0018005008e063400b86bb17e210ec100809d01361b8c5f7812704c609d4418869903661dbc2458059015e18e415f8d15101e29a43cf89a3033e3c2a02cc003000a098c5f8843b1f164b7453d8639134a0ffa023c003001a00140398bf10056005c02c815f17de11d421d8201013a026c371807f04c609d400981b30ede122c0238b350d2a1a4c4b5801f0c96020e0e38f48808f000c006809d01361dbc1318bef17e211d410086e31f1608bc6698a7d0b7e16f4728804680ff016c08340738496005a02cc0dd013e04049eb81630bbe119c0ba4017800600340028bf100562fbc23a843b0402027404d86e3059e08c400b82e70ee25a04898805902be423c9c181cb079e26cc4d88f490f7234047448ae280b3000c5f882cf00af000c00282e7015204042128639064100ae001800517de003c2cb92ea802f000c5f782cf0402026c00b807f00060014006815f17e211d41318275002649449a395a1136626bc2ae87d90ca239446708957166e14ea00bc003000a2fc45f782cf0ffe000c0028bf117de0404084863901ee419415f92dd10e2200c3438016804b392c455401b800600145f7828f0b2e3a0a006c003052500160de8003800a000c0a4801b0eb6003200dc01b000a000c0a4401b8006125402b8005804a006c006800500d2028a011c0e102d6356c0ab401ba53e00360158003092a0164002800d0032008c034801b0ed2000c009809700e5006e0028023001a00640018357014206e405d818f025e0384041801b02320da405e401b837202ec214842b058202f4046801a80e7008c002843301f234142798e7a80b3001405d8d7300450036001830111ae01cc00680230006435402c801280e700340118003000a01a486a400d8046000c0a4800c80a31bdc3c081830fc200cc0e78158801b01442e18877004601cc9a085c310ee295c6708023000a003403b85fd00062d745af8eef169d003643b8a591a0227ac32285b70e1e4b642fe800316ba00345af407781762874b3786fb2916056c06380e51ab601dc0ca80d30b1501de0d08dbb0a3901ce2e18a591a021c2c00180050176029c00891c30866063c07a842b0bfa11b4039934080231f8437c91f301fa00cc008838b086e0c7c2b280f8801b2014006405180ee21dc52b8ce10046000c0028085011201a41ab80a100a202960ae9380814301b404880f281132f8c15c955880d301a43c781a50af2356c0708130810b01dc43b8a5f18e6008c002808517b62f8c63b94951cc61d1434384ff01cd02160428022801b295c6708a5f18e61e0c482800c810b000c002805102ba08346ad93810cda024409891390339019e0ae806702d101de00180230306001405383571316050424a87e102d20c14070806780ce02449c04033806602b405d80fd05a200ca011c0230057000c180402391ae000c24a802b00ee000c04290d51eea18e401180050176021e0d485dc810b008c02bc003000a02ec0288049009f1e24aca815d0096026412887030d42328c10d82972ee24cc442288470da900ae002817b0047013c01188c719ae0012011c04f0372008c0018005001601dc00c8fbf1b0e015c3b4802a80af013c00580770046000c00280191f7e388452c8d01111610cc50d81b91dba02ec097820502321c5c5928cf30165013e0128087009e3b7403b802300064354100808500ad021e012804f1dba01dc011800321aa092c0018417010a1aca027c025000a008c05d804f02ba3d54044898b010e18e42ee85db006e1c1c1c982bd23e602acba74089800a01ae05d914f1ef6012a027c00500ba0804011800321aa388452c8a1b1af601ac043863f0c922fd45f98b73009e2ff2043c02300060d5c10090d5000a02ec6c38d050f9610cc0cb96592e9e46ac097406b839e001402e80bb229e0e6c7bd813d018e053c0aa8f551036022442e85eb0b2218d202ec0bb028e03f407c81f702a60e2c15a808680a3000c1824037830201bc15a86aa8047008c012c0030929008e028826b000a017400581ff0006001400c8013017621cc37081b9296e3dd452c8a570c7218fc324864b143634045188c3b004a222c3b48d7b006e2fcc5fb844d0e2e4784011405d84020144001805d1dba01ac02b80a100260212050c05b0141015e76e8003180e3004a41812900ad0286001800501760214b3586cd022204ec5138a7b1c0e3adc56540859eea21dc31c8a590506176a035c00302720c1202ec05104d6000c0028085035652dc0098a5914ae3dd450d8d0119c21924325888b00ba2ffc603918115661e0c97f405d9eea192c324863922e60172028c05100ee002c100405180ee002c03b805100060014042801280a321dc52c8a1b1af6295c6708077000a04dc02887cb010a01ac5d28c0f08f63ac46508bf510064cc45f284a702f901ae0028077010a21dc09b826b000602ec0528b6502fe01ac0cd8d050866180c0508bfc833701dc3e586390302176c8328e2482ff000c5b2806f01c24f5c79f40a594c6243452b8ce100ee1e5c0528ba308f63ac41ca92b517e631c40ae951c81434f5c04c80d7000a02ec050819a810b02ec02d8085143a0e6c3828197074a05fc1cb405180ee001400180bb00a204dc0a380fd01f201bc21580e10cce07620d5c0bb026e051c07e80f900de) (ReplayFast.packedGroup 6 0x1bac047930b1b1e1bf434a869314de29c4236841f08f611f44f68a3502c2248c48c87a90f4e057c4e181eb0a4a14b407780cf0bae17ec274401b8006003400d8201002e00240008bef013a1be43f0818323e6029c173826704c6107c1db8141048606cc3bb801f0f82200c40d8e55115a0644435834314fa3924335401f9682545c24a97710bd2042c045913e8037000c1188017800a000c0008bef0022005c00785971d0a0b3c004806901760254052806d015a1fdc0488131025e067489c820c802f000c04e8009000201a417387e103661ddc100801117de025480d826313160d5c0a08067059e005c34587f1100621ac0124017839e2f9a008c005000600045f7809d04020024008828f001e165c375801700ee063420f8d8f007a010200bc00317de000400480110b2e0a3c100809d00d20b9c0e2804306d6098a004c00317e200ac002800317de2fc423a843b0402000404e86f90fc2060c05382e704c60edc13a84250486049472a400180060014006801707ea080404e809b0dc62fbc000815f004e011c17387712d0244c41e7801b031a16dc3228461003e002423d8243006e255c48a896b06e603fca514009801a001437187710b6e191400f8461079e44c4b40802d006e255c48a891712d6250c4e583730d2a29f453d89bb1a0227048b1807d016a03c40048df30a6100b600680052d021b8c23f8abb12d6248c5378a7512ae271472489bb089e071c06a81790bf602d41b880f0803f46044078a7d14f639244e0831d0e89006e002800301362fbc100809d008e0b9c89896810ee2009c00f8001002e02ec0ae801b04c6018c40185971f5600b40b980e90e0a33ba00dc003000a00341fa809d01361b8c5f7806b051e003c2cb801b0c96192402c89150d2a25cc066401b80060014147809b17de0274633801b14de1a1ca734059800a0034325864912ae24544b589730d260332023c003000a0034013801f0002005c100809d01361b8c5f78495008e098c20f8059051e003c2cb8acb1b1e15ac53e8a7b0c9618444dd8d0127660d0ca1d8bec80b304dc016404782ba026402d81a30266468c07981d526625dc40954037800a113c041402da66205742ed8f5500de158c7128036804f0014001801f0d76005c05d8201013a026c3718bef0d3200cc01e828f001e165c236841f08fe11f40a68a2714f63c8c3cf8585151e34c43b8823905ce016c1d1401f860a0006001800d000a005c100809d01361b8c5f78027003e0b9c3b89681226200b40c68461008e16dc322800104c60edc20f824300c6200c2cb880f08c6016434a896b0a0a255a02cc003000a2fbc6c18a7d14f6394441d839101f60992000c003017602740178187021a05840b680011b6e5dc409a85e908da39a406b81d309fe046cb7a828e808f000c01380170402027404d86e317de106420f803c805b000c17380bb0402026c5f7809d01da037408080a927ae19b413180ad028604c403191ab1006165c6b685990f8a477408e401f8006009c00b80bb0402027404d86e317de09ac04f812704c6107c01e802d0d2a1a4c0018005031a026c37181b308c61dbc245892312d6257400f95cd2615007e00680050fb2007c96c844f14de20c43dc834101a232c2016c0050006063432285b7024e098c13586e31b064bc453e8a7b0fb21f5c3dc89bb1a0200b41a092d9028a1d9c0d9876f0e3100f60018005013a1a64019828f001e165c565814d14f5009e00180170176009c11880dd02020424049856f01f20cecab68130804f000c00b820101362fbc013823100060b9c04e80a900ba098c2cb8062804f000c00b80bb012608c200bc003000a009c173804702be0f3c04d8bef0402027489880170d762fc423a843b007a098c21282211336394468089a5136629f468a8f0b0162184c629403d80060014006804702be026c5f7809d004e0b9cb408771002e2fc4015847508760804371803d031a118402c864523860afc96e8a75101e1a544868b0e80b3000c002809d17e200ac00b802705ce011c01e815f079e026c5f7820122621dc435d847508761b8c231804d0f96043c31c82bf00fe4b72026c0052b9a4b1201ec003000a00340af83cf01362fbc10091310ee21e5c5f8847508761b8c125803d057e4b7468a8f49101e1a1c34a8a6f14ea071c2f3896b0f723924486801f09fe12dc38b826d0e9100f60068005079e44c4b40847508761b8c31c864b0c92176c48a891709b60dcc53e8a7b15022a0c3dc89a5121a33440588209161e2b4c1da803c808f000c01380170d762fc4100809b17de045c096800500060274173913108ea10ec13183b7084a018c4cd8e51101e26944d98e6d1e15009e001800500e601c4009826317e2027404d826b008e057c02680170d762fbc23a843b04021a6402c81b30ede122c0138639057e01fe7a4880f03861e7a038c00300b601cc023809d013609ac0af804d002e1aec5f8802b17de01240c9807f010a18e403882bf0fce02041988803101e204414a86b10f3e094c57c81910949021634c8115021e18c42a281511ea901fe0018005002e027404d826b008e01cc0af804d17e200ac5f792df25ba1f2c0f7404d800a0034001818d17de2fc423a843b04021b8c41886450b6e470c1a38345057e4b745378a75101e204434a89ed121a0134491896b09f6)))) (q (q (ReplayFast.packedGroup 5 0x1a1c27d85e70a5a137427f8f891256288200fc0150033004400380010096143c00c86a50bcd0056000801b0022002405d80350029006e12580108033143ca2685ec802b038c04388730cda4a4a008c007060900260018bef000e057c5f8801105ce08041e7800904ea000c002826308ea10ec00090631a02269496280c51a2a10243e588170c720a7c01d40098006026c00882e7000200240d9877d01b608045f88035001e12ac02684db0352177a008c009001700043c480072b2a01240b1804e8013000c0028bf117de001c0af8001059e002417381cf079e0efc9a34009800a000c1678bf117de001c0af80010012098c00983b9268e037c22d400980ea0002003c00701760004080810910e615bc38084f6800f001c00080090d46040408485e70cda510a004c0050006001c005800f051e06e404d805514de1ee400482e7021206cc26d8ae08013001c000881f0f122ab40304007800a000c004800705ce080404d8001021200840bd81b309b629bc147800f0efa51d2004c003000e08045f78bf10012098c13a83b7000a11d4080869d20c50026003818b0001001e0008789000e027caca8162800f001c05d8092800f000c00282cf040200045f8843b000e29ec68080c519b6037a003c00317de073c100800100ea005440197008003000465a8003059e163c0018005000200240dc82cf0c7e025c005800f013a001c0af81a70022098c00b8bf1017601a40b382e706ae05ac12180bf0186081421981b3111e1ddc022827b14dd005e00295a3298100460018005001a0b3c0e58009034e00040dc863f012e0274005828f0dd6003c00c816f17e20b9ca60843b14e229a453a8a35134626e448691e120aa11c4533819912460ca4008886d01722b4a008c00d0006004400b852d079204fc0bc840f0196134200bc62308061eb2008c003068e0d1420084fb0a5a188a004c003059e163c0028003000206e4005828f001e0b3c04b809d0c7e222453787b90136002417387711f26136c08483048013000c00081b900160a3c00782cf012e004400b80bb0011005e0018005001a098c04e863f111229c451a91e114d226e44d186eb17e209d428b843b08de4f14204813f05420a9c15281848023000c002800d0002002c00c8bf108760e142e1800f0372027414782cf0c7e025c4448a71146a478453a890d14d226e44d18a6f12821ee404d801105ce015c3b8957502be3e4c10483cf039611c453384db0332248c138893913862b4c30085df1ab2032431181030245004606d800981260c12000c003000a08040088017031a19142db800907ea00043858bef013a006c147800f0b2e) (ReplayFast.packedGroup 4 0x140c68d83107629ea006c0050006001c04d800b002606cc007818d0c8a000413e8201001a22241738a6f0f72139414780110929003e001800f0319004e00180070002116c45a82310022001c24a4011800600bc0b0822900f1003e2f982ce8017001c0058494801b000c000811f020a01d4089858d0859002e0018005001a00240dc820117de026c003818d0002106402f81b308c6098c20f83b705ce0bac208877d09fe1444287810b007e44fc161875500160a3c00784ab1f1211845108a2318ca286c4868a7120c64b0c96c8c6710da245c31c8031022a148c495400b800220840dc80332b564e8c250849c8013000c1188007800e00043c080d9014a00040038781001205947184009800a000c0008007012e00240dc806501d6098c167863f02ee01a40af801717e100260018005012e0b3c00380010f02036437b8bef0012098c0058eb114f64f643e5814b0071002e00080071f5e1e0406c806f0046199c2f084f1001602dc0c481708017000400380510051002600380eb0001001e0008007003a1c0c0b18872800f00640048007000209f41824009800a000c00f81db003a005420f80070026098c00d82010022002405d8bef01360004005907103660b9c1ab828f001e12ac3be83b3027629ec83180431b062acc4368343101a)) (q (ReplayFast.packedGroup 2 0xc00380090002118c0d9800d04c6026c39d8797091e030417383b71e8a1df44358714801f000c002800d04022fbc0038001092a0024131800b0136116c3e686ff102e123c1db800f0d0e1a4c34a807b00060014006820104c6001c0c6800b0c8a000439d8bf104ea0afc68a80c114de39447a2400f8006) (q (ReplayFast.packedGroup 1 0x8045f78007000212540048263031a002c322809b0366118c00792f11112363c349869514de200c3dc8e5100220a3c2728f8905ce1dac35086288023) (ReplayFast.packedGroup 0 0x2014c0048001080e0014001800d083e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h96 h100 h105 h107 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2804,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),Z3742,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1440,Z4148,Z1440,Z1440⟩,(R u44 Z2241 44)⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z3885,Z978,Z978⟩,Z1545,Z2379⟩,⟨⟨(R Z496 u43 43),Z3327,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1122 7),Z3970,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1747,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z668 70),Z3545,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1320 u122 122),Z4048,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1973 7),(R u120 Z2674 120)⟩⟩,⟨⟨⟨Z35,(R u120 Z2838 120),Z35,Z35⟩,⟨Z876,Z3782,Z876,Z876⟩,Z1466,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3208 u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z3911,Z1013,Z1013⟩,(R Z1582 u96 96),(R u107 Z2413 107)⟩,⟨⟨(R u44 Z543 44),Z3384,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1158,Z3988,Z1158,Z1158⟩,Z1822,Z2570⟩,⟨⟨(R u7 Z703 7),Z3579,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1365,Z4069,Z1365,Z1365⟩,Z2005,Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2892 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3823,Z905,Z905⟩,Z1488,Z2333⟩,⟨⟨(R u65 Z405 65),(R (R Z3260 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z3933,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,(R u44 Z2442 44)⟩,⟨⟨Z596,Z3434,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4010,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1890,Z2607⟩,⟨⟨(R u32 Z742 32),Z3629,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨Z1385,Z4089,Z1385,Z1385⟩,(R Z2086 u43 43),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2908 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z945,Z3863,Z945,Z945⟩,Z1526,Z2359⟩,⟨⟨Z450,Z3293,Z450,Z450⟩,⟨(R u70 Z1086 70),Z3950,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2488⟩,⟨⟨(R Z630 u69 69),Z3498,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1274,Z4029,Z1274,Z1274⟩,(R u70 Z1935 70),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z800 1),Z3697,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1411,Z4121,Z1411,Z1411⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2819,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3754,Z849,Z849⟩,⟨(R Z1450 u61 61),Z4153,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2276⟩,⟨⟨(R u71 Z309 71),(R (R Z3179 u58 58) u61 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z987,Z3898,Z987,Z987⟩,Z1550,Z2384⟩,⟨⟨Z506,Z3335,Z506,Z506⟩,⟨(R u7 Z1129 7),Z3976,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1768 u43 43),Z2537⟩,⟨⟨(R u70 Z676 70),Z3550,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1343,Z4054,Z1343,Z1343⟩,(R u7 Z1978 7),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2843,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3787,Z884,Z884⟩,(R Z1476 u125 125),Z2306⟩,⟨⟨(R u1 Z370 1),Z3231,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3917,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1586,Z2418⟩,⟨⟨Z559,Z3390,Z559,Z559⟩,⟨(R u32 Z1174 32),Z3994,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1864,Z2579⟩,⟨⟨(R u71 Z714 71),Z3596,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1373 u123 123),Z4074,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2022,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u120 Z2896 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z919,Z3833,Z919,Z919⟩,(R u32 Z1493 32),Z2337⟩,⟨⟨Z421,Z3265,Z421,Z421⟩,⟨Z1057,Z3937,Z1057,Z1057⟩,(R u1 Z1659 1),Z2464⟩,⟨⟨Z607,Z3446,Z607,Z607⟩,⟨Z1237,Z4014,Z1237,Z1237⟩,(R Z1901 u69 69),(R Z2618 u59 59)⟩,⟨⟨(R u32 Z755 32),Z3656,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1389,(R Z4106 u100 100),Z1389,Z1389⟩,Z2122,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2926 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z950,Z3873,Z950,Z950⟩,(R Z1531 u96 96),Z2363⟩,⟨⟨Z457,(R u120 Z3301 120),Z457,Z457⟩,⟨(R u70 Z1095 70),(R Z3956 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),Z3508,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1293 u58 58),Z4033,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z808 1),Z3707,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1421,Z4134,Z1421,Z1421⟩,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3759,Z858,Z858⟩,⟨(R Z1454 u61 61),Z4159,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2281⟩,⟨⟨(R u71 Z313 71),(R (R Z3183 u58 58) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3903,Z995,Z995⟩,Z1571,Z2392⟩,⟨⟨(R u107 Z516 107),Z3352,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u71 Z1144 71),Z3980,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 Z1789 107),Z2554⟩,⟨⟨Z686,Z3564,Z686,Z686⟩,⟨(R Z1347 u59 59),Z4058,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1993 71),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2847,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3803,Z894,Z894⟩,(R Z1480 u125 125),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),(R Z3236 u59 59),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z3923,Z1035,Z1035⟩,(R u32 Z1602 32),Z2422⟩,⟨⟨(R Z576 u108 108),Z3415,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u120 Z1202 120),Z4000,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1875 u5 5),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3615,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1377,Z4079,Z1377,Z1377⟩,(R u120 Z2045 120),Z2729⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2900 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z3840,Z928,Z928⟩,Z1499,Z2345⟩,⟨⟨Z431,(R u32 Z3271 32),Z431,Z431⟩,⟨(R u6 Z1067 6),Z3942,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),Z2475⟩,⟨⟨Z613,Z3470,Z613,Z613⟩,⟨(R u121 Z1252 121),Z4018,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1912 6),Z2624⟩,⟨⟨Z772,Z3668,Z772,Z772⟩,⟨(R u32 Z1393 32),(R Z4111 u100 100),(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u44 Z2130 44),Z2760⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2943 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z3877,Z963,Z963⟩,(R u32 Z1536 32),Z2368⟩,⟨⟨Z466,(R Z3313 u96 96),Z466,Z466⟩,⟨(R u70 Z1102 70),Z3962,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z3515,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1300,Z4039,Z1300,Z1300⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨(R u65 Z821 65),Z3713,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1426 u96 96),Z4139,(R Z1426 u96 96),(R Z1426 u96 96)⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2834 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3775,Z868,Z868⟩,⟨Z1459,Z4166,Z1459,Z1459⟩,Z2289⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3204,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3907,Z1001,Z1001⟩,Z1576,(R u107 Z2409 107)⟩,⟨⟨Z528,Z3376,Z528,Z528⟩,⟨(R u71 Z1152 71),Z3984,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1804 44),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3572,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1351,Z4063,Z1351,Z1351⟩,(R u71 Z2000 71),Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2886 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3811,Z898,Z898⟩,(R u32 Z1484 32),Z2329⟩,⟨⟨Z391,Z3247,Z391,Z391⟩,⟨Z1043,Z3927,Z1043,Z1043⟩,(R u32 Z1610 32),Z2432⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,⟨(R u57 Z1223 57),Z4004,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3620,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u32 Z1381 32),Z4084,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u57 Z2072 57),Z2738⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2904 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z935,Z3859,Z935,Z935⟩,Z1514,Z2355⟩,⟨⟨Z440,(R u32 Z3280 32),Z440,Z440⟩,⟨(R u6 Z1074 6),Z3946,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1687 u105 105),(R Z2484 u108 108)⟩,⟨⟨Z622,Z3483,Z622,Z622⟩,⟨(R u121 Z1260 121),Z4024,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1923 6),Z2633⟩,⟨⟨(R Z790 u96 96),Z3686,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨Z1404,Z4116,Z1404,Z1404⟩,Z2161,Z2771⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3096,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z974,Z3881,Z974,Z974⟩,(R u32 Z1540 32),Z2374⟩,⟨⟨Z473,Z3320,Z473,Z473⟩,⟨(R u7 Z1113 7),Z3966,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1743 u100 100),(R u121 Z2519 121)⟩,⟨⟨Z656,Z3522,Z656,Z656⟩,⟨Z1312,Z4043,Z1312,Z1312⟩,(R u7 Z1962 7),Z2661⟩,⟨⟨(R u65 Z830 65),Z3735,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1431,Z4144,Z1431,Z1431⟩,(R u44 Z2237 44),(R u120 Z2793 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2806,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z840,Z3746,Z840,Z840⟩,⟨Z1442,Z4150,Z1442,Z1442⟩,(R u44 Z2242 44)⟩,⟨⟨(R u71 Z302 71),(R (R Z3104 u108 108) u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z3886,Z981,Z981⟩,Z1546,Z2380⟩,⟨⟨(R Z500 u43 43),Z3328,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u7 Z1124 7),Z3973,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z670 70),Z3546,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1321 u122 122),Z4049,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),Z2675⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2839 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3783,Z878,Z878⟩,Z1468,(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1017,Z3912,Z1017,Z1017⟩,(R Z1583 u96 96),(R u107 Z2414 107)⟩,⟨⟨Z548,Z3385,Z548,Z548⟩,⟨Z1163,(R Z3991 u100 100),Z1163,Z1163⟩,Z1852,Z2571⟩,⟨⟨(R u7 Z704 7),Z3589,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1370 u123 123),Z4070,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2011,Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2893 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3824,Z907,Z907⟩,Z1490,Z2334⟩,⟨⟨(R u65 Z408 65),(R Z3261 u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1054 u69 69),Z3934,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),(R u44 Z2448 44)⟩,⟨⟨Z599,Z3441,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4011,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1892,Z2613⟩,⟨⟨(R u32 Z745 32),Z3635,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R u32 Z1386 32),(R Z4102 u100 100),(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2117,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2909 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,Z3864,Z947,Z947⟩,(R Z1528 u96 96),Z2360⟩,⟨⟨Z451,(R u120 Z3295 120),Z451,Z451⟩,⟨(R u70 Z1089 70),Z3951,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R u57 Z2490 57)⟩,⟨⟨(R Z631 u69 69),Z3500,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1277,Z4030,Z1277,Z1277⟩,(R u70 Z1938 70),Z2643⟩,⟨⟨(R u1 Z802 1),Z3701,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1415,Z4122,Z1415,Z1415⟩,(R (R Z2169 u108 108) u122 122),(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z850,Z3756,Z850,Z850⟩,⟨(R Z1451 u61 61),Z4155,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2277⟩,⟨⟨(R u71 Z310 71),(R (R Z3180 u58 58) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3900,Z988,Z988⟩,Z1552,Z2385⟩,⟨⟨(R u107 Z507 107),Z3337,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u7 Z1130 7),Z3977,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1783 107),Z2541⟩,⟨⟨(R u70 Z677 70),Z3557,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1344 u59 59),Z4055,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1979,Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2844,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3789,Z886,Z886⟩,(R Z1477 u125 125),Z2317⟩,⟨⟨(R u1 Z373 1),(R (R Z3232 u59 59) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z3918,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u32 Z1589 32),(R u107 Z2419 107)⟩,⟨⟨Z565,Z3408,Z565,Z565⟩,⟨(R Z1186 u56 56),Z3997,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1866,Z2580⟩,⟨⟨(R u71 Z717 71),Z3611,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1374 u123 123),Z4075,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z2034 u56 56),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u120 Z2897 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z921,Z3835,Z921,Z921⟩,(R u32 Z1494 32),Z2339⟩,⟨⟨Z422,Z3267,Z422,Z422⟩,⟨(R u6 Z1060 6),Z3938,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1661,Z2465⟩,⟨⟨Z609,Z3458,Z609,Z609⟩,⟨(R u121 Z1246 121),Z4015,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1902 u69 69),(R Z2619 u59 59)⟩,⟨⟨(R u32 Z758 32),Z3661,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1390,(R Z4107 u100 100),Z1390,Z1390⟩,Z2124,Z2753⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2927 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z3874,Z951,Z951⟩,(R Z1533 u96 96),Z2365⟩,⟨⟨Z459,Z3302,Z459,Z459⟩,⟨(R u70 Z1097 70),Z3957,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z642 6),Z3509,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1294 u58 58),Z4034,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2647⟩,⟨⟨(R u1 Z809 1),Z3708,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1422 u96 96),Z4135,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2829 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3762,Z860,Z860⟩,⟨Z1455,Z4160,Z1455,Z1455⟩,Z2283⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3184 u58 58),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z997,Z3904,Z997,Z997⟩,Z1572,Z2396⟩,⟨⟨(R u107 Z519 107),Z3372,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u71 Z1146 71),Z3981,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1795 u100 100),Z2560⟩,⟨⟨(R u7 Z688 7),Z3566,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1348 u59 59),Z4060,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1994 71),(R u120 Z2691 120)⟩⟩,⟨⟨⟨Z88,Z2849,Z88,Z88⟩,⟨Z895,Z3805,Z895,Z895⟩,Z1481,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z383 1),(R (R Z3237 u59 59) u61 61),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1037,Z3924,Z1037,Z1037⟩,(R u32 Z1607 32),Z2424⟩,⟨⟨(R Z577 u108 108),Z3417,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1210 u96 96),Z4001,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1876 u5 5),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3616,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1378,Z4081,Z1378,Z1378⟩,(R u120 Z2051 120),Z2730⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2901 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z3841,Z929,Z929⟩,Z1500,Z2346⟩,⟨⟨Z433,(R u32 Z3274 32),Z433,Z433⟩,⟨(R u6 Z1069 6),Z3943,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2477⟩,⟨⟨Z616,Z3471,Z616,Z616⟩,⟨(R u121 Z1255 121),(R Z4020 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1914 6),Z2626⟩,⟨⟨Z778,Z3670,Z778,Z778⟩,⟨(R u32 Z1394 32),(R Z4112 u100 100),(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u44 Z2132 44),Z2761⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z964,Z3878,Z964,Z964⟩,(R u32 Z1537 32),Z2369⟩,⟨⟨Z468,Z3317,Z468,Z468⟩,⟨(R u70 Z1103 70),Z3963,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3517,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1306,Z4040,Z1306,Z1306⟩,(R u70 Z1951 70),Z2655⟩,⟨⟨(R u65 Z824 65),Z3725,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1427 u96 96),Z4140,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R u44 Z2234 44),(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2835 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3776,Z872,Z872⟩,⟨Z1460,Z4167,Z1460,Z1460⟩,Z2294⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3908,Z1002,Z1002⟩,Z1578,Z2410⟩,⟨⟨(R u44 Z534 44),Z3378,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u71 Z1153 71),Z3985,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1807 44),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3574,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1353,(R Z4065 u100 100),Z1353,Z1353⟩,(R u71 Z2002 71),Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2887 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3816,Z900,Z900⟩,(R u32 Z1485 32),Z2330⟩,⟨⟨(R u65 Z396 65),Z3257,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3928,Z1045,Z1045⟩,(R u32 Z1611 32),Z2435⟩,⟨⟨Z583,Z3427,Z583,Z583⟩,⟨(R u57 Z1225 57),Z4005,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,Z2594⟩,⟨⟨(R u71 Z732 71),Z3623,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u32 Z1382 32),Z4085,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u57 Z2074 57),Z2739⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2905 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,Z3860,Z937,Z937⟩,Z1516,Z2356⟩,⟨⟨Z442,(R u32 Z3283 32),Z442,Z442⟩,⟨(R u6 Z1076 6),Z3947,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,Z2485⟩,⟨⟨Z625,Z3488,Z625,Z625⟩,⟨(R u121 Z1261 121),Z4025,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1924 6),Z2636⟩,⟨⟨Z792,Z3689,Z792,Z792⟩,⟨Z1405,Z4117,Z1405,Z1405⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z975,Z3882,Z975,Z975⟩,(R u32 Z1541 32),Z2376⟩,⟨⟨Z474,Z3321,Z474,Z474⟩,⟨(R u7 Z1116 7),Z3967,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z661 70),Z3524,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1317 u122 122),Z4045,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),Z2662⟩,⟨⟨(R u65 Z832 65),Z3737,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1433,Z4145,Z1433,Z1433⟩,(R u44 Z2238 44),(R u120 Z2794 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3749,Z845,Z845⟩,⟨Z1445,Z4151,Z1445,Z1445⟩,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z303 71),Z3158,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z3896,Z982,Z982⟩,Z1547,Z2381⟩,⟨⟨Z503,Z3331,Z503,Z503⟩,⟨(R u7 Z1126 7),Z3974,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1752,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z673 70),Z3547,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1322,(R Z4051 u100 100),Z1322,Z1322⟩,(R u7 Z1976 7),Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2840 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3784,Z880,Z880⟩,Z1471,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,(R Z3915 u100 100),Z1019,Z1019⟩,(R Z1584 u96 96),(R u107 Z2415 107)⟩,⟨⟨Z554,Z3386,Z554,Z554⟩,⟨Z1164,(R Z3992 u100 100),Z1164,Z1164⟩,Z1860,Z2573⟩,⟨⟨(R u7 Z706 7),Z3591,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1371 u123 123),Z4071,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2013,Z2713⟩⟩,⟨⟨⟨Z161,(R u120 Z2894 120),Z161,Z161⟩,⟨Z913,Z3825,Z913,Z913⟩,Z1491,Z2335⟩,⟨⟨(R u65 Z411 65),(R (R Z3263 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1055 u69 69),Z3935,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1647 1),Z2459⟩,⟨⟨(R Z601 u5 5),Z3443,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4012,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,(R Z2615 u59 59)⟩,⟨⟨(R u32 Z749 32),Z3645,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R u32 Z1387 32),(R Z4104 u100 100),(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u44 Z2118 44),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2910 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z948,Z3866,Z948,Z948⟩,(R Z1529 u96 96),Z2361⟩,⟨⟨Z453,Z3296,Z453,Z453⟩,⟨(R u70 Z1091 70),Z3952,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,(R u57 Z2493 57)⟩,⟨⟨Z633,Z3501,Z633,Z633⟩,⟨(R Z1291 u58 58),Z4031,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z804 1),Z3703,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1416,Z4132,Z1416,Z1416⟩,(R u107 Z2214 107),(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3757,Z854,Z854⟩,⟨(R Z1452 u61 61),Z4156,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2278⟩,⟨⟨(R u71 Z311 71),(R (R Z3181 u58 58) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3901,Z990,Z990⟩,Z1553,Z2386⟩,⟨⟨(R u107 Z510 107),Z3339,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1139 71),Z3978,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2545⟩,⟨⟨(R u70 Z679 70),Z3559,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1345 u59 59),Z4056,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1988 71),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2845,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3792,Z889,Z889⟩,(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),(R (R Z3233 u59 59) u61 61),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z3921,Z1032,Z1032⟩,(R u32 Z1590 32),(R u107 Z2420 107)⟩,⟨⟨Z574,Z3412,Z574,Z574⟩,⟨(R u120 Z1193 120),Z3998,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1869,Z2583⟩,⟨⟨(R u71 Z720 71),Z3613,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1375,Z4076,Z1375,Z1375⟩,(R Z2035 u56 56),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2898 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3837,Z925,Z925⟩,(R u32 Z1496 32),Z2341⟩,⟨⟨Z424,(R u32 Z3268 32),Z424,Z424⟩,⟨(R u6 Z1063 6),Z3940,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2469⟩,⟨⟨Z610,Z3467,Z610,Z610⟩,⟨(R u121 Z1249 121),Z4016,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨Z761,Z3663,Z761,Z761⟩,⟨Z1391,(R Z4108 u100 100),Z1391,Z1391⟩,Z2126,Z2758⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2928 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z3875,Z952,Z952⟩,Z1534,Z2366⟩,⟨⟨Z460,(R u120 Z3304 120),Z460,Z460⟩,⟨(R u70 Z1099 70),Z3958,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3510,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1295 u58 58),(R Z4036 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2649⟩,⟨⟨(R u1 Z811 1),Z3710,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1423 u96 96),Z4137,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2830 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3763,Z863,Z863⟩,⟨Z1456,Z4161,Z1456,Z1456⟩,Z2285⟩,⟨⟨Z315,Z3198,Z315,Z315⟩,⟨Z998,Z3905,Z998,Z998⟩,Z1573,Z2398⟩,⟨⟨Z521,Z3373,Z521,Z521⟩,⟨(R u71 Z1148 71),Z3982,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1801 44),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3568,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1349,Z4061,Z1349,Z1349⟩,(R u71 Z1997 71),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2850,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3806,Z896,Z896⟩,(R u32 Z1482 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3245,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1039,Z3925,Z1039,Z1039⟩,(R u32 Z1608 32),(R u107 Z2425 107)⟩,⟨⟨(R Z578 u108 108),Z3418,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1216,Z4002,Z1216,Z1216⟩,Z1880,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3617,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1379,Z4082,Z1379,Z1379⟩,(R Z2059 u100 100),Z2733⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2902 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z931,Z3854,Z931,Z931⟩,Z1512,Z2348⟩,⟨⟨Z434,Z3276,Z434,Z434⟩,⟨(R u6 Z1071 6),Z3944,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),(R Z2482 u108 108)⟩,⟨⟨Z618,Z3472,Z618,Z618⟩,⟨(R u121 Z1257 121),Z4021,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1915 6),Z2630⟩,⟨⟨(R Z786 u96 96),Z3675,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1395,Z4114,Z1395,Z1395⟩,Z2135,Z2762⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3052,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z972,Z3879,Z972,Z972⟩,(R u32 Z1538 32),Z2371⟩,⟨⟨Z469,Z3318,Z469,Z469⟩,⟨Z1105,Z3964,Z1105,Z1105⟩,(R Z1741 u100 100),Z2511⟩,⟨⟨(R u6 Z651 6),Z3519,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1307,Z4041,Z1307,Z1307⟩,Z1952,Z2656⟩,⟨⟨(R u65 Z826 65),Z3727,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1428,Z4141,Z1428,Z1428⟩,(R u44 Z2235 44),(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2836 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3778,Z873,Z873⟩,Z1462,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3909,Z1003,Z1003⟩,Z1579,Z2411⟩,⟨⟨Z538,Z3380,Z538,Z538⟩,⟨(R u71 Z1155 71),Z3986,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1810 44),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3575,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1354,Z4066,Z1354,Z1354⟩,(R u71 Z2003 71),Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2890 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3817,Z902,Z902⟩,Z1486,Z2331⟩,⟨⟨(R u65 Z399 65),(R (R Z3258 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3929,Z1048,Z1048⟩,(R u32 Z1612 32),(R u44 Z2436 44)⟩,⟨⟨Z584,Z3432,Z584,Z584⟩,⟨(R u57 Z1226 57),Z4006,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,Z2598⟩,⟨⟨Z735,Z3625,Z735,Z735⟩,⟨Z1383,Z4087,Z1383,Z1383⟩,(R u57 Z2081 57),Z2742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2906 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z3861,Z939,Z939⟩,Z1517,Z2357⟩,⟨⟨Z443,Z3291,Z443,Z443⟩,⟨(R u6 Z1077 6),Z3948,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,(R Z2486 u108 108)⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1263,Z4026,Z1263,Z1263⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨(R u1 Z795 1),Z3690,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1409,Z4118,Z1409,Z1409⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3100 u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z976,Z3883,Z976,Z976⟩,(R u32 Z1543 32),Z2377⟩,⟨⟨Z477,Z3323,Z477,Z477⟩,⟨(R u7 Z1118 7),Z3968,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1745 u100 100),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z664 70),Z3531,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1318 u122 122),Z4046,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),Z2663⟩,⟨⟨(R u65 Z834 65),Z3739,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1434,Z4146,Z1434,Z1434⟩,(R u44 Z2239 44),Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3752,Z847,Z847⟩,⟨Z1449,Z4152,Z1449,Z1449⟩,(R u44 (R Z2245 u43 43) 44)⟩,⟨⟨(R u71 Z308 71),Z3178,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3897,Z986,Z986⟩,Z1549,Z2382⟩,⟨⟨(R u107 Z504 107),Z3333,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1127 7),Z3975,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1758,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z674 70),Z3548,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1336,Z4052,Z1336,Z1336⟩,(R u7 Z1977 7),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2841 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3786,Z882,Z882⟩,Z1475,Z2304⟩,⟨⟨Z368,Z3211,Z368,Z368⟩,⟨Z1022,(R Z3916 u100 100),Z1022,Z1022⟩,(R Z1585 u96 96),Z2416⟩,⟨⟨Z556,Z3388,Z556,Z556⟩,⟨(R u32 Z1168 32),Z3993,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1863,Z2577⟩,⟨⟨Z709,Z3593,Z709,Z709⟩,⟨(R Z1372 u123 123),Z4072,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2016,(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z162,(R u120 Z2895 120),Z162,Z162⟩,⟨Z916,Z3830,Z916,Z916⟩,(R u32 Z1492 32),Z2336⟩,⟨⟨(R Z417 u105 105),Z3264,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1056 u69 69),Z3936,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),Z2463⟩,⟨⟨(R Z602 u5 5),Z3445,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4013,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),(R Z2616 u59 59)⟩,⟨⟨(R u32 Z751 32),Z3654,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R u32 Z1388 32),(R Z4105 u100 100),(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u44 Z2121 44),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2911 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z949,Z3868,Z949,Z949⟩,(R Z1530 u96 96),Z2362⟩,⟨⟨Z454,(R u120 Z3298 120),Z454,Z454⟩,⟨(R u70 Z1093 70),(R Z3955 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z635 6),Z3505,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1292 u58 58),Z4032,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z806 1),Z3706,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1417,Z4133,Z1417,Z1417⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3758,Z856,Z856⟩,⟨(R Z1453 u61 61),Z4157,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2280⟩,⟨⟨(R u71 Z312 71),(R Z3182 u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3902,Z992,Z992⟩,Z1560,Z2390⟩,⟨⟨(R u107 Z513 107),Z3341,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1142 71),Z3979,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 Z1786 107),Z2548⟩,⟨⟨Z682,Z3563,Z682,Z682⟩,⟨(R Z1346 u59 59),Z4057,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1991 71),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2846,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3801,Z892,Z892⟩,(R Z1479 u125 125),(R Z2324 u105 105)⟩,⟨⟨(R u1 Z377 1),(R (R Z3234 u59 59) u61 61),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,Z3922,Z1034,Z1034⟩,(R u32 Z1601 32),(R u107 Z2421 107)⟩,⟨⟨(R Z575 u108 108),Z3413,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u120 Z1196 120),Z3999,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨(R u71 Z721 71),Z3614,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1376 32),(R Z4078 u100 100),(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u120 Z2040 120),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2899 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z926,Z3839,Z926,Z926⟩,(R u32 Z1497 32),Z2343⟩,⟨⟨Z425,Z3270,Z425,Z425⟩,⟨(R u6 Z1065 6),Z3941,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2471⟩,⟨⟨Z612,Z3469,Z612,Z612⟩,⟨(R u121 Z1251 121),Z4017,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1909 6),Z2623⟩,⟨⟨Z769,Z3665,Z769,Z769⟩,⟨(R u32 Z1392 32),(R Z4110 u100 100),(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u44 Z2128 44),Z2759⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z953,Z3876,Z953,Z953⟩,(R u32 Z1535 32),Z2367⟩,⟨⟨Z463,(R u120 Z3307 120),Z463,Z463⟩,⟨(R u70 Z1100 70),Z3961,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3512,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1296,Z4037,Z1296,Z1296⟩,(R u70 Z1949 70),Z2650⟩,⟨⟨Z814,Z3712,Z814,Z814⟩,⟨(R Z1424 u96 96),Z4138,(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2833 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3771,Z866,Z866⟩,⟨Z1457,Z4165,Z1457,Z1457⟩,Z2287⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3200,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3906,Z1000,Z1000⟩,Z1575,(R Z2404 u43 43)⟩,⟨⟨Z527,Z3375,Z527,Z527⟩,⟨(R u71 Z1150 71),Z3983,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1803,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3570,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1350,Z4062,Z1350,Z1350⟩,(R u71 Z1999 71),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3810,Z897,Z897⟩,(R u32 Z1483 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3246,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3926,Z1041,Z1041⟩,(R u32 Z1609 32),(R u107 Z2427 107)⟩,⟨⟨(R Z579 u108 108),Z3424,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1220 57),Z4003,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1881,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3619,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u32 Z1380 32),Z4083,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u57 Z2070 57),Z2736⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2903 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z933,Z3858,Z933,Z933⟩,Z1513,Z2351⟩,⟨⟨Z437,(R u32 Z3277 32),Z437,Z437⟩,⟨(R u6 Z1073 6),Z3945,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1685 65),(R Z2483 u108 108)⟩,⟨⟨Z619,Z3477,Z619,Z619⟩,⟨(R u121 Z1258 121),Z4023,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1921 6),Z2632⟩,⟨⟨(R Z789 u96 96),Z3677,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨Z1403,Z4115,Z1403,Z1403⟩,(R Z2142 u58 58),Z2770⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3074 u58 58) u59 59),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z973,Z3880,Z973,Z973⟩,(R u32 Z1539 32),Z2372⟩,⟨⟨Z472,Z3319,Z472,Z472⟩,⟨Z1110,Z3965,Z1110,Z1110⟩,(R Z1742 u100 100),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z653 6),Z3521,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1309,Z4042,Z1309,Z1309⟩,Z1958,Z2657⟩,⟨⟨(R u65 Z828 65),Z3733,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1430,Z4142,Z1430,Z1430⟩,(R u44 Z2236 44),(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2837 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3780,Z875,Z875⟩,Z1465,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3910,Z1004,Z1004⟩,(R Z1581 u96 96),Z2412⟩,⟨⟨(R u44 Z540 44),Z3382,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u71 Z1156 71),Z3987,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u44 Z1816 44),Z2568⟩,⟨⟨(R u7 Z701 7),Z3577,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1360,Z4068,Z1360,Z1360⟩,(R u71 Z2004 71),Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2891 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3818,Z903,Z903⟩,Z1487,Z2332⟩,⟨⟨(R u65 Z402 65),(R (R Z3259 u123 123) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1051 u69 69),Z3930,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u32 Z1613 32),Z2439⟩,⟨⟨Z590,Z3433,Z590,Z590⟩,⟨(R u57 Z1229 57),Z4009,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,Z2601⟩,⟨⟨Z739,Z3627,Z739,Z739⟩,⟨Z1384,Z4088,Z1384,Z1384⟩,(R u57 Z2083 57),Z2745⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2907 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z942,Z3862,Z942,Z942⟩,Z1525,Z2358⟩,⟨⟨Z448,(R u120 Z3292 120),Z448,Z448⟩,⟨Z1079,Z3949,Z1079,Z1079⟩,Z1699,(R Z2487 u108 108)⟩,⟨⟨(R Z628 u69 69),Z3495,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z4027,Z1269,Z1269⟩,Z1926,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3696,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1410,Z4120,Z1410,Z1410⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3884,Z977,Z977⟩,(R u32 Z1544 32),Z2378⟩,⟨⟨Z480,Z3325,Z480,Z480⟩,⟨(R u7 Z1120 7),Z3969,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z667 70),Z3534,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1319 u122 122),Z4047,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1971 7),Z2667⟩,⟨⟨(R u65 Z835 65),Z3741,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1436,Z4147,Z1436,Z1436⟩,(R u44 Z2240 44),Z2797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
