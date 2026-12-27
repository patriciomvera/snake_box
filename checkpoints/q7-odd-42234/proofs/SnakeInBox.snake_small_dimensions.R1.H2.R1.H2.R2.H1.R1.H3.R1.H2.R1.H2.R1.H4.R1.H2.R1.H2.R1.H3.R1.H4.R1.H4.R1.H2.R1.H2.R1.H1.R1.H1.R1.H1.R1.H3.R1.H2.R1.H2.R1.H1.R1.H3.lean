import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2458539 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 102264782405656) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833759) (lf 123710025195679)) (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 15637979273) (lf 13208364209916567371846)) (node (node (lf 87421443301523) (lf 3506547) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608782372) (lf 1712333) (lf 9298226494919463764140)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 94905178124558541550600218) (lf 104576584825608357357895706) (lf 8523833435))) (node (node (node (lf 1597603) (lf 3227927) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 14630469672) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 141302345490653)) (node (node (lf 1450129) (lf 3162443) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 139652607492186) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 66527500755045)) (node (node (lf 84122774184073) (lf 3473789) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947542) (lf 14698569923) (lf 131407411994831)) (node (node (lf 86441664369572614550798358) (lf 14630838362) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855786745484361882) (lf 53332555817045) (lf 140754468700348))) (node (node (node (lf 1122439) (lf 3309863) (lf 1122439) (lf 1122439)) (node (lf 31338833174565) (lf 15704948788) (lf 31338833174565) (lf 31338833174565)) (lf 15235375299) (lf 6913024067)) (node (node (lf 12013723795) (lf 3440987) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 16644915320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480331) (lf 130307900334251)) (node (node (lf 50031738707987) (lf 10200743941) (lf 50031738707987) (lf 50031738707987)) (lf 3825655861) (lf 121510330671253) (lf 17248919761)) (node (node (lf 6509830173) (lf 10201735192) (lf 6509830173) (lf 6509830173)) (lf 103916399665325) (lf 123709890977949) (lf 1153061708313116862))) (node (node (node (lf 1286277) (lf 3309875) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 12482953274) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 59930162274341)) (node (node (lf 117110136283283) (lf 3424615) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 7449862223) (lf 15906726117)) (node (node (lf 2214830107) (lf 15033171973) (lf 2214830107) (lf 2214830107)) (lf 3825541145) (lf 8120885333) (lf 1666398938913718322)) (node (node (lf 6644129827) (lf 15033573472) (lf 6644129827) (lf 6644129827)) (lf 4228309039) (lf 9298167940976408625308) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 123155503644696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1144019321196232862) (lf 140202699612319)) (node (node (lf 1433735) (lf 3473729) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 15301640278) (lf 11879686309) (lf 11879686309)) (lf 127556637982856) (lf 128108608643239)) (node (node (lf 711652314142883974) (lf 3408249) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363464596172608667668) (lf 5839167571) (lf 1648378493358686254)) (node (node (lf 8117414157133615939732) (lf 1105960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 122610379350219) (lf 68726792364093))) (node (node (node (lf 172037) (lf 3195163) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 1916968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033746499) (lf 141302345474257)) (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 136354475212896) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 15638257893)) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091763) (lf 6241820755) (lf 140203773452495)) (node (node (lf 14966595743) (lf 15301927012) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 68725718605853) (lf 69826438225983))) (node (node (node (lf 1122313) (lf 3522857) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 102266795671606) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042086981) (lf 15369789635)) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 139654620758136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832738501) (lf 131407411765419)) (node (node (lf 102815008792731) (lf 12080021509) (lf 102815008792731) (lf 102815008792731)) (lf 3825655849) (lf 117112082825364) (lf 1153052362330144976)) (node (node (lf 123705863938201) (lf 12080783412) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021021) (lf 139103053766861) (lf 141304359002337))) (node (node (node (lf 1679517) (lf 3473717) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 126456320278586) (lf 129205167022243) (lf 129205167022243)) (lf 12027664488512300269574) (lf 13134568224772871192612)) (node (node (lf 117110136348821) (lf 3178861) (lf 117110136348821) (lf 117110136348821)) (lf 12148170915) (lf 13893198023) (lf 139104127639781)) (node (node (lf 2214830101) (lf 15435874309) (lf 2214830101) (lf 2214830101)) (lf 101717107974297) (lf 8120885273) (lf 15168323762)) (node (node (lf 11476983971) (lf 15436226662) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 69825498701911) (lf 3326211)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 136349643374616) (lf 125906229502117) (lf 125906229502117)) (lf 4228358177) (lf 1144037465621381278)) (node (node (lf 1695919) (lf 3424579) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 16912449622) (lf 15906218149) (lf 15906218149)) (lf 1486230763086635074) (lf 127008828350631)) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (lf 846777897163571364) (lf 6107619411) (lf 16040943823)) (node (node (lf 4228128799) (lf 12214919222) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 122610245001371) (lf 14020088513050138345532))) (node (node (node (lf 1220741) (lf 3522847) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 100067638165556) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 1153045214564941984)) (node (node (lf 5570224147) (lf 3359063) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 15705342052) (lf 12819243183) (lf 12819243183)) (lf 6241755211) (lf 1908967)) (node (node (lf 828750302635278484) (lf 3506559) (lf 828750302635278484) (lf 828750302635278484)) (lf 101717107859607) (lf 6241820741) (lf 17248936173)) (node (node (lf 12819095703) (lf 1917063) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 68725987057693) (lf 1720444884026638398))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 123157516910646) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15369543875) (lf 15504007331)) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 6376054855) (lf 1153052362061512880)) (node (node (lf 1335331) (lf 12483436602) (lf 1335331) (lf 1335331)) (lf 1135011022429913260) (lf 123709890928797) (lf 17249050873))) (node (node (node (lf 385041) (lf 3424567) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 128108474179749)) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 16040714439) (lf 139104127639725)) (node (node (lf 6241361941) (lf 16643981317) (lf 6241361941) (lf 6241361941)) (lf 101717040857240) (lf 8120967193) (lf 17181909224)) (node (node (lf 15235113123) (lf 16644186232) (lf 15235113123) (lf 15235113123)) (lf 69823216672815) (lf 52232909938719) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (node (lf 1026919682631049348) (lf 12214255656) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1441185969645944864) (lf 53332690051105)) (node (node (lf 401425) (lf 3227973) (lf 401425) (lf 401425)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 1044962122311188646)) (node (node (lf 18143619751945) (lf 3375485) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163456660) (lf 6107586579) (lf 16040911023)) (node (node (lf 6375596059) (lf 14228185172) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 999920078253801626) (lf 141304224522429))) (node (node (node (lf 73735) (lf 3178789) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 119858847760436) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13624729795) (lf 1859683)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 15705358438) (lf 16040452267) (lf 16040452267)) (lf 7315628109) (lf 16712016101)) (node (node (lf 1269787) (lf 1089543) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 12544200348022960848916) (lf 16040927409)) (node (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 105181121531399715324264476) (lf 140203773386943))) (node (node (node (lf 9887797121271134814212) (lf 3309873) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 136351656640566) (lf 102816082665643) (lf 102816082665643)) (lf 14295867589) (lf 1876069)) (node (node (lf 99516071190675) (lf 3457381) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 5302214727) (lf 68726792429645)) (node (node (lf 837756402579759250) (lf 704517) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639541) (lf 52232641470487) (lf 1007667)) (node (node (lf 2886000675) (lf 1187926) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 139103053717661) (lf 1157564759124410592))) (node (node (node (lf 385055) (lf 3359035) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 125358553464916) (lf 7315267629) (lf 7315267629)) (lf 13356277897) (lf 1062975421309026468)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (lf 33538930286643) (lf 1513254010252525584) (lf 16980484301)) (node (node (lf 12684861595) (lf 17046683653) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 51133398278171) (lf 140754200363192)) (node (node (lf 55528088969251) (lf 17046839422) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866551) (lf 69825364418591) (lf 3178761))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 116558433779736) (lf 55528894308389) (lf 55528894308389)) (lf 860289795624386718) (lf 140202833862863)) (node (node (lf 1433745) (lf 3375425) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (lf 127557309087940) (lf 13208364209916567371814)) (node (node (lf 100615582834835) (lf 3539315) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782356) (lf 15101206733) (lf 1957999)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 94905178115550791936065562) (lf 104576584816600607743361050) (lf 8523833403))) (node (node (node (lf 873787397950718084) (lf 3277079) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 15033172008) (lf 56628540153895) (lf 56628540153895)) (lf 5033730115) (lf 141302345490641)) (node (node (lf 1712273) (lf 3195211) (lf 1712273) (lf 1712273)) (node (lf 4228243499) (lf 125359358771296) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 57731273498665)) (node (node (lf 101715094462613) (lf 3506557) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 14698569875) (lf 131407411994799)) (node (node (lf 10805829787) (lf 15033171975) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 68725987057755) (lf 139104060407996))) (node (node (node (lf 1237127) (lf 3408169) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 136351522422836) (lf 26940786663433) (lf 26940786663433)) (lf 8338874188302428700867) (lf 6913024035)) (node (node (lf 14161207443) (lf 3490139) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 16913350780) (lf 1450033) (lf 1450033)) (lf 14027432133) (lf 130307900137643)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 120960574963908) (lf 17248919729)) (node (node (lf 6509830169) (lf 327697) (lf 6509830169) (lf 6509830169)) (lf 103916399665309) (lf 121510733455565) (lf 140203706269886))) (node (node (node (lf 1417349) (lf 3375413) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 119859250413626) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 13134568226422340206660)) (node (node (lf 99516339658901) (lf 3457383) (lf 99516339658901) (lf 99516339658901)) (lf 92484965266054652776169490) (lf 14027448523) (lf 16980484331)) (node (node (lf 1946378261) (lf 15033475168) (lf 1946378261) (lf 1946378261)) (lf 8120639529) (lf 5839167513) (lf 1859795)) (node (node (lf 11208532131) (lf 15301640209) (lf 11208532131) (lf 11208532131)) (lf 4228309023) (lf 1826911) (lf 3227907)))) (node (node (node (node (lf 548883) (lf 3211535) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 125354526933016) (lf 99517413499043) (lf 99517413499043)) (lf 1144019320927797406) (lf 1144037465621479630)) (node (node (lf 1695879) (lf 3522881) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 15435874390) (lf 12685025453) (lf 12685025453)) (lf 127557309087880) (lf 131407277777063)) (node (node (lf 819738705199775878) (lf 3424633) (lf 819738705199775878) (lf 819738705199775878)) (lf 103916265447573) (lf 6107603027) (lf 1648386740299874350)) (node (node (lf 1302559) (lf 12080021511) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 122610379350171) (lf 1711436586065690716))) (node (node (node (lf 303109) (lf 3244315) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 16643981352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570617411) (lf 141302345474209)) (node (node (lf 3422724115) (lf 3342673) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 138553498501216) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 136904835916005)) (node (node (lf 101715094446217) (lf 3408255) (lf 101715094446217) (lf 101715094446217)) (lf 101717107957927) (lf 5704933397) (lf 140203773452463)) (node (node (lf 10671579287) (lf 15435874311) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 68725987057749) (lf 1720444884832075870))) (node (node (node (lf 9739988966106397196292) (lf 3162411) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347826477860678582308) (lf 116560447045686) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11953868503918561476612) (lf 15369789603)) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 139654889193596) (lf 11879702701) (lf 11879702701)) (lf 15906480325) (lf 129207851638955)) (node (node (lf 120407194837147) (lf 12080685108) (lf 120407194837147) (lf 120407194837147)) (lf 3825655833) (lf 990909030104334484) (lf 1153052362330144944)) (node (node (lf 725166411895472272) (lf 12214255633) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100905971885) (lf 139103053766813) (lf 17249067257))) (node (node (node (lf 1679533) (lf 3522869) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 15704997946) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893165251) (lf 13134568226422339960868)) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 14966972619) (lf 130307900350669)) (node (node (lf 4093911069) (lf 15436128358) (lf 4093911069) (lf 4093911069)) (lf 136901614297269) (lf 8120967253) (lf 2039929)) (node (node (lf 12013854883) (lf 1916945) (lf 12013854883) (lf 12013854883)) (lf 69823216705591) (lf 69825498701903) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 138548666662936) (lf 810742502000967812) (lf 810742502000967812)) (lf 11806195463340117327904) (lf 1144036915530023070)) (node (node (lf 927837191354318982) (lf 3457347) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906349229) (lf 17046683734) (lf 15906349229) (lf 15906349229)) (lf 1486237360290627659) (lf 131407143297191)) (node (node (lf 18143619768341) (lf 3539321) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571348) (lf 5839151171) (lf 16040943791)) (node (node (lf 6375612447) (lf 12482723847) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 120410684874907) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3178785) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 102266661453876) (lf 127005875298467) (lf 127005875298467)) (lf 13624713411) (lf 9445746397716005126304)) (node (node (lf 3422773267) (lf 3408215) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 16712016103)) (node (node (lf 828746454143238280) (lf 3539327) (lf 828746454143238280) (lf 828746454143238280)) (lf 105015642742935) (lf 6241820693) (lf 16040960209)) (node (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 68725718556749) (lf 141304358887647))) (node (node (node (lf 630801) (lf 3178801) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 125356540198966) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 15772442819)) (node (node (lf 46732801187861) (lf 3375461) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 5436465227) (lf 1062978719843958954)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 6376054807) (lf 1153051262549885104)) (node (node (lf 2617548835) (lf 14227767313) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913244) (lf 139103322218701) (lf 141304224751841))) (node (node (node (lf 647185) (lf 3473719) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 14227783764) (lf 3020251173) (lf 3020251173)) (lf 1035941177349128326) (lf 1062977070778040516)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 16040845519) (lf 16980484325)) (node (node (lf 6241624093) (lf 16644087928) (lf 6241624093) (lf 6241624093)) (lf 136351858475188) (lf 1549291054145634328) (lf 140754200363192)) (node (node (lf 8338730055520019054755) (lf 16912449553) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672799) (lf 69825364451407) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 12482723880) (lf 1368103) (lf 1368103)) (lf 1441185969377509408) (lf 6510338081)) (node (node (lf 663569) (lf 3342661) (lf 663569) (lf 663569)) (node (lf 3288719399) (lf 15705260122) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 3825410069) (lf 3391869) (lf 3825410069) (lf 3825410069)) (lf 1499191) (lf 14698586323) (lf 17114718415)) (node (node (lf 4228112407) (lf 704519) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 990912328639266970) (lf 139104127525053))) (node (node (node (lf 188423) (lf 3227941) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 123157382692916) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14161600707) (lf 6913040483)) (node (node (lf 12013707411) (lf 3178841) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (lf 14027432139) (lf 2040041)) (node (node (lf 50031738724379) (lf 1106053) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 121510330785989) (lf 17248936145)) (node (node (lf 2214846489) (lf 17046683655) (lf 2214846489) (lf 2214846489)) (lf 8389107741) (lf 123709890978005) (lf 140754603065566))) (node (node (node (lf 1286289) (lf 3162419) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 138550679928886) (lf 129204361732267) (lf 129204361732267)) (lf 15369609413) (lf 57731139264549)) (node (node (lf 117108257235091) (lf 3539301) (lf 117108257235091) (lf 117108257235091)) (lf 3691405347) (lf 7449731147) (lf 68726792429613)) (node (node (lf 981871590655615122) (lf 1089622) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 52232641372183) (lf 811091)) (node (node (lf 3422871587) (lf 14630469649) (lf 3422871587) (lf 3422871587)) (lf 4228341815) (lf 8265136760400524181660) (lf 3162371))) (node (node (node (lf 647199) (lf 3391803) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 126458065109076) (lf 4094009381) (lf 4094009381)) (lf 14027382921) (lf 1062977070777794724)) (node (node (lf 47832447049751) (lf 3359091) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834789) (lf 1712335) (lf 16980484269)) (node (node (lf 14832345243) (lf 17046741118) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 52232909905947) (lf 8523849851)) (node (node (lf 29140078338083) (lf 10200875032) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866543) (lf 105784551419033653416149022) (lf 3211529))))) (node (node (node (node (node (lf 286727) (lf 3293453) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 10201251864) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196298414) (lf 140202833862815)) (node (node (lf 1695889) (lf 3408193) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 14630469718) (lf 12684992683) (lf 12684992683)) (lf 114362498449544) (lf 13208337187768711561254)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (lf 11363446580124630417428) (lf 1843409) (lf 69826438291535)) (node (node (lf 14832345237) (lf 10201653272) (lf 14832345237) (lf 14832345237)) (lf 105016045559987) (lf 104576584825607806998102042) (lf 8255135803))) (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 15301640232) (lf 56628540137507) (lf 56628540137507)) (lf 5570601027) (lf 123710025113761)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 66527500754985)) (node (node (lf 101715094462601) (lf 3539325) (lf 101715094462601) (lf 101715094462601)) (lf 11437260579666835849238) (lf 981901281160872082) (lf 140203773485263)) (node (node (lf 10805829783) (lf 15033491552) (lf 10805829783) (lf 10805829783)) (lf 4094124085) (lf 68725718605909) (lf 1153060608667254972))) (node (node (node (lf 1368199) (lf 3424553) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 138550545711156) (lf 31339370061861) (lf 31339370061861)) (lf 1613893) (lf 15504023779)) (node (node (lf 12013756563) (lf 3277149) (lf 12013756563) (lf 12013756563)) (node (lf 3288719401) (lf 17047568510) (lf 3288719401) (lf 3288719401)) (lf 14832771277) (lf 131407411962059)) (node (node (lf 10404368998033204142098) (lf 327685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 990909030104334484) (lf 17248886993)) (node (node (lf 87046200935750735069642768) (lf 1187880) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021045) (lf 139103053766869) (lf 141304359002361))) (node (node (node (lf 1679493) (lf 3391797) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 123157785346106) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 13134568226422340206628)) (node (node (lf 117108525703317) (lf 3506535) (lf 117108525703317) (lf 117108525703317)) (lf 12282405043) (lf 14027448519) (lf 15906726093)) (node (node (lf 4093878299) (lf 15301640197) (lf 4093878299) (lf 4093878299)) (lf 8120639513) (lf 8120967255) (lf 1859763)) (node (node (lf 11476967587) (lf 15302008932) (lf 11476967587) (lf 11476967587)) (lf 8523341879) (lf 53332690034775) (lf 3260675)))) (node (node (node (node (lf 548899) (lf 3244303) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 126454038577176) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 1008928926708908190)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 15906250925) (lf 1917014) (lf 15906250925) (lf 15906250925)) (lf 127557309071496) (lf 131407143526599)) (node (node (lf 819742003801809030) (lf 3449251) (lf 819742003801809030) (lf 819742003801809030)) (lf 101716973625493) (lf 5704933443) (lf 16040943847)) (node (node (lf 2214846491) (lf 12080701492) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 121510733373595) (lf 1711436586065690684))) (node (node (node (lf 565253) (lf 3277083) (lf 565253) (lf 565253)) (node (lf 88859811120685952352403462) (lf 16912449576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6644392003) (lf 1153045214564942032)) (node (node (lf 5570207763) (lf 3391829) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 139653010145376) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 15638257893)) (node (node (lf 6789122479188201341064) (lf 3441023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091751) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 12819095707) (lf 15436144742) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 53332555767837) (lf 1720444884832075838))) (node (node (node (lf 684626317392527492) (lf 3195179) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826474012186542088) (lf 12214517814) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13758931139) (lf 15772475619)) (node (node (lf 29138736029715) (lf 3408225) (lf 29138736029715) (lf 29138736029715)) (lf 97318457409680) (lf 15906611405) (lf 1071986469458690250)) (node (node (lf 102814874558611) (lf 12214255621) (lf 102814874558611) (lf 102814874558611)) (lf 8120639543) (lf 120960574849172) (lf 1071986469257216176)) (node (node (lf 1008894837821505680) (lf 12215001142) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905971869) (lf 123709890928845) (lf 141304358969569))) (node (node (node (lf 918828892453732484) (lf 3359031) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 136351925076026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15503777987) (lf 128108474425541)) (node (node (lf 7822122132367603810436) (lf 3309933) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550856883) (lf 16040714443) (lf 130307900350637)) (node (node (lf 6241394717) (lf 1916933) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 6510256153) (lf 206716307046456)) (node (node (lf 15235080355) (lf 1917073) (lf 15235080355) (lf 15235080355)) (lf 69823216705583) (lf 69825498701855) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 139648178307096) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1441185969646010416) (lf 1843297)) (node (node (lf 139273) (lf 3178821) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 123159932829786) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 1071984270166999238)) (node (node (lf 18143619768329) (lf 3187075) (lf 18143619768329) (lf 18143619768329)) (lf 828761849185206420) (lf 5839151123) (lf 17114718439)) (node (node (lf 2080595991) (lf 12483354682) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 999920078253867210) (lf 141304224653533))) (node (node (node (lf 1613957) (lf 3211553) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 116560312827956) (lf 127005875364007) (lf 127005875364007)) (lf 14161584323) (lf 1153045214564843680)) (node (node (lf 5570256915) (lf 3424599) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 138553766936676) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 16712016101)) (node (node (lf 828750302635278472) (lf 57349) (lf 828750302635278472) (lf 828750302635278472)) (lf 855785096552530086) (lf 5704818709) (lf 17248936169)) (node (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 68725718556701) (lf 141304358887615))) (node (node (node (lf 368669) (lf 3211569) (lf 368669) (lf 368669)) (node (lf 1342097980676988962) (lf 126456051843126) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907840311491) (lf 15772442787)) (node (node (lf 83417800140907063963435012) (lf 3391845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 120409073901723) (lf 14227767301) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 5839052823) (lf 1007715)) (node (node (lf 2885984291) (lf 14228267092) (lf 2885984291) (lf 2885984291)) (lf 1135011022429847708) (lf 139103322218653) (lf 17249050849))) (node (node (node (lf 385031) (lf 3506487) (lf 385031) (lf 385031)) (node (lf 7315234859) (lf 119860995244116) (lf 7315234859) (lf 7315234859)) (lf 14027382981) (lf 1062977070778040484)) (node (node (lf 47832447000599) (lf 3309935) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 8781650092566125297862) (lf 15906676941)) (node (node (lf 10805813403) (lf 16912449541) (lf 10805813403) (lf 10805813403)) (lf 136351858475160) (lf 1794139) (lf 17181909176)) (node (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 69825364451359) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3162391) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 14227767336) (lf 56627600613411) (lf 56627600613411)) (lf 1441184869865881632) (lf 6510321697)) (node (node (lf 1187977) (lf 3211591) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 1071983720075411622)) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 30239992635415) (lf 14295916739) (lf 17114718383)) (node (node (lf 6375596055) (lf 1106006) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 999919527894007962) (lf 140754468831452))) (node (node (node (lf 319495) (lf 3162407) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 125356405981236) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15235342531) (lf 6778806339)) (node (node (lf 14161191059) (lf 3359067) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 138553901154406) (lf 16040452263) (lf 16040452263)) (lf 13758980293) (lf 131407546245323)) (node (node (lf 50029859659795) (lf 1089553) (lf 50029859659795) (lf 50029859659795)) (lf 855784546461073558) (lf 121510330785941) (lf 17248919785)) (node (node (lf 6509830175) (lf 17046757502) (lf 6509830175) (lf 6509830175)) (lf 68723570810925) (lf 123709890977997) (lf 140754603065534))) (node (node (node (lf 1417361) (lf 3227955) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 139650191573046) (lf 102815948431523) (lf 102815948431523)) (lf 15369674949) (lf 59930162520101)) (node (node (lf 99516339626131) (lf 3359079) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 6375989319) (lf 1639370194458083372)) (node (node (lf 981886983818403986) (lf 14630469637) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119913) (lf 12617996332616565440534) (lf 811059)) (node (node (lf 6644097059) (lf 14630920282) (lf 6644097059) (lf 6644097059)) (lf 4228341791) (lf 9298167940976811278492) (lf 3187075))) (node (node (node (lf 647215) (lf 3440955) (lf 647215) (lf 647215)) (node (lf 7315234853) (lf 15705210964) (lf 7315234853) (lf 7315234853)) (lf 15638077637) (lf 1892455)) (node (node (lf 84022336846697872777953286) (lf 3391859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661834773) (lf 15101206735) (lf 139104127590605)) (node (node (lf 10805813397) (lf 139271) (lf 10805813397) (lf 10805813397)) (lf 94905178124558541550665770) (lf 104576584825608357357961290) (lf 8389615707)) (node (node (lf 55528894275619) (lf 98966247473176) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 123710025195727) (lf 3178765))))) (node (node (node (node (node (lf 548871) (lf 3326221) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 119856968712216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019321196298398) (lf 140202699612367)) (node (node (lf 1302663) (lf 3440961) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 15033172054) (lf 15906218155) (lf 15906218155)) (lf 1044949476048404616) (lf 13208364209916567142438)) (node (node (lf 100615985488019) (lf 3375481) (lf 100615985488019) (lf 100615985488019)) (lf 11363464594523139899412) (lf 1728595) (lf 69826438291503)) (node (node (lf 14832607389) (lf 327687) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 122610379350227) (lf 2072701))) (node (node (node (lf 73733) (lf 3162395) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 15435874344) (lf 56628540203047) (lf 56628540203047)) (lf 6644342851) (lf 141302345490593)) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 15705309280) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 88520954912905) (lf 3359103) (lf 88520954912905) (lf 88520954912905)) (lf 11437260579116744491030) (lf 1744981) (lf 140203773485231)) (node (node (lf 12819112095) (lf 15301640199) (lf 12819112095) (lf 12819112095)) (lf 8389107771) (lf 68725718605901) (lf 2089087))) (node (node (node (lf 1630343) (lf 3457321) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 139650057355316) (lf 57727649128485) (lf 57727649128485)) (lf 55531042021443) (lf 15772459235)) (node (node (lf 14161240211) (lf 3277151) (lf 14161240211) (lf 14161240211)) (node (lf 3288703017) (lf 138555109113976) (lf 3288703017) (lf 3288703017)) (lf 15906513101) (lf 131407411962027)) (node (node (lf 87421711769747) (lf 1089576) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136309) (lf 120960574963860) (lf 17248886961)) (node (node (lf 123705863954585) (lf 12080021521) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021037) (lf 121510733455517) (lf 17249067261))) (node (node (node (lf 1417373) (lf 3424565) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 13134550210374361710628)) (node (node (lf 117110136316053) (lf 3539303) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 14966989007) (lf 15906726061)) (node (node (lf 6241361947) (lf 15301910628) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 6510272537) (lf 1728691)) (node (node (lf 15235063971) (lf 15435874321) (lf 15235063971) (lf 15235063971)) (lf 8523341871) (lf 69825498701915) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 15704719384) (lf 125906229436579) (lf 125906229436579)) (lf 4228358193) (lf 1144037465621479582)) (node (node (lf 1695903) (lf 3391811) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 16643981398) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 131407143526567)) (node (node (lf 819742003734659206) (lf 3473785) (lf 819742003734659206) (lf 819742003734659206)) (lf 103915996881045) (lf 5704933395) (lf 17114718443)) (node (node (lf 2214846487) (lf 12214255623) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 122610245066907) (lf 1711436586065559612))) (node (node (node (lf 1122437) (lf 3490079) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 17046683688) (lf 100617059360931) (lf 100617059360931)) (lf 97322144410151951708749891) (lf 1013431976714698912)) (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 16712016103)) (node (node (lf 720660063086346376) (lf 3473791) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015777091735) (lf 46734814781461) (lf 16040960233)) (node (node (lf 14966579355) (lf 1916935) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 68725987057741) (lf 1720444884831944766))) (node (node (node (lf 237585) (lf 3260715) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 119858981978166) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14295802051) (lf 15504007363)) (node (node (lf 46732801122323) (lf 3490145) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 8707854109071898132676) (lf 1071986469458690218)) (node (node (lf 120409073885339) (lf 12214902838) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 5839151127) (lf 1153052362329948336)) (node (node (lf 1008894837687255184) (lf 12482723857) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 851282596235411612) (lf 139103322218709) (lf 17249067233))) (node (node (node (lf 253969) (lf 3408183) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 138550948364346) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15503843527) (lf 130307766132933)) (node (node (lf 7822230220957683957892) (lf 3342701) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388643) (lf 14966972615) (lf 139104127639757)) (node (node (lf 4093878293) (lf 1917061) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 8120868889) (lf 141303956185273)) (node (node (lf 12013887651) (lf 16643981329) (lf 12013887651) (lf 12013887651)) (lf 69823216705567) (lf 69825364451415) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 12080021544) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1441185969646010400) (lf 6510338141)) (node (node (lf 270353) (lf 3195205) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 1071984270166999206)) (node (node (lf 2214797335) (lf 3219847) (lf 2214797335) (lf 2214797335)) (lf 846776247694688404) (lf 6107586627) (lf 16040911055)) (node (node (lf 4228112411) (lf 14227767303) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 999920078253867162) (lf 141304224653501))) (node (node (node (lf 1105927) (lf 3277089) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 12080300084) (lf 819750800901554310) (lf 819750800901554310)) (lf 15235326147) (lf 1153045214430625952)) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 139653278580836) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 1908965)) (node (node (lf 828750302635262088) (lf 1105925) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552530070) (lf 51132995510293) (lf 16040927441)) (node (node (lf 8191210140627843104918) (lf 16912449543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107765) (lf 105180088500219139439820828) (lf 141304358756543))) (node (node (node (lf 630813) (lf 3260721) (lf 630813) (lf 630813)) (node (lf 96218878664867) (lf 15704965174) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 8634112179769926238370)) (node (node (lf 83418980732527781374738436) (lf 3424613) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 7449747535) (lf 1941613)) (node (node (lf 120409073868947) (lf 14228168788) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 52232641470535) (lf 1007699)) (node (node (lf 6644080675) (lf 704529) (lf 6644080675) (lf 6644080675)) (lf 1135011022027194524) (lf 139103053717709) (lf 17249018081))) (node (node (node (lf 647175) (lf 3522871) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 123159530176596) (lf 3288703013) (lf 3288703013)) (lf 15637995717) (lf 1044961022799544484)) (node (node (lf 47830836371475) (lf 3342703) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 1712209) (lf 15906676909)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 136351858458776) (lf 52233044189211) (lf 16712007864)) (node (node (lf 29139809902627) (lf 17046683665) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309471) (lf 69825364418639) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3211543) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 704552) (lf 30239724216359) (lf 30239724216359)) (lf 1597507) (lf 12986944728738600452128)) (node (node (lf 1319057) (lf 3227975) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 138553095848026) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 1908841)) (node (node (lf 88520954929301) (lf 3441021) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835947558) (lf 14295916691) (lf 140203773485287)) (node (node (lf 6375858207) (lf 14630469639) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 1810525) (lf 140754468831420))) (node (node (node (lf 581639) (lf 3227943) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 126455917625396) (lf 26940786663461) (lf 26940786663461)) (lf 14161633475) (lf 6778806307)) (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 139653412798566) (lf 16040583343) (lf 16040583343)) (lf 14832738507) (lf 131407546245291)) (node (node (lf 50031738740763) (lf 1187973) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 117112149942421) (lf 15906709713)) (node (node (lf 2214830105) (lf 10200743953) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 139103322218715) (lf 140754602934462))) (node (node (node (lf 1679505) (lf 3277107) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 116560715481146) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 59930430971941)) (node (node (lf 117108525670547) (lf 3408231) (lf 117108525670547) (lf 117108525670547)) (lf 3959840803) (lf 7449731143) (lf 1639378441399271468)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 6510272597) (lf 679987)) (node (node (lf 3422904355) (lf 15033171985) (lf 3422904355) (lf 3422904355)) (lf 8523341883) (lf 9298154428528259072156) (lf 3195139))) (node (node (node (lf 9961593105864873607174) (lf 3522875) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315365933) (lf 136353669906516) (lf 7315365933) (lf 7315365933)) (lf 14027366537) (lf 61029808365607)) (node (node (lf 84023517438318590189256710) (lf 3424627) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 15101206733) (lf 139104127590573)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 94905178124558541550665754) (lf 104576584825608357357961242) (lf 8389615675)) (node (node (lf 29140078370853) (lf 100065759117336) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833775) (lf 140202833862875) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2458539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241c5afc929124d237646e890696bb1f9c0a24b5b8b461e3a5acc63b0ccd2d5e3ee884b04a92d5617882ef004520fe482883e96a70df443cc7f710f12d46015802906092d3e22e848c95fb1ba43cf489f920a227a427cafd10c91f9e41687e7109e09525a6c2e506d60ce25a5c7d70ee12d26479884e968f0b4c1d6830091bb24a446e4b458c7619925a1c1870bba12fc26686d2966712fc599411385a2249c49687f70fde218c44188710606105c0898320968319dc33a84cb0dee01b259cc4f116712cfe13486d4967b1c3436a4b3b83ea0c5a59cc2bf01252cde3e587ba966b19440114af995f22a9a599c4c10f390e363b3838d0b2d2cae325876896531c6c591c7c70f752c4e46a8afd923a2422439c31f0d0621cc471c8f911c52bee0fa867895f32bf455689e1134a2be41338b2b01260ff457d86c916262c8c5948aaa96572c8c5558b1315fa2ab457c8afb0d8609844f08963092e01b41e48b2a966303043b44b1396462aac57d8af904c227844b18b13097e17640364b1396462aac57c8afb0d961b0c13489a512c61e8c589838b00462bfe28f876895fb2c8c5558afb15f2099c134826113c226944b1878115fe2a5425284a3093a2bf4011809300da055c17a85cb164d2ca659487bc96472bec57c826704d209844f089a512c61dec3be8aad152a1294251849d15fa008c049806d1646055c17a83fd165f061c1cd4b27873606d42cb4b2395f62be4133826913c226944b1877b0efa2ab454a84a51646008c585c1570b2d2bee57c8269134a258c585876315fa2a543be8aab15f62c9a596c7f111b12c9607a8320961b088c18f4afb92c6269457c826916162bf454a877d15561e045568767161a278435f8afb0f3e0ff43e2839b018e008c28e8ace96172be4133826113c226944b18b0b164a2ab43bd878115562a540aa8157029e024c57a86ef00da1b342e484f30b292c965858af904ce09844f089a512c62c94555877d152a05540ab814f16462bec57a806d0b2a13343664b2595f22c2c1cb8b0d164a2c2c57c826113c2258c0bd806d0bae1bbc5868b2b8f3e2ca63e28ace96172cac57c8b0d1616167454a8781155a1df45558b29165a1e543dd4b2d961a2c2c2ce8a950f022ab43be8b0915552cae585859d152a1e043878aac96532ca43d186bf0f852ca61c88b258f462c7e360876896172be4130826904ce2c2c54a877d15562c343c08aad163e2c94593c6e30d992c9635f87b30f3d2c7e3b286c10f3e1edc1cd4b0b93c226944b1859b16462ab43bd8aab1616172c0364b0d95f2099c13489e1134a258c1c78b0d155a2c7c555877d152a2bf42ce8b238c12181c0494b1f961a2ab457c8387163d2c863268768963f1f1c58ec70f0f792c6e38786cc9633084c33c4b0d95f20e3c134826113c226944b1877b0f022aac54a83c900da2c2e2e4859b15fb148c290802295f327844b18af915fa1d8c3b2839f16162c34556877b0f022aac54a83c9078e166c58bc5c900d92c365858af915fa1d941cf83a10ec627844d2896307fa0fec57d80930da22c54555877d152a181c2ce4b0b95f22bf43b2839f074227844d2896315fe2ab41fe83fb0126125c2518b0a95fb2be44f089a512c62bf45568b1715f61b5458c839f073a0bcc17a8b0d00452c664d289e115fa2ab458b8afb0daa1b3c57c8963162a2c4c555877d152a128c04983fb16020e8258bcafd155a2be44f089a512c60ff41ce83a10ece0bcc17a802316261b4c58a8aab0efa2a54304859c962b0f243774b1393c2258c252849b16172a543be8aab07920f1c0364afd95f227844d289630ef61e045558a9515fa129457f839f16030bcc17a802295ff1dec55583c916012bf636986ef0792172c1cf87670b352be64f089a512c62bf40bc8af902aa055c57a8b0515f62ab43bd8b0115561bbc57f4b058d9e1b5414984c100d92be657e817913c2258c54a8b050efa2be257ec9e112c62bf40ab814d152a1e043be8aad15561bbc584c7c70f3d2c1e222854895fb27844d2896315ea2c1c0aa814f15fa008c179839916121b3c36a86ef09462aac049877b16152c1e583815b02f62a543be8aab16231b8c3d14b07952a1df45558781155a258c4d28af513c205243778b0695fb27844d2896302aa053c57b84a50dde1b54555877b15f92c3e15d81f2961b27844d284a509422a54049878116170fec5564b09835a27844d28963057e024c39284ed155a2bfc3bd878115562a540a786ee960b2a543be8aab15fe27844b18179078e01b425f8b04960f1c3c3674b05952a1df45558781155a2c0e3e3879c960327844b1877b0f022aac54a83c7093a01b257fc9e1134a258c36986d10ca61954011815702a22a543c08afd955a2bee393872501251ffe40587e180b21f843ff4af98dde2aaa3edc7db001d2bde32984a50da52bd6329865500452bce0698af1801e01643ed89150ff92bbe18f8aed920e21b6494886c8ddf1bc4377806c95d7128c3038594844f0edc3c64225844a089c574c00f00fe1f7c48b880a95cf202c03f4ae58f162b8e3f7891e95c310dc21986cc95bf117433b4add81ce152256dc34d06c6286256ccacf15af11742a14ad5869a0d645184ad3951215945514acf959e2b44539856514ed2b462b58561150d2b3e53f8a8f0abe2aa2566c031017205dc0ac808100d9) (ReplayFast.packedGroup 6 0x31cc3a74c758ea231ce38789ec98e3030404280810b8a173c3064c6f8182021404086110b76184a608c63b182131b63c78203124f24945b383008fef27344fc877b010602042058bdf124e1fdc48c878f07460edc1d389c913a231ae173839a98d3028c04e869f0d4e123422e89e498cf2fac3c74c658f162fac3d54c638146027434f848c8fbb1f743b648cd96ea233259fc655167d318616883009863118c6184b0781962c1a62fc0e1062d2cd63e38b3498bb0dcc0738374986730cc3b44c5b84062d1262cc2030ccd315e36383a098ab27444e682ed0735314e05180a10fa21abc3a84c5187362742627c6d70cc53136111868298970f945ef831f189324b4438c90d10e1311e4968c45921a2382621c781117a23ec493857d0ec21eac24786390e061b344f64c418c9a1b3261fc6e313d930d632389ec9867007400f8656966b30cc4f640ef930224fc3278b34818327544ec8c3513aa0274060809f01de04d44e0856313b130de1d1878e81df03044ec89d5013e027402d893f1872188461b8563138204bc077801f0ee2028c04e80851302017c49f86b908c21acc2398484987b080c1844c3786de30da61cc9d50fe62762060c9d913aa03043f9c55f13c103064ea89d9186a27542f186211872276461b89c9013e027402d893f0182040c1b680ef026d030607889d513b21424051809f013a02044c0805f127e273408782d1003a007c05b80bf018204dc19f89c5187a21d43f988b90aba118c24586b908c2121261ec08300ba0c8c190822307b20f941ed89e913f227443de83a10e3e09b261cc09f013a02044c08c39187627c45d0810d06de04da61dc56113b130e64ec8081130202dc0878ba1186930de2b189c0986b15844f84c338146028438786e30e9d30c63818680985f2c4c3324c2d84661a72615c2330d3130a62df87a0984f12a42ce4c2587be2dba611c6570ed1222e20b87f58fea222a610c5e90f55307e16c832095c72b8c46b4c1d86d60b941884c1b8b3e152a60cc31f047e105260bc5130fb5305607a8c1387b60c82608c2230d09303e17482eb00451f7e48b87de8fff1ffc03f4c0d85a20c82605c3a5082d30261ac8ae585a60e9418047fd8ffa01623eecae512151f6e3ee87da980f0edc3c74c0581a20c0a601c07f0e12204446488f49143245445043d3886612f423043d187a6019c1e84c018a36165a5ffc7a10f3e17645cd4bfd8c762aec3868ac097f71c64118869697f32ccc2534bf7899a01b42ea870097eb13242304bf38e321d425f8c05d00be028c380875297df191433b4b178b962c5a5ebc46f0d292f463b18548908f1ac434b47f1908e1fc45d7c90f0ed92e36073813090d721ac5e8876c970f1e045ef494192aa15844ac48d988ba1532432c7150d2d210e31c821b0d2d15664b88559067e1aec5f745598ab225c45d7894111b21d6401580290ee22f644a4830510ca1fb43ba884306da25345c6894496e30dbc3b948d992e215643ac802b00522dc45c38949060a23644344b8792e22dc40788b8691b31fc446c8bd696e325c45b8877697df1ddc4b84b7192e215643ac8baf128200ac014836f06da25244a68945060a218c3fb89270f9625e43bd83e512ea25b45b887d30436088c4b089690c9a1a5c38187b10bd225625f6c78b17d72d7c48c45598ab225c45edc33f17c915664b88559175e25045ed89490eea00ac014836d129a2514168830510ca1fb44218b8d0ee12fa63878b36971b00ac013869f171915664b8855912b12f9e3fb8927176115662ac8be58d761dda2accbdb12922ebc4a0802b00520db43b7894d128a0b4418288630fee23ec49387cb12f22f7c1f2855916e21eb43b0821b04461c0c31c869712d12f8e2f48bde97c32d8c1844bdf87ca1eba5eec90d116922c649488b097b72ebc4a0836f01e21ddc5c3c6b3170e25144b4821b04462d344a64bd986de1dd25c6cb8d04992eae1b78776970f1a7c35c86b317562e1a5ebc69f0d5e1ad45eacbd512d12eae4b48bab12c92f565ac896497a7191c3b444d7874e0dfa26ac4d509ad2f463fa89129027232c3f5c07f0fd6204a5e7c3ad06fd2f363b286ce97970dac3bb4baf975e25625e4c3c50f452eae5d58b58978f055c1d04bc58dea01b2424c7f510912f0e38287aa908b24344224bc197721e3a5dfc8d30ccd2d66016802b16b12ef63798bbb88ba19ca5cdc6f917352ee65718866976f18ec3404bb58c761a125d9c2ed07f20e6a5d8c5e90f5d2ebe2b4856712e225845d6c7d7172d2eae46a884297531ca43dd4ba78576024a5d2c6b50ee12e8e357877097430dac3ba4b9f973a221226bc4d70f552e1e01580270d3e2e1a5cec91d10c9235648e88d497371bec036482591a220925cccb910ed92e5e35d8770972b11642a14b938fde242a413c915104d2e46485890d110d2e3e3d784e10f59202e03f8145101620a648b8828971b088c357896897132e244314b8b96c21eba5c4c7f7124e1eba5c3c24d12892e1622f806c97070e9c3c74b818fe2211a5bfc6ff00d92df643187f7124e1eaa5bdc7150f792de63c78b7792122dd648e891a96e71f2c3b84b71805600a41688305063e21b44314b6f8bce1eba5b6c5050c692da628d8b6896d712942ce4b698b76165a5b3c7f510d52d96484891d10ca0c12456c91d11592d8e596886896c3)) (q (ReplayFast.packedGroup 6 0xac10440fd807603f2115c03d045508a601e8228845b00f4116444b807e11a2025c02d0895009e013804a8137026c27c40d58052035269cc77b044d34de3bd87ac97eb00d45fa4473808e11ca075c03101d503b601880ec859b028416641cb813e072a026c0410099073e04f81ce9673011c59c410980860422086c0430219042e021810a847b011411e4237808a08da087c043021d08660198218839b027c0e6423b808a08ea11cc0450471118601a8460842b00cc10a42178066085a109c033042532de25e8cb687a700d41e94d3583860d5c20b4d33830e1784698c06b07ad34be25185949a5b128c3694d2b89461b32694cbb114e5349e25184f49a4b17a45394d23868a2c92690c30110cf24344334d1f8bde29d268ec1af0735346e2888a729a331b94373806c9a2f1bbc3cf4d1584c20e62404c80900fd344e143826c9a2316c4687c3bf0f1d343615582a9063d342e1f98d098bda1eba683c1710605201602c88c9100934162d18a749a071dec3c64d018c7629e23efc7df001d2f365e683989133241444c4897922e225a67fc1eb03d20e6267ec77d0b461e2a67dc283073133e6130839c99ef09a41cc4cf5888a199a679ca730ad2280a678c51114e933be22d867299db0e841cc817916092f1637b8bc49867031c6194ceb8cca19ac31e844a91c32434470868299d30b641f5837e99cf08cc19e4ce58a3617143d08c010b2a0a4c0bc8b3300d9338e322840788de1a62202c407011a1012670c3f319bf17e43d74c2b8ca230aa66ec84f0601336e2ec85d700d933662e985d500d9335e034806b079d33560da840899a71a843b688dd0d09334618a8311030603b2667c3a714d533361a48ccb85b20f6c18f48fd91fa1d82664c7cb17452e9e0228ba6998f1c741fd87bc998b00c401a854899871ad433d4cc185a60b445244cb9840632e462d4cbf936a024a65ec5970b3210fc2544cbb8c762ae2404c915101132e65b18300996f10cc2544cb58062060c5cd4cb3806200d42a54c718fe627c44ec837b18e231dc4f04c718fe631c2478c91511e132c62df8ace904701fc07e880f11e6208a64fc2d30601303e1fc833c8fef1f143dd47f386f61fdc2e289d513b216fc3f947f78fee303c64cc6bb193130863bd8c2098e71dec3c54c39861a19da607c0c10146027c02d805f196217823fbc37b0fee17146598c3896ab32d44ec4b01927e260460747f7996627844f6864d06f62764060805b127e260402f859f13ea178428d8769196e2c045aa8c9f18e627e42f487f6996f1934252859d193e0e5c59e4cb58abe2752639c9ed01821c7c63987ba99670304051809f19631f5c31a48af921a22ba657c71f0f7532b63c58ae30cc9235e48688d699571b2c2ce4ca985a2301c1a08ca4994f1ad43bb4c598c761a8c62c4af58106017449f898115e9329648f8871064121de44688769947007c05f8c2699431b2c1d04af583e22bd41364c9f8102016c64ec0c502b12d5649f898116a9326e040805b05da0bc40ac4c9385ca1da2631c2ed0ed130ee3ac87ac86f70304051809f00b6017c1bd89d50bb6177c6498c3b13e10dee1bd85cf13c2318c6384c99814602744c0808509161234227847299072d843d5490b92161eba631cc63172d30fe05180a1187d318e3e8837a98a31acc3bb437b8182028c04f805b00be177431a837b116b1f5c4f8437b93b2027c1bd833f013a15a44e0813701ce0d644e4437b8182028c04f805b00be177431a87d713e20dec34f80c10146027c02d805f0bba18d44ee89f50efa31444f2809d0b3e318c350854113d2122c3e7846313f227642f7851112361e2c48f890d116a15742b480f1025e270248dc0a301421b5c641874c86f70304051809f00b6017c2ee863513ba27d43be859f13b21f5c4f8876d121224743e7891b13f21e2c3c786d707460dea64bc7ed192b2ddc3b64c8b85ce2f4a628c05b00be322c62885de98ab1ae458f4c518d6e2c7a621c3d907ca0f7c62a490b96c21db21bdc5ef0a2224244858907123a243449488bf125a1e04621857f0f5e0b3c09c83d906f63142649c7d30c6932461738768991f0bac3b44c8b8182028c04f805b00be1bcc4f686471916176c646c6b71775322e3ea863499130f7c3d64c87803a0084292480d901a01fa642c4af092130fe3818c3f0e9d314e6298c838e1a27b2467c8d1119d320600f8157184d31fe56d87dc98fb1d9c2528af7072e1672639c7cf18e531de2dd8c758ac22752639c7cb13c231c64f8856513b131be10189c497071b5c33a4b4f8efe0eb43c747ef8a361da2060cc6f13b2030431087cb13c215944f847ed8efe2e0a060cc7113ea31bc2cf80a30142017402d80c1139a1fb44f88b4f0d3e1abc35a89e913ca271431d8c7318ee247c3f788d713da1c3c3de874f07f21b5c1ea8c5b0cca27240fa8c1c98e731c44fa83b7174227225a7c0a3014231d23f6c9f518e61fb258fc0a3013a2d3a3f6c0a301421d4458f89090fda246c63b83a713a20fe43de4b1f8d3e1db41b189c48183167c0608c6f18e227d405180a118fe27c463987510e9e31f436b89090fda246c63b878b07460edc1d3877d139227444f689dd05ce146c2c58b1f073d31fe63980a301421aec3a84c7d8d3e1db41a889c498f715a44e04c778146028463b879298f315944f04c778dae) (q (ReplayFast.packedGroup 6 0xdfc1be8c9f082a04ec0a081d503fe375e1628dd581ae2d5c40a4dcf9b9e288a6e9c2d31b4e36ec45c8511152a36fe2b28a9c9b7724ac6ac4db58de6191433949899b1a369c6da8a25154628f455b82d31b762acc6ac892d1266219c43887f507be0d541d28d35193e105411f831f13121dd26ddca251afe241c5af8d589b6b36ec6df8db49b8b2aac5638565152136d66c68da71b6a37144ce4dd187de0fb43ff4dcf8aca28aa6e6c765066d35fe1ae8d7e9b8b37146c68da71b9a15945644dcd971228ac6c98d7f07be2f9c4834dc59b1a369c6e24dbf9b1a369c6da8da71b7e2a845108b891471372e06b87e51035372635787729b7f14446df8a3b0ace27f45d18a3f0c76370c5238da71462371c16c8da09b7f14446d382d31b8a37245178dbf117224ac6e34dc985a6369c6e4897710c6217431d8ba3157d37266d38b889b8f369c6ac4dc5955a2e245114dc386da1dd26e0c14115e136fe4c3894505a6149c31e863f07be0e945d8892d125624cc433887b0fea0dfc69a813b02821f6c40a877501ae0cfc1814dbd903220026cfcd9f14e927764ee801b002e00644644dbb972e2b3a6dcc85d10c625da6dbc2d3117136d65498a1f171228da6d9c55f154536c65328a5f1b5f157c5304dad9b2a050a6d5ca351b5328ec2af8a369b4f1e0c3c28aa0904320844064da58abe287a6d1c2ef0471368645c892a9b3f2a546cec55f1509366e31d88b89b3328e42f28a369b2f2a3438f8a8a97130f7c5c489769b2b20a45734d9386c60d6450b4d919b1e35424bbc3a512ed363e3c1878114c536366c68d8f152a17bc5434d8f8bce17a45424d8d955a2a4c2f28aa09b170b6418f4d8984b61b426c3caa90b462a726c2c4e709de122a6c1c3db074e10526c0c26919d935fe3b68ad30d4e35f651183678aca287a1a9c35314320d9c4ff435386a60d444fd4d7b835e056a6bccaad0b462a826bbcab71aeb1a9c5174d73978a01b422f86789ae30ae415e81f29adf08c434e4d6d84d234643674d6b9a321b326b4c09109d61b544a9826a9acf1ac434a4d658efe29aa6b1c1b30219355e6ab8a6a9ac3070c30f4d5f89de11ca6aec77d1535356e55385a3153535466a88d5987be1eba6abcd4f14ad35560d781589aa7021404086109aa32f7c5244d4f87d61eba608cab7145e2afc6088a5c9a9b00cc01883148c1f195417487688c17183c047860a9a97022c04386109a931cd439e86cc9a8f1dfc3bd8a709a8b147432987689a8706cc0844d4188b212124d0c9ad134134fe0d9810e9a7b193c34a4d3b9a7628641a589fa9a770d841a489fe99cf2a8c2b88a0a99c72a8c2d18a969373294c4c68a30935b26b45438569141124de4da893713721e2a65ccaff0bba150a57fc549030a150a4dec2eb15fd261606085c3130926e63c683ad1476168c51c49b58efa1dfc53149b185021b3a4d6c5650ae228124d4c9050aca008a4d2c8c90b4624124c0c01d05d626024d0caa9151e159c508499d947628dc2b28a42933301a40ac4995808e011434e493b83ca24ea4c8c9fd06da28c24c6c203168d2626529836d141526162c485c712a601b24c0c0e112ff0c54189828f042924de49b8a630efa1e2a4bbc2d306aa257e101830092a71b3414386d4927f070c1b0841c92770a0c109493794ca168c531492984022d1248ec6a31971008e4ad8022922f255c48b4915929e2452486c977121924164b18904920725cc481490192f6240247fc96f11fd23f64a588fc91f7250c47d48f992d623e2479c96711e523ae4a388ea91a3254c46848c992be2322049c93f0125230e49f88c2917f24f445f4041805e010201bc939006d22060128880809b00bc0264027812a00e401340939276024a00dc01b0125006600c8092802f005c0494023933a008a48bc999004524564c88022921b26e40114905934a008a481c9b5004524064de802291ff26c401148fd931a008a47dc985004523e64d6802291e726a401148eb9312008a468c995004523264d080229187260401148bf92fe008a044c0890045021e0438022808f011c0114045808a008a020c041004500de01b8022910324dc011408b8116008a021c043004501664408058801f2204007407f919201fa401c8f310051fa647987e88fcb23cc3f2485791e6215a408c90510211f8e48287e29077241441d4821920a208240cc905103122f648b88ea9147245c451484d922e213240bc917102d20be48a882e90972454425483d922a20f240ec9151039217e486885e9063243441848b9923a23f242dc91d10b5224e48e88be90f7247443d485d92522172446c9291179068644681a090ff223443f480791a2201a448c8d11185223e46888b8885f23e4217476192061d82430c9010ec1217e47f876090bb23ec3b0442f912610ba42dc88f085d20c6448842e85c7217c171482f90b60b8a408c85d05c5203e43082e2834320c40d04807905e068203fc81100fd200e407807e80b3201c02c4801900201623f4c80300b1003e3f4800e8fcb1f9400747e38fc6003a089c3450225089601e8224986703146194ca38a46328a640c52319012b663b58ad899a718ec6694bf181422fc262dc6ad19c52fee1778ce6967b1a8c62d44f98ca22fea07fc03b01fd11a63268b3c8593026416441c5812e071206bc02901ad081e01582068413) (ReplayFast.packedGroup 6 0xb4c1d682a506fa1b7443e886713192d4e1698b529b7b36f406b4e5983aa09cc12a4e5795c61e3272ac5e9151d394e2b289d69ca311742a44e4f89aa187a726c51b0a8d391e08889a09c7715944d94b578c9a1a5a572c2d3177a0c0c3f480a9105a05122edc5db0fcf38ec55645db85a60ea41d683791a8e0f7c3f3896113be176c03c8a870a1217e45ab87ae8bb72b9451185751c8e0d544ef896105a60eb45c185db0f592e0e16983ad0e0e0a945538aa506fa1934357887d10fe219c4928c9f131a1e340fa8b831545391e51185751c8d2d5e496892b10be2dd443d8b4f0f1a0df42d985b503c209d45ab4e47934625844ef83551c8d392e169891f1232219c42f887906fe0df40f0825500aa07fc0a28e49819e0c1a723c2d3075a36a45c785db925a24ac4338b7510f638945de8b4f06fe16cc2ed88270ff936a616983ad100620244168da9169e1e342d985b50ffa2d4e5de827516a6218a6d4c2d3123e246443388790bb60dfa3f3c2d3075a16ac5a7891910f22d7c1bf837d0f5a1ebc5d885ed143e247c2ba83ad06aa0a9443387e69667034c18347e7993e2ef42ed81f70fcd176e1698e250606033c0a243a986f2176c1d489c9148a36a45998a349c8b17a451b4e438f421e7c37f8b169c8318fc31e87de8753176c1bc83a9155627847208b3314ed39065568a2313be268c2ba83a506aa2b944658977193e2a8c0fa86b519ca19d43748aa699cb191c55348cb86aa0e941ef878305a6218c5ce887916be22141bf837d0f5a1ebc20b8199054a13840b088090fd620cc46581c50ac617ea1d4cce507523792286c50d0a1e1f7a71fc6470ce938f60f4826a875333942ed83a90f0638ea1d4c3a91c77157c5494e3987b62972719c2ef05e22402717c095013209425a4c1390b2d208614f82a90495109e21388b887530ea457240ff8642343441080fe95cb149c56743a987520d541d48b491c5e0de471d8e330bd21ea471e8ae5110e38e43d083a30c37186c20b4e399c721b5c16985cb074a24747188b9a9c7b0de4381879f0f3a172c1e7828b0d761d2a719c3a91c5e2b944968d589c5f38bc1018d590bd238e47194e3b80b601743f983cf0f4138e65448e378dd22a32719c3790f3e1e742e583cf0bd21e7c14582030e062a2435a874a9c5f38bc1f78e369c5f15d47174b49969232244968ae590ce2b925a4cb4919113656323896e96930ea471985eb0bda0f7c49688671c4a080c2ba8b4912661fd41d28417012e365437989a6969324b44338e25125621ec0ff81f705a615d43cf83a306060dfc1be80cf028a20b45a489330fea105416282549c671eac49987f51c660fbc7154b5796ae1ff271bc9330fea38aa71ac9670dd225ba719c57507521eac717c92d125621ec49987f51c5d38c65d1896a9c5f219c71282d307be0e9420a8c9f06060dfc1be82c5058e07dc0678b5c87530ea4716c5e9143d389e37788578caa097c36743a987be1ebc71389330fea24ac43d892d10ce0e941ef8987138615d464f8e2b0752215a715c3a5037a105a1d4c3a905a609cc1ef837c9c5303d44fd4857925a219c71289330fea24ac43d82d307be0e946ca841506fe0c0c03e80a9028a20b442b82c89c4f0cfc3ba4e2585a60eac6e9c0d30605365649987f5125621ec496886705a60f7c1d2837f06fa0c0c20a80a9028a0a646ca4ce58bb60de4672878313f2374c5654e238036005c0224e218606058c1bf4e1b8c8a1b8470d4e1f8c8e1bb433c4e1d8c8a386e35486749c332ec45484e0b85a60f7c1d28e0a90d7080c353886b193d385e0c185469c2b080c3354e13925a219c708c3031c1f032c2a34ce58bb615d46728acb1c1e17a45484e0f945a0d546ac8dcf92661fd4495887b125a219c16983df074a373a672c37919ca27e46e9cb33150533966728a1d1a4a374a706c2a51015382e181837f082a34d420b80a902c20b1406b88191019374e169857507be0e941aa8dd30f5d371e0548dc699cb0de46728b329c1313ac65b4ce58b8a1e843ce829306f2016c1e74b338b8a1e843ce82930a3632cc6728e07030601b4599859b01723552703c51b0b8a151a702c70d0d29380e1ae8bbd85a62ef2297c3050eb614bc3334e0185e21da26ffc56d140d37f6286850f0fb5146628c87e29bf70f7c1b1890a9bf31b7c02c88ee9bef279c4d587fe9beb080c6f9c8d5173a199c58383049bdf37bc33a4df1844208745744def83ea3022641cc830ed937b66048247082937ae33b86730522084a5dec3a9131307fc180422d84a2093c0e9822c8bb726245de85db1bd32a046f3caab1bcb157c54845db8bb62b3a6f1caad1bc32a4c2af8a828bb7378435c85db1519378635c85db1bbf29f46eec55f154d306619f82d306f20db45278d9107be0e94496893310ce21c43fa8c19193d176e32386e90f3a1e7c33984c9030e176a5dec989174a2ef26edc7f51265376635a86749ba724b4495893310ce21ec3fa8dcf86060dfc69a841702c202a40c68dc7828a035c6dfc819105536ee1f58320977b26246e2899d177a36d65648aad0aca2a4a5decd8d1b4e2ef45478a1f06ba35644968b930eda1a7c352845d1b6a2a2a5decdcf1b1a374c31c8da71b8e24b45c98bbd1b7636fa5decaa906ba1db434f8bbc9b7724cc3fa8dbb10f62e74169852707be0d541d28d350606)))) (q (q (ReplayFast.packedGroup 6 0x219c43d87f5193e0c0c5de837d06fe37b420a81f7027605046eb4e19815e1f4403e476f8c9a1dbc34b832b04661da46a2851f00892b36293857507be2b3473487831c312b361ef85750a4e1e0c5668e690f592b362ba85270f060de43818e690a36171465987af0bc6165460085470a8612f42198e7901ca036c566815900ba023c0438e27196d382e6aa859a9bdf39f42ca4d7f8dc219ca03ec07d015e1e1c3ec4ad99762287a03ecad9125a219c5c9807d1556288c554835d0eda1a7c35386a515462a9432286f31bdd01f603e8ace86cf148c700407d95b235fc1b38a2b153a391c1aa878313de26cc29389330fea24ac43d892d10ce0b4c5de83df074a38ac705837f06fa327c181807d027605040fb8dd49d0b14445474e6f8d52191437986749bdb0f7c1d28d3486cf0d9c56c892d172624cc3fa886706ba1db41ae83df074a37b26bfcad91afe149c2ba8a2b1cd31e0c1aa8dce9aff0d9c2ba85270f060d746e74ad9959e39a45548d591b1a2aac51185c50a360d7456c8e6f1afd3a0e1778e818caa1da26acc7831ab112c62bf84b10b0939a63c18e691ab139fe44985849cfb06bc2cd4e7b900620da73cc177017203aa734c5e91cd22a3a73bc1770a9539d61018ab49cd317a45678e69152139ce35282230eda2bb46c54e698bd2287c2f1878306ba0f7c6c682d306f2146c2e28e69196630042ca85430a8e218c09c84bd02ee21e41bf8acd074601745cd87a29cdf178c169837912122e746c68e698a36171465985430a8e30042ca80cb02ee02e40ac8433097a0c0c0478081074612a437787a287570b4c1d54d078dd21e8a1d5c3ab1a0d309625c87e08aef07dc18243a984a61b3a057c3790752351c2bb8a47147602bc51c85a3184a39cc4954c259476309451c40af8aee0ea41bc8d47148e28ec2ba8e691cde24b4495893310e22dd443d8e731cea28c416c83eb015e135e1d7878d04ea0df2057c3eb0b6216bc4e389490ffa209c3ba82d9067e0c8405784d69ceb1fd46e189fd0eea0cfc7354e7396ea1fb2738c567146d39be2bb83a906f2351c5238a3b1c8a3562736c6db125136ee16c8dba9cd70f7c7314e698aee2672577c6a504462bbc3b64e63874e34160e184168fcf272400b801b003223f22edcd8b146115de1d485db0aee28bc7348a2f075a35e45a787e71506247c5c98867193e26340fa8ab718322e945644c198eda1a7c3528e5d157d15de2bb833f183235f47314c1986aa15da49bc5ab1a0915de2ed83a906f2351c2bb8a2314420f7c5a945778bb60b4c1d483ad06f2351c60c8a9507be24dc4318b6710f22d7c492837f0f5e15dc5a7493787be39ac1d683791a8e327c5de898d03ea07dc5518e6f0d572a544ef896113460b4c1d683791a8e24dc5a786d7097216a44008d8d150e1ebc288892d1256217c43d863906fe19d40a086ab0fc619045524e6b952a0b4c1d683791a8e2aa44358aa3159e39bc5a78e6d10c621e47354e6f92322d7c6c687ae9cdb0eb416983030196327c0fa8379126e2d3c36b859f1cda1db434f85470ec619d2736c909120e21ec735cb5f06fe15dc3d74e678c8a2eea72ec45d17dd396e67286749833176c1bc83a91a8e0f7c7108b5312ba267c4ed8e6b153a30644318b6716be249472d87ae98332d4c4ed899f12ba388416983ad06f2327c5de81f71832281c72e87af12562dd443d8937169e0dfc1be84b91ccd30665a98c1912322d7c5d88a8498332d4c4ed899f12ba388472d8c190ee939ae2b28a8496a7168c2f38b4f12fb2fac3d7400f8922229402c897d001d176e5a98a2f0bb639a61a1835d06b629745648dc3142902be0ca80af028938362cf85468bb7176c5a98a830a3628bc16983a9075a383448f88670606263455b80cb1ca22a0a706ca83145e146c7088ac9075a2d3c7068869165a167c5418543088a2b5c5d18ab718b22afa72fc63b0d46199a706c59f1c19384654182d3075a21ac55b8e6b075a21ac55b8e5f150538361698e1085470a8c12a4b538bb615d41bc83a91a8e38345118a770a360f7c1aa880b93be25844d182d3075a39a4554887d123e2464433887916be0c0c1bf87ad0f5e2e3c0b180a917060664405487d85a60eb45a7878d09722d4c2db816702e20dfc181886710f916de2db87e9118939a653b82d3075a21ac5518e691cd7247c433830301963942734ca77075a21ac5518e5f969e167c56b4e0d8bb615d41d483791a8e0f7c72f8e0d067e0d9c731c7751455398600c88ea9c1b25144e182d3075a388470687af125a24ac4338b7510f6327c1818b4f06fe0df413981d5015216bc40287e910a220b473181449c1b38844c389c305a60eb42f685eb1cc2247c48c886710f22d7c181837f06fa1eb40548e0c9cbf0de46a383551cbd399600c89029cbf397c28d857505a60eb47108e651c270b4c1d68b4f0b3e398470987ae9ccf20147334e2185a60eb47104e6795ca21447314e65923e2464433887916be327c5de830306fe0df43d687af03ee02a415285ed16b9398e03c82549cc3185c5a74e5f86aa397a710cd11123e246443388791c41397e2ba8d299b9e34a272ec5eb0bda0b4c1d68e5b123e2464433887916be0c0c1bf837d0f5a03347064e5b8bd617b416983ad169e1e342d78b530fc2201457388ed1cb61eb4496892b10ce21ec572837e9cb7) (q (ReplayFast.packedGroup 6 0x2462775c4eb0b353ba63b38cc49dcf069c3df4ee583520732771c6db07721e4a770c6ed0dd601b276fc0e706253b7603480670e013b6e35d848c887710ec27284729db311942338ae89daf0f2c1e6806c9da70f1c1e48ed29dab21dc3b04ed399b601b4265879c9da3053c2cd4ecf8ac62852766c50509153b2e21884729d93144442f404980923042763c17b073d0126231804909113b161cd828507413b0e635839f056e344a760c3b706aa080c75f4ca587ca0b446528d389d3b0c8474e83e310113afe46b88671d7b199475dc75d060138462e7879d0f420a4c708806d098e3ae631686370352072a708c17f0306384275bc36b06d2268275ac3f907313ace57c878514c93ac63bf8eaf95f22992756c9e10032005c4824eab8c7e0b5442f4e058c9a3812754c3bd0db61e32753c63f05aa22e2752c36b06693a8e01f87e11d3d3a86327865111fd3a7e26e819f15cd3a7619082a706452e162a38549030e2e1274dc6a70ed93a6600c801b00853a5e2f98bc290d70d744354e958e1a1a5a749c56915113a4601880350a993a3e352876c9d1b1b8c5604e8b8bde2a22744c7d50f393a1e285857e9cfb2a7c73dc5ef152139a6484876c9ccf1c345614e5b8faa1e82725c5cf0b762a7a724ce5906f9213e42783029c8f28742b08a1e84e709cc5734e45819e1f8a720c5f9151d38ce2fb8a8e9c4f12e4150c8050541389622e86789c432464446857c9c3315844cb4e118fa6173c2a6863708fa1dc26f0c51b0b76151a409c8130bf5373e01c803d134e371e101824c96ff1bf45bf4c059c5e080c4f140c1818230126d4c031006a255c2e7854c8183027c05180c10c6d301604f80a30c692ef62e787a08ff31fe4013476f92ee2a5a1adc5bb170509162b48a90815f02bc1ad8a47147630145de8e4507be1e0c51d8a17048a1eba30ec61d082d176e1b08e6a848b24ac5ba87ed0b4628e42d58a350a3616bc2cf8783074e1e346d289330fea24b4622887111ae0f7c4e389490d762b5c51e85430db6111452087e1048a176c51f86a30c76397c341823f048210522edc6bb0e1a176a122c3df138e262c38185db147e1c143838e5f15ce06f420b82450831176e4a58c510c9a1a5c19f876f0436176a6d2c5b107621e3a694c29f0552093a682c27d0f19306647b8708980b0d6c0578a450fa22ef25e8c2231b15190e321821d0d052ef61ad899c95cb0f7c682480b8d5a399a1adc07d145e0d6c1aa880a919b233430f480b945e0eb41bc8d47155a202c55b8203131a21a45b38b9d165a24944428b4f0f1a2b142cf8d790b561b5c541851b15ca285473183db14ba150c222844f1cbe38cc5908abe95cb35e455685ab1506146c2cf897b15ca150c06d84451cbe2afc386864d0ed22b8436781ef1329202e556880b16ce24945a7859f1af216ac5418b838a362b5a405caad1bc228bc4058ac9168e07d41d682d306062d4e06588ca95cb167c7268d7891971ae422e8bd10ced202e1d68aad06ba21ac2b58ab71506202c5a7891f10ce2e4c5a381f51831202e556835d0ad62a0c6bc851b1c210d6e03e80af15961f441ad46ab8b8a150a1adc07d1b6907de065854a83b30a74127407d85a602bc3c1807d03b2268c4b089df14461f4455583ad07be0d540fb8a770d561ebc5c787ad17060d6c405891f1232249443388790fea38941bf8417033221f673d81c490171e0c4ef8355075a268c5a7878d0b4a1b5c4658977168e2a8c0fa86b51cb51aae1aa83ad05a624b4495893310ce2dd443d87f51c4a2d3c1bf84170b4a16cc0c68ae483ef0d541ef87830a4e07dc6f6880a83ef149c1aa83df13be25843c187af171224b44958aa310ce2dd45a38bbd10fa07d40fb85750d550d6e1d682d306b630144318b6710f224941bf8b4f033216946d441e183c20952405c80b0aea3632152c867060509ce1018e491c8107661528273054a07643c3807d0f0602bc1bc83df16a60f4456c8a210a36149c4a389c5075a1e0c169892d1256373c4338b7510f60cfc1ab8b4f0f1a0dfc1be89fb0b3e1b5c09c82530a8e150c3bb80cb01ca1d1c18381f5052a01b4599c4bd0b35143e5ba886e854b07641d6878305a6371c1ef8b530a1e16ac5a7891910f22d7c1bf87af17622e3c3d681990549143e3c18b5306aa34a2152c99b13ae0b4c48c887906fa0a941bf891f10ce369403f880315ce21444168e4b0a1e14340a281f71665384e5dc8b4e980b0d6c6024de58b5629ca6eacbb90605371e0ec83ad0f060b4c2938dd50bce17b41ef8ded1bca0d547108e13123e246443388790606371c1bf4de58f060d6c6f28e129bdb146c6c64de586b624943fa8e629baf0db45f24dd58a4e1e0c1ef8b531cd21eba6d2c02900560c1a566c5a3169d0a8647686dc83b32b340ec82739b4a28720eccacd1c5a149c566807d145a0f7c3c182d30f5e24b4495893310ce1fd46f689fb1bae28840ec8de5143107661698783074a0f7c43d837f028204ec1be83411896327c18182a103b209cc6ea4de586da31446538a27144a287c31d85111171375e49987f51bda27ec1698783074a0f7c495887b06fe04e429385750a3617146e7859b0b2e151c2a18341086613ac06d8cb714323a0c4754acd80fa02bc56687d11bca2a02566c78305a6149c5668e19153e179c1ef83a506aa1ebc496892b1266) (ReplayFast.packedGroup 6 0x3cac4b34d5f929e0c84031894b118e00c400a8013002200cc18a836f1e2d33162d2877d0f1d30a63e88ba29817253c19080631296231c0188033062e0e8c08b496b929e0054009801111d6088c4b584138fae2e8a031c94f185225ec1f2841300c624cc3fa8c0a80c7253c4ad8c2912f6018c4b18015002600445f1877b0f023314486441392b6018c4b18c2912f6253c1f282d106820054009801110e2104c496890d17c61e04662c8c91e663bc2605c94f00c63cd44a182d106820184018802f064203c4605812e93130ecc4c44ca987660c0413bc2770829302e0dc81cd034e068c6054c29802200540098ca9122e256c0318963185215944814c2980c63cd44a18061006200bc00880650f8a3c3c6144ca992b6018c2af89629817253c1a088c7002a004c008841718160e8c662465b8efa301a312c2670741149626e868088271dec1db893d12720094437887116ea2e74443892d1a723c541808f4b082e1ebc3d68b8f04fa12e40b6829f03261ffa031c011002a004c031802284e70afc2054063929e0b4400a8013002200cc7a388eb04e625ec3e68063189614943dd84130c723c844b38ef311fd149679a8943002a0044139897b0cb600d4018802f0bfe34fc292812f1c6a18946af4c4b929e231c0308015002600441ec83db0f7e1ef446886030c0a17fc7a2487384ce0fec1d044138f9a1dc434f87bb0e0621cc71840639e8e09cc4bd87cd05ee018c03080150026004448683d71896104c3bf877d11a223fc46485ff0f761efc392872707fa024a625c94f118e018400a801300220f641ed88d10f7e0e6c2ff8d7a88270edc7a3827312f61f3400a801300223cd44a188eb0cb6255c284894f05a20d04018802f0826105c0dc812f01e234fc654859f0c61104e1db8033110e2214433885f16ea0c0431c822704061b5c6ec896684e7104c00a8013002223ac32d89570a12253c168834107ca312c486877b1e9a2e3c67082731e9e0c7a139c93d12722b9c45e877b076e00944378b75173a22e469c878f060209cc13e85b30db93d3e00a8013002223ac4a78223127a24e43bd83e51e9a2e3c670807f11ea1c243d64f4d876e0f941688341125a24cc43388710fea0c0418f8f3f847e3d2a77ac77b0b4a17bc4be8f149897253c1f28015002600447a388eb0cb6255c28482d1068200cc62588c90a4a1e0471a88f904460c7c43788b90c7218ec77a4e35918e00540098011164223fa625cf470fa6253c1f280150026004447582d10682312c18f82231c61312e3e985bf0f3a3cfc4378b9d0602080c71a4413802a004c0088f4711d6253c168834107c20b1410f831f10e2221c209897b1e96243462588c90b7e3cfc20a4c4b8022004c00a894f068223ac168821f0f0217bc6254f4b876e1052209c94f07c20d0416880150026004479a89431e8e23ac10f831f10e2221c1628297006200bc3e68413185304bc0878d3f03621efa209c7cd118e018c0308015002600440dc81c70826024c1d183b7074a180c48688d10f7630a4392815b1e9309b41cf4f478cb6255c00a8013002215844814dd385a20d041f180fb064136a61da8dd298170d041ed8c0a998b0e6c468465b802a004c00885271b52243474885bb11921df42888cc51d22167c1db894f05a20d045e0865b06013c9e48f878e8cb7253c1a082d10cb625cc3b18f2712ce080c4a34f27806a00cc35a86768cb71d8c1db80350066301c48f88671726217c180876d0d3e196c7934f438f5e2e3c4094f35802a004c0088f431e6a240a7a1c011002a004c7a180229e8b35ec04982b907413d0e7a1856712c53d0e4ad8f430ac636a27a1c01100260054486806300c20bdc1eb894f12b603d446380311e86167c2b189171bc223243be8ca907b20f6c1f288d112f60e6c3e68d7b0f7d3d0e4ad8035006215342b189569e830dc43ba4f3f802a004c00883a3076e24343e987a09e7b23ec2b180229e77157c011406580c200d401880650a923a4428d85dc9e5700d4019869f0d4a3caa1f9c3f3064206743d74f398db2385425a878a9e6f02a40a14f35802a004c0088cb38ad2008a4d2c015002600444b18cb313493cce01a80310b8a3cc628d854a9e5f179c3c087af0afe0f6409c839a9967005400980110b5632cc28d89169e5b15c447d4c37986e0e6a795cbef12d53ca630485949e4f19dc4b34f25986e0c5a439c22310e6231c19f83431a9a252a715c3dd1c553c8e3c183ef1a11045e08b841682d7106c0b584149e43005400980110c7623fc38f896a9e3f1c0c3d84f1d8bfe1efa686c20507660c021f8c3f11a1a1eb278dc2670d9d32ce00a80130022167c2d58cb3122d3c664d489029e2f23ec07a8022822f06e40788031005e045c09789429dd30f9418f4c898f063222463c015002600443b38ee9118d3c563bd8c069e2714142464c2f8d4e080c617876c9e2306d40d7839c9e1f3b9477381cc9dd3005400980111dd23c364818f0b8ac2008a463ccc5122d17ee40188c70ac217ea784c6e10cf13c1e34a8f058d321c6411b4f038c7a18fc3ed4f01837218ba774cb970fae3ba277fc7d70ee93bf61aa89469df717bc5c34d5f9abe121277cc36f12853bd677a89669def04dc09981a503993bd632c8e351bb13bce3748dd89dd3256c4b18ee91de3157c4ab4eef8892111c5784eed90ba))) (q (ReplayFast.packedGroup 6 0x74e19c81d3066d3d8e13486d29eb70c5418881831eb53d8617383111ebf0f041e1806c9ebb0ba43258315062219d433b818309963d6e149806c961f195435e8291161e33b27acc2f305ea24527abc26707320afc3674f5586de01327a9c65d0db93d4644889308a3313340c3806c8a2f145c28c4f4f82ea056a7a3cf3d0baa33645cd8f45878e1e7a6d6c5850afa065c0b38dac9e7b1e843ce83c917350f3637783cd0f413cee46b88671d76199a79ac9cd0032005c00d89149e673ccc30b878e9e6724943fa861a9e571eb45c78193053e2b9a792c02d005619aa790c6970d2a11b411980469e2f197475d4eeb8a363bac6004f0f9382006400d801711f53c361688341063d10ee246843b09113c2677f831f0642088c07a8a0c9dff2a2c5e88a609da70e8c20e401180223b4a76bc0111dad3a660088e9896ff00445bf4ee180223b8268bc0111a2d2e160088b849c2300447084e438022390a711c0111c4535ce0088d729adb00446b64d8180223602044c011011135ae0088d6a930b00444c240878022021a021c0110085022e008808a808b004402240478022011a4cac0111329336e0088cda978b00445e24cd980223362676c01119d934660088d1899a300446684bff80222ffa5fbc01117ed2e6e0088b9a962f004458b4b4180222d0258cc011163101b6008806c960b004458246ef80221bba58ac01116293bf60c3817b07393be63c085ef0f553a462b488fa9c2712f42534d4b86b20c0a66ec0111a9532ce0bc815892cf0a0c135496382f6056a4adc34705a233743b6494b830a250a4a3c64d0d39250e10a8316919317e41f487b084031f243ce41f9876e1e4a012c63b005e009403081f8804b2d14494802483f337c4573824b04f21f82030c22110421a0a017c201004b07e457840158022011402182cf05a20b4c48a8c0f11a1004e0fe82d506090046012801500260044017894b00c20dac1b48cb312050186030802f9dfa00540098011005e3c3401789431192258a4a1c0150026004479d48c99dfe00bc0128015002600441b68f3c805f00bc4a340339c262d1a017c011002a004c48b8e910066259c01789030d4e1db44848b75119226a2017c95b175a00944b1856712860db40174ef78c9a1c8c78d4ef18e3e1ef271ac7850bde37ea718c7c70f7936563c687550cc9357e0d581089a9b1ccc3194c4b8fa61dc2605c3b3040a0c22464c015002600442cf85bb0b9e23221eec59f180d068609f83dd034126961638201049525ee1d282d3123925ce1dd85a90f1d25be2fa87ae92d716fc3ce48c78bee2f0a030c8c7129500c6161874c805f0184018802f1ded255e1f487fe929f1e042f787ae9193243432d88c8918f231c6a6493d8b2a13cc366429b8e4a181c3e141938322064c3d741db8f861cd43df41d3857608e208bcb751109029e16b88b8812708e419e40339b2a00cc4b74063854e018a032c1db03a60c02031c29b082900d60538af0806700d40198f08804b0044009801500c6252c4a7809305b2234408b890d0eb2357c4638031006601944bd83e5004a258c18a8317134a0e8c3c7891f124a2e4c3fa8e31082e25cc0e18ef8804b018c4a588c7006200cc18b83a3129e01944bd83e50022004c00a809305b2234408b890d0eb2357c012878f123e24644928b9316be1fd471887af082e25cc2f181b90fae2db2012c0631296231c0188033062e0e8c18a894f00ca25ec1f280110026005404987591abe167c012897306de1f5c5d188eb11f623e411189390bc62f7c4ad892d01ea21c419249398a0a18b2012c01100260054031894b129e024c16c88d1022e24342cf8e9112ae16cc2da806512f60f943ac8d5f127a24e40128e311212241c4898b7516be1fd43c687ad171e1ebc20b8415053e064c13c87fe80cb0044009801500c6252c4a7809305b2234408b890d1abe0184032859f1d22255c2d585a512c623242ff8c0b074638d44818e3112261fd44b587cf189538d63e68bd90f7e18c41fe81ca92d717fc4b54c0b80c6252c463803100660c5a4b5cd5f082e06e43e78630822f231c0188033078a0c5a032c0930eb2357c031894b129e231c0188015002600440198787022e245c0328315062e256c1d1878f123e21c45c98e3112e638d41b7896b11f603d4192411781261d64031894b118e00c40198c0b1e4a258c6af80631296253c46380310066247c492887117261fd471889731c6a0c5c4b583a3022e0c92605c011002a004c6af80631296231c01880331816247c5c98e3112e63c3c18a4c0b81261d64031894b118e00c40198f248127018c4a5894f118e00c400a8013002200cc60583d907b60f94468897b1de20c5c1e2890d134a024c77880631296004400a8013129e302c1ed88d1118e00c40198317078a01944ab8963062a357c48f8b931c6225cc787c36f0ada23ea049c3a3118e005400980110f1e1e4c3be86d711fe232438787c30c12181c049887304ce3bce2c886d09de3253c60583e512f61f3c605894f07ca312c4bd4e35929e0f944bd87cd1895302e6058d5f80c6252c463833f1a99302e031894b118e00c400a8013002200cc605887110ee221c4898e3112e60c5418b836f074623ec20b81c3175a258a659ccb311f5302e00a80130022302c4438b931abe240c718c01500260044475876d0d4e) (q (ReplayFast.packedGroup 6 0x3f3e35686969f9b053c1cf4fcb85621d3241ec2c302d520e641e88389f9310041ff87e69e6f160c2be81991e6d3f1e38d87ba9f8b06c4064404d80b601327e1c101010d31963bd8c649f8302bc5194fbf8ef631cc7decbeb17bd3eee14082cc9f7302cc0a14fb799123ed65f58f7284ab08d434b41df83be09527d9c5f90f5e066c2ae4b0f80b6129424e814f02ae01b458780889f633dcc7d7cbeb1ab13eb65af888d0f5e1eac2be82ab09b6300a7d5ca3305b228c27d4c4bf09513bb6776878a9f4f299c1018a1a937326e450c4fa58362100a7d1c59d0b2a05ec0ac4fa180ce17827cfc0bf02b13e7602d80171d3124de49b8a770b4a2a527cdc3d30b3a16540bd84c90bc131662228c589f33060c1eb4f97874207a411c4f9387fe3e4a7cac7250f753e4e39387bc9f23016c00c801b002e24327c7c4890916130c2304f8d83622ce27b1c2bd01813b662b68a048183016c0604ebd8e1e2a3203ec2f700f92c961a58b249d6b016c0bb806c97131e0c5c4402f805600ba752c03f1db1135e3bf84d680fb1e9c03e4df1807a37c2652c341194930be1ae8c2e9bef25a46fb497b86aa25ea4c4c355131136963bf8da492531a8c4944d6989e635a245ac77f116939b63518e6c9d2f1e0474b4e9f807e3a7a6b7c6511add353e3c18d4e99d31e0c6744ea18caa3d8a71ec71f128d388e1768eb483c309d40f04d5f856a38f24b3c1e512cd354e3268ea098ab1224272848c97af016c00c8017003623e25d3cbd713e12d5605f8d5e93e3016c00b801b003226524f2c0db0191278602d8ba681830064711409f86da329a02dc05b13ca027c4f080c113e231545aa4d23876e32661a08c6098a70f941118f0c987f0bcc3b44c3b85ae035a60fc2ed07f20cd25f8c01d01d52ebe0f18676966b1dec5f14b018bd62f0a4fcc59f0a8522d61d6878c83d70f9478640a183d608da02dc05b13f222d43e588b516021aec0504b0180b62cd44fc49f583ca08524f6c2690d9d27a6073831693b30edc1018ec1123e36544eacb2d175d27461ed8c1e939b23545ce8ebc8147105c20e829d0591028602d89f90cb2028c05087510e1e2fc24e4c0cb1e61211e38a8846938b20244e0c7071a6e0a9c077492f91aa198a493c2d11a45239e00f80ea91c3319c3d648c38b5631ca02dc05b116a027c4f089d90ace157c4e089d506da314464c47f384f209fc20e40ef8c761a0a042c2e51d49020e0f1821481030d8c74d405d86d6314202dc9cd138a0d2402e805f13d2016c4f88e9b120e2d7c077405f86920f9431d86a304461a0c47388e310ee24bc61d8ee880b7314c02d405d80b630fc3e888b480b727b404f89cd13ea271402d877b07ca1e9c05180a10fe61d343a786bb0fb1016e4fa865900ba017c38088b5139a271436b80851392020404187a70816016a042c34904060b441db89271a71016e0408083010a027c4f086d71f1627743bd87a700b60ba4461878d12322d7c5f189d891870e8c1d38cf713a11fce381870d0f5a27a4496863b0d46088c470405b9186016c3f98b010ed11fce3f9809f094a354c2ca48c38a4614844614f8b8b462e1c5f58c72970f179c5c340ef939a0f9404f80ef13c131e6371879c916b03044f840ef8f6217a44ec40c193b231e404fc0c1116a03bc04f4afb8dae2bea7c4c16d082d3e1e1db82d106053e160ab8c009f070eec7c0c5b50f1d3dfe7a68bde9efb0db43bb4f7b86de31427bcc34d0649368e19b8da306753dde29087689617148c5854f75841e0c5a7b9c77f074e1e327b8c3b908293db60fa8b44964b0f945924f6b894a165264dc315016e334221ec43d08e531de13c841498872c4c333491b82ae0e7a02dc05b13e2246c04fc9f9013e276248dc05b13e2276463c80ef8f9e030204ec3a30611016e5cb87d713c21f2c4fc87d10ec61fcc04e89d50a8e1aec3bb833f188603bc48d805a9887027464c89d480b727d43bd80830102017402d80850172036c07089c10fce0f5c0e183b7044e310c61ac117082d0276051809d00be149c61a8edb18eb10dc2304c7182ae166a634cc470f592cc645c886f16492c7e2888da1129d2bd60618b30813f027c4f485610aca27544f08b1f13ca31c457a8c6913892c7e3568b1e8aef0b542bb42e38fca0b8a1bdc137026a02dc087409f8f4e028c04f8081010a15842b289d513c231d44f2835b0c260dec3174c7598ea030257ac7a7010a020404f80a30c5e184c63b85610ad227544e0851b15ea2724637c0e70a8d2bd63d380850102027c051862f0c26146c4848b9d11aa0d6457a89f51c0e150c065844518de31ee333875d060931de04f809d01060204042876d067e15842b48f6b13a931d663b8f6d18e931de63d8c7706f531ee4838b5f0faa27d43bd87a719362724051809f0102021431785e30c261eac38189ed0cfa028c04e808518f63b2e2458ecb091931ee33e865901460274042805f0e7a3dc42428ae108c2146c2a380e718f53dc6239843d1edf10e43664c9b95ea1f544fa4af585ee241c5af890916ea1e9c051809f0102017402d80850f0e1dec69c8f1507ae1b5c2cf89ed0c5e178c3098bdf0f561ebc4e6870307b20f7c62189d1193616441cc815715ea1b327b6c6a1013e02740418081010a1db419f85691ed7270409b80e71ed30d643f34f67874e29227b2c7f50829) (ReplayFast.packedGroup 6 0x1fb47b98417082a169c2d48c770fc23caa432cadf0f9e40ac6308a91138a29841d3851b150a2a1c5ad886519292b7e8158c611522271453083a70a3e1474011851b150a1d8c56f8a8716b6247c5c98d97151640bc3b64d978cfa3af46cb87ba9d7b3af430680910e5213bc3de869d0466100a75ec67d036a365c3de4adf98c22a444e28a61074e146c54287851d7a1b5c3c6891f172640ac3b688658ec61a7c8178adf10ca2a2a75ec51f0a3a008c546870f0ec61eec36786030c0a099613280188403173c1004e2584a607ca630cc610dc62a32630cc6115122714530851f0a3a008c7128cdb0a7a38dc51b83a510d6287a71bc76704160f2c18b4e2598c22a2428d8a85138a29843c28b030f3a2a4c3ea83df150e2dbc4968b931ae7020450f4c61938a298428f851d004635cc106820f19b638dc630879c9ae738dc6b94d7b8e561ef26b9c7631c49318658187d5015d271628d8a850ec640b4484890716ea2e745af89c515123af4549878120920e8c63083d9070e1eb4821870315221e3436b86cf151931868168909173a241c5af89c515123af4824851f0a3a008c3b38c6102f240cc1d04c61a05a24245ce890716be27145448ebd152641241d1851b150a1e045ba902b0a3e147401187671ae60e84821815b1af62a440d581a30f1e167c2d18a87209e07d40f1820f067a28dc6308a4ca09f1d8c5a0904d8c5e1d143184d738ec635ca824c51f0a3a008c28d87670ec6412482683991ae7079412e8d72a09b40cc1cf81ad02b5412628d8a8515261e0428f851d00461d9c033904907b21ebc2f18ded1e8e3fac5489033073e06b40ba904d03ea083c51b904b00320fd46918a4ca09b1d9c3b181f30576412c00c50498a3e147401187672091412e27e862ea09340cc1cc5047879241161e3806ca0731e843ce83c916fd3f4e1f28a4c938b3af4549851b150a1e0481c902d120e2d7c48788e312122dd428f87670ec6410c54889c50746258c1cf8399035a0f647a787ad0f5e1c0c2f18ded151a1d8c7e986ce938b1e044eb899b12b21e343c78a8d0dae1b6c36c85a90d9e1ff4381870d0f5a1eac545819f0be61a844e250439526146c54287810a3e147401187670ec63d1c5438d8d16de1eac1ec87031b022a3275ecebd152241063e3903717fe40fe1e38cdaa07b032c2a64ebda07240b44848b750a3e1474011851b1d7940ee222854c9d7b3af45428763151a1b3c3728b3f0dae129c2758cfd0f761f3c54350398a3e14748198022a06f1f1c79e50358622317418b4f478faa3d1a816c763205a1a7c8178a8b15be1a5c3868a8c95bf1a7c28f851d00461d8c0f18a1f0d4e2b7c544503384d22a32818ca1f0d4e2a22817c6a5143d40b63b6902b86c6287a601c7ad171e300a63bc27f18ed09de13d8276a053056c03681ad078e09741cc4fdf872a3f7a813c33f062a2b52812c7110e26005a811d0230ca6195447550238d9a1b4c15c87111cc12d6e2ba89b516b5408606d8546a03f407c51286a5155d407e35086a7144d146655a86a71459016e02d85189eab016c7aa4f5b80b63d6a7b0c05b1ec13d1e02d8f469e7b016c79e4f5d80b63d72008c05b00213b5e02d8ed69d33016c74c4b7f80b62dfa770c05b1dc1345e02d8d16970b016c5c24e1180b63842721c05b1c8535ce02d8d729adb016c6b64d8180b636026b5c05b1ad5006602d8018802f016c00b401b80b6006a66dc05b19b52f1602d8bc499b3016c66c4ced80b633b268cc05b1a3132d602d8cb497ff016c5ff4bf780b62fda5cdc05b17352c5e02d8b169683016c5a04b3980b62ce2036c05b00d92c1602d8b048ddf016c3774b1580b62c524b1c39f073206b44b1501d86020c14333816f096e200280dc6a1040a2d1413f8300a0331ac438b901788de1a6a80aca9f129e2b2a809c05b0182005c00d8019008e1a6a808c715108e1a5423789e0a01f18ec3508662a01b1b8c368500b80b6171c2e1806ca0130da4803c0e71ff5401602d8ed70f3e400e14883169ccb016c00d8e64997f016c3038609197d40063ef87e105aa26227ffc7bd1ec60cf2265c763099613342a54ffd8ac22a4a7afc05b1ebd3fee76f83151ff30a3c7fbc18707a93fd608b8f729fe7205c41a4ff180b61bbc3674d4d8e623532730c05b003639827c6c05b06721a647c686969fdf05ec7cf4d1d836a3472424c34304461a8c31d82030cce234c46d886d10922d9c18f824b081e0c027f6c7650d3234f415e82369fd7016c2e685d100d93fa63d88c4701dd3f9e2e1859a9fcb0f943d84bd98f362b2c3be8aa08f371dec3c08a9e8b97016c1e68fe50dd21e6c37786f102f606142e582e7073e09a44a145cb80b60f347f286ef0baa17642e58bd89fcb016c2e583cd0f3e0f2c1e28cdb19b22f6652f8bd914c93f8636986cd057209aa5ecc56b0ada29b45ec8a009bff016c00c8017003623426cec6cd1fc21b422e5c05b079a172c3c28dff0796336454a8cdb1b3a29d27f1c05b0e1e35ac36887bd1fc319547efc2b704d537fe02d8785079a172c68b85d5152a176453a856b153a1dd43c2836f1bfd172e02d85c90b963b5c68b43cd80b60f343ce4fdd830a0c4a7edc05b08ba2b5c339867715fe1334148806c9fb313a421c84a69faf0084250826c9fab1cac3e14f9f83563e7a7e9c6310e8218ba7e8c5a518e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1182886d09b2217006c884c01711fd189e1e984c32202166c313808d21961acc619910799661e8a882cac50f0629aa313c3d3098644042cd86270b29440e05c90c2a1c342dc5594cd19aca2b0a313c08d09020ac415f847d088a1d3c35886bb0d3e0f643db8ac121c2178c20290eb158a1f6486d82e50f5e189c0fa892d17261db419f9103026a25fc05c8cd0a20702fc08490c3026d44062908523011143fe04690fd8122184287dca810ad62aaa87cca8121eb158454850eb958242ee6c9876d1212235485d50e994de29144bb8a2ca19f15ac55150bd8ac229f2469c06900d60f52261c4c311a643bc00c90cf21d243ac85e50e98c9619c487450bda19e130c46990ef00320fec84283890f46146c65b85950bc6053c17982b1056e0f64222909d21ea1a7c85e50f7876e28f287ac45900da43ce1058294a1e30bcc84e50cf8986234c87790cf003143be0da81ad180143b66ed85daa19f433c875c6552125433e04688d30a360074867908491a71adc46950e985e60aec873c26303e543661fd83fd0031234e46983d30d764362872ca8f0ac62842871c3530ed9436675090caa193432453e50b3a14a42ca866cac1214e43643338b2d121e35cc8668a7c9c17020451748d38042007446987630cda11841e980691c161652469c6b711a5435e05790b714d9434e6a3878314dd424e15f82b70d9d2e862ff8ace91a7130c23e84770042111423083d321aa01a486981f500d6007434f801902b20afc2cc86cd0bc6435c6b7861111a608642028ba10fa6438485383d9158a1ebc849892c91a73a240fa83d90d3e234c870cd47216742cc56548d3a14e2b0486c85e30cce234c86fcb5f0f5e43767fe8a82a1b7429c2f1869f21b2199c4698b2d16be243c3d78a2f01022b2286cca79219a2a2286bc01d02b2166400c82b1057e1edc3a750d3a1a643560da81ad0b31434e00e801913c2056415b859b0ece07ca868c40107fe0062867c547218705dc0ac4b2b815e29ba261cb2b0986023c00e8eeb02b205dc7264bcf85a62f3a595cb2b0c9619c486184a31bb2432a866c5611581432e53e8ac12193158454650c3965619c43258dd92185431e0578a6aa187130c84d90c2a18b29842848a5ea187023c00e859902b205d423e862f159d430655590bf8ae2284a595c4c30122023c010801d08c20f4c034815908122b4e303859889870bcc261851b16561aec569509391ae424a85ecac521661ebc49688d721772ac485cd0a72123199c5208c25840628a2569c4c31dd60e2461284eb1d4242442fe851b15a542de56a876ca1671dec5614ad3888a1a7c3588ad2984b130c77583892122053c1ca851b088a1a7c2ca84950946138c03686b1216e18b461281f504162b046c990a7216542de2228ad38f460f642a38ac5214e2b0485b8d93133a2b4c3b6890917262354333802b0406261c4e18279145942de07389a0a1671db448488d52127199c55850919dd6053c28d808f0042181c859849509c6120484887cf0c5942461fc806d039a151c62e837b1cf2082c7b044c38d761adc84d802107a6118426190910e6a424a85aca910aca2aaa859c6070e364242858c2cd215f1f643a750ad956a2af45168a5b148a21261688848a1572b2c54885e9155542a655285e91515429e65d8ab0a14b1dec56250a397622a9a850ca8f0bd22aa284fcad3156542763288768a13717f456750998ef61eba76cced9212e280c2b38a76a12f157c2b18a089db32a1c76c8a72a12b0d641688aeea12718b456750918b2a146c23084c308ee13d2847c3c900d90896112831ea11b01b424e8d6a9f9b0b9c36786e51a323d7c7e6508b836206ac1d05089835602fc08748dd8d4203bc46e876c9ed714847b550678032419a843c3cb0df61e7a842c51b1dd632dc2cd50838b8a146c721879d0dd22dfc0bc81831dd6166c65b854a9b831c7c3e1413b82763702840c7c71d7941fe0818376a0fb19143568fdaa0f706bc17683a11a3a0a141365079808a0cf2718c71d1c6141de0e183b7014541d62a48aff01d53896712837ca02f1ca480b5073894a1b32838c01b11fd41be1db8416a0db3d8c34c506b9be62422834c2b10e9d1be63ce86f91cb5419e00b801b1201419627981b5057e0062831c7510e920a34166483b90762002830cbc50e993d967b28924a0bf05fc0e54e638036005c00c802296931fb41bf859f169131861d38e6318c2221282ec04d0915416e4328546a0b32dd467e50578d2e08d45d350559fd6151a829c20f062941465bb87eca09f0ffc19a504987f21f0a821c6d10d9a07c41355033998e1ef438d8f9c9e57038c1894ca98ac22a22612c06d10731d1c39e8294845708ac2cb467f8a363004115c595029e12740364209876e018c20a8301195208fc1158839041100d63bd83e50cfe190401a4279876e1dec443891f125a3d2c20b8d39180e09e4795816d184940b63b186d512a6357a5cfc415173e0c02815c36d009934561e38d149d7b2ffc37c8c949b2f1aec5b94c958f3e1e742eb8ed6806b0edc1a082d10f5a24b4495893310ce21c45ba87f5063e0c84603822719520c0c0328171097200d2630cb7516b52b7e3d0879d0df31be476b49c5841e19e2432d02b205a244c3fa890716be24245ba88651526318454889c514c2146c54289d7133625643c283a707be) (ReplayFast.packedGroup 6 0x2682857d0af1d0606c40d6808705e20322796c0c9010d2f4606284c308fa120426484770b3e11143878ae108c216ec2e385410b8a402c693870f166e333c5e884031f4a44925e8c6b10e1e0f6434f82b70562424c3a786390eca1954044911913020cfc5e8891f1ce63cb43ac877f149229a45368aef143539ce5378a5b157a2b1c7398a2c9e5b1e3c1d1831703ea34bc3338b2d121e1db43f68a6c9a5f1fb45334bd190e22e4c3b68a6d14562aec5e88a58999f10041ff90d1039a005c7568e6522623cb2261d109036a34bc06284c30b76333a857d0af081141a615f9068a2134424261851b1a5e3dfc2045125834e447e09789a0a213031426185bb08fa34bc2e286bb215d43be1bd89a0a15f0ac415f90ae9a5f34bc23e86070f721edc0da90691ed3006c00c91089a5f130c28d8f7f018a15042e385bb090234bc35d8f68986730cc0ac509985de0bc40454f699ed2100a7bfc08f035a32dc2ce4f6988023a460e69131134134be06284c30b8e146c048808d196e16740ac86b11865333e30880910811130e0628bf508fa0f4c2618ccf036a34bc00d86bb213534be15882bf012206d430886210e9d333e0628b3387a62fd4290801f07130e242ce4999999e1e3a47dca811522158456344c3803e0e24290859d036a1edc3dc860720d2006a1c4c17b035a0562062c38908ba03141c4866d2126266426188fb036a437c35c84511e1523ee0628d2f07110f267af83168713266489d851b11f61e8c1e383c907122ccc03648fba13244ec87789991d223dfc86f84c307b21a7c22780230d762404486877b0116178c28d8e650f5e24b45c9876d0ad223ec6378f68a13344ec87789991d223dfc86f80c509861ee430385ff15c244927bfce910bc644ec28d8999018a130c1ec8445057e0fec15b83f521263bdc89a91390eca055c24e839f20423d7c2a380df00da0f1c35d869f215a42645648a43145629643bd8f7ea133438c4838b5f21322a4c2b48a149d2344ec877851b133203142618f6b161619fc6008089011609841c480230d76399488f8839042e31bc748511f9272447a89ec34d0ed944ee4cc80c509860f4c86a8c71225644d489c84f300361aec78551398d9a1b443b183950b3544d615f8ae1011144ae2ca85990ec60e5436949999332117406289990cda424c261912b1ad21ae40da801700363c2a895c0c5133234be336909309863dac35c8c9b1e16148c6978016993706b404385230b2d266664d84c3018a26648778409098603144cc90ef1936146c575801b002e420c2ff9125a23e1aec481511f8036005c4d450838a36447c2cb4c9b898603144cc90ef0a36024415f82b70562424c1948ae10eca1274044847d2042151c88180e101be30048418611224a085c75c87d31935449628d8547080a02dc07082bb06ee0ce2841c0e105620adc3db879d042e326a4ccc3d321aa0ca4313910f0b2a35a42798c7500d63672313c3d31332006c2cd84610ec601ac7f04329857e36246ce40c58986189c062832908ae42140ab88fe8653189c35c84c30c4e19c40628329226a445486f90831e1544565859115223b2c2c89485948653024415b82b1220232dc638859b01120e240a784550651437e00b84eb18e1420e84d801a9f9323fc638c52318e13c2e4818f0b122d019603282089dff2b24892876c98bf0bac62f4e018b5629f269acacf0bfa006c00b845f9cc6158448b412d949a3bfc50f40c5a26a189c33684c3018a10142048091220232dc09687a30b3605e47008158825b44d406284090986440415882b70c4e19c4096845708be02242a38c9b81c2037c1e88329852a01b2096c6270d7204b42f180c5220a0f6434f8329158a2b043d7892d17262e866c9876c8653031409684c3226a102420286270ce20ca41b4912701b211440444329a26a102415d8405220a19c41ec869f06520cfc2f18ac10eda437c483432985ca326c19c412da26a03142048091196e130c8808594818b44d4313866d09860f645d084570a36421409c9103223a1edc30385ff21061da466882cf018a0564044890d0082010c468890502ea100c1d38c9306520dfc7e4812d10f63c3c4428d349743189c35c8ba1225544de2b48a00a26b023c65b90d4a2670b4c1d2837ea26304bc1978136a25f02bc538512b898644ac89785210a4644040438402a25f165c2ca81ad196e44b60488402a257189c338866d0986100488e87670a42148c0228041008644a419c8599220605640bc81751bb20c5c0978376a23b1da42cb8595018a44a2313c6270a364474261908502ae44a42ca90ef225644b4205844f011144b61fd911120e144ae1fa83f9225617f4838512b889e3372894ccb70866022a893c2e506293e9e7d38a32a24b29741a38a46a247151c8819084a24342148818de0a1db43b46ac511fa206151a88ec627210a06b488dd1031c9944663a39117842e0f4414a510d842e0a5286dc04303a5189e261862721b61aec1e990d5221a2c2c2ca91158a4223fa86dc62707a6130c1ec83fb056e0ac4880859b0b2a055c1c4814f01121e8c86d511386b20d0452c50db888a1134036829503ea42cc35d86b121b52b4e8598ac50f5e24b45c9876d1581189e261862707a6435420483d32222266456951118c0e1654887c5210a46022a569cad32215266600d80171332)) (q (ReplayFast.packedGroup 6 0x18048a89119815e29b45378a711b26351c64150ef8d3e45548a880af14da29845378a6514e2364c6a385e91905368e222869f1aae178c30090cd1a8702bc5368a6714363e9c5348d930eda33065898e5e823f0d3c05d86b11a86031460985471a4e128c22c847d0d3e420c2f186111e32433413583d10caa1b2c660821700da20e414a86371d720b2c08f81291b453c66389902520ce39846ff8f191cc909ae36790cd04ca09ac12d90e1a0f23e42135c06d04d6037c04450cd81d203840368857120223ac46889031e33434c6fd4d278b2a3c642cd4c1388c20f4c034806b0b2a166c0d78d55193a3e7c81286d11abe0cf205dc34f017611dc23e8d27018a1ac43878bf52016215c2a08c131ce6433430489850b121d943688d8905060a1418b9078a19b03140ed5079802e39846ff8e650fce3a6647983a710d5304e3878d4303b618242c48d891d3126e66198ad5216e242448388d5173a21b44dc8a6714363e9c72f8a689373304c4dc4d578b2e420c75a80b90c4f215c04340bb8c4e03141a786b10e1e1ef483c8765059e352436783d303de151c05d88f911d623444818915069a355a83cc0c5069e076c30486b10c4e11f487084810ed219547948ee520f20dcc8775079a2a23eae23083d300d6234c2cd821522060c5a794c06908c2151c07280e901be34ec61988f911d6234448189151aaf0f6c57746278c4e350e17282ef05e223f448688eb11e623441d3886b1205189e062834f03b6182438787bd15d61da432a8cc10c4e11642a3806d2206166c6a186cb2231350e63780e11a8641e2313c3d30c4e1b442cd82b51f3e0cf2660c06908c2151c07280e901be0ddc8904c3399823eaa1a7c0c5088a1a7c619834f0ece146c2918bf508c211f41e986b11aae1e743ea8ace9aaf01ac0348f290bc6453c5608ac5220a355c8ab90b7067e234c18881f52199453e2f18ac5159e18042fe915b22430cdc19a8043045e3e72794c59902b2023c04681a30e5a18bc858434f869e452c7448f28a1af0fac5254f29869e452c794914ea01343745644f29a2963ca45674ffb9bb62b92794d0851c0e3c660d79102869f30cc34f8f19069e2b0466886012242334430085fd158a32dc230859b00d601a42f18d552206007410a88d315a60cfc18c8d929d33005c74c80c106790d3e78c85e318664414062869f090211f4794834f20122b145608d5721ae1db463780e7067e3fec4c0813305d2010a804c5e3069e44145fa846107a62b14034859b1582355c6aa8f9f0eda02e419f81329e53178c8ae8ac522b6457c79490c7201231ba8afcf29218e260466e8d430676078c18a854101d23554842515d97ea11841e9859b00d606bc308809109e642c28adc33f15a744ec5694d57920e2d7c6ab434f958a456c5368a2b14b228441f5834f15a5456e1a99157a2ae2b4a8acc33503c625fa8abca5707d629aa8aac47d0c593c6678c8cd1229f16548a783d2a14721ec5ce89b9074e33a2813c3df14cd3c6661984450d3e3e6c35891551ce62b1456090a3218e31bc073859f204e1d9478c51559f3630cc79490c722aa453a851d10506a6438c4838b5f10da29ac1ef90a30259455680489a0a2a70f7c537515198de268289dc3df14d530ce0628c330a36076c2ff913aa29b080c5224c3398662c0c8a5c5c517e930ce23e90e1229603146195123802e0562870c5ff0f9e18b4668c5bb17e930ce358869f03b61824303914d1ce633442228c332246167c4cc8769123e235c5c98f192172438278cc9bd05d23c62739ca6f158e28b452d835107b639ca813ccd1214e266448f88d71726427c3338ac1145207d48138e9aa29f1654841808f196d452e06286b103b61824303914b229b195c0f8801903da1c743de87470581452e3b48f29a1320bbc1788089010e3da2619cbf508c20f4c794859b00d230ca8a4c5fd09e9451e00c88fea28b0bcc47f40c58d7603128a1c2e7228d3d2615b82b105290ca61fa82ed1e91031619480c517a2113c8654bd1886e10cc29086d321262b841ca859d036a2f427bfc2610da53a462b58a22870b02045144137836a3dfa062d14308ba0314264847d090204dc8a1900b0b8a15042e385bb0a360ca43ec9069228a3a4420581b102aa06d47bf8f2d0ed20e148a3c2f3042d3cb63b286551e590e1613087690d9e1ce41c24e9187ee3a428a2c5bb20160b9c7af831307920a0c1cf81551d6e102a09bc0c5228616ec19485c707fa07341fc900b0a8213242409145051e0a0c09b82e706260e7c1ba9089025d45161e491449a4f181c3928d26a28b0fe409bc373026d0f2617383c8a287031435b8bf4a283097447f513f872a167289dcac1154e15ac53e438587220e1414a43298d6e0ca289acc2114c10e262908388a24b0d4457751098ed2183c17580868713007c2528388a1cb170403650af9ffa2b22696c185030e0c5a667ca6101ea2802599c56f0ac22812261d0e514fd10361b49126865303142618b33036a1624194840d15c22f46279801a881b130c0628b330b120ca40da8bd1201615042e385bb0b16161c24081b51a5a1aec6678611081a337484c80c902062682667c1b50c0e333c2014bd189922fd463a80211ad2006a599c4c3018a11f45998541089e2f448574d2d84be006432a8d2ca15f17142dd851b0d7642bc2024137826e) (q (ReplayFast.packedGroup 6 0x2b4c86290baa08b28d41018a1ca0471e8c2299044889b09ac226826b086614842cd814f204641143d1502384d6408c2ff909b889e2b3a811c26b086610dc49e85210b36053c6f7844f089a1a7c84d801b086e03140368259158a408c17390b79ebe0e62811c52118c62b0485985e322ea42da800c3e514b13f265ef8a529983139c279874e927b14846f7893d1a9e006a23bc66d0ed10a563e58cc684d71aec80080c501763f2414a85910d6e1ac423b8cfb0d3e11f413545919d421644338426b874609ac3b28ca118e2240c47e8045008623ac479833d0406256c48a4ca18eca1644650426b888a330425e83d3208e408c66085910bc6385c1d0826104ce1b2403681830e7209ac86f50019f9202ec062900119ef0bcc67b5001852a3f2405d80c520021d941cc839b1a3a09841338157029e240c03684591a69400635886b7052a3f2423b80bb19f6031434f87a3088a4004811c38d0e7140062f18445200216441cd82f50e7140066388def0d9a408c48188fd120224343819000a253060c0644e1785ea0bb41c589031202243456a86cf0ef645da6b8ce1700d933062cd838f0da519c61799128871b182417a815710e6437a14ac67119f63f2405d8477045609842cb81550b2a128c35880c5088a1a7c1c68399179a450c14a438d96160e3414787390caa36046b880188e73240c47e88f311f223ac5d08203198119c605d8fc908ee08ac130866d0d9e19c48bd82958e720a528bdcfc9017611dc1c68bd29f931ac47e48cfb088a1a7c8754fc9817611dc3368c3f1f9145c66c98c829f9311dc05d911d1c123f228a6c155074140063bd835d1905163e5608ab1148228a452b820312b511de35d851b017611dc7a38ace88ef031405d86b70a3611840358cfb043201a423b83d308fa40042c78acea293453451650018a3640028a0c3e514a9163e1eb91710ece1d8c1cd8cff0b1e439c3168735229144a613483a099f702ec06282e722524504264854120163d7c67d83c8a2f30f9452b51778e06320a8bac90716be45a65ef8a56a283031405d91290a36151c07080e905ce11647af806d22820e62894c0bb018a44a42648bf51ebe31ac0ab9168a2531aec894517383ea19aa1c2c385158144a605d80c5225231c48658ea11e1545c60aa86010b3145be53d916d8ac22a2a8b5cca914f1439e8738018a28f05548a351698ce20b9c22d8f5f07920e646358eb5228309848a0512985ce12f41e98f5f0ce20e6463583c902ae3ad4130825d2251459e4968d50864f312419351658a36349c8428cb7011e440a240c51b0901458e55591619522159c509515f955e289c4bb8a3e8a1f143c3f6512785ca0dac893876903ce25fa05dc6bb017520ee41d8a909aaf355c55e515d86da0cda8adc31706220dbc0764f1d8f9a3c727d7cfaf0fd9455e6a3878ea2ab29b48a7c7ed17d6322288ccd470f1e0e9c5388f15146541468a590512231452e87e8a5e999b088c66651358f1e0e9c6038a32a2430e9c1db8a32a2331db4884c3631c8d43f62b08a6082470cd4091833ca1df05b420e50cd86d2130a862c33f0631428e05f8042a14302bc5324e399c7229c283fc3df14d141e68508ac8a0873224537913514c902ee35b80ba927b128c49e50018a463c2a7d5c359148d33ce25185fd0b29130e2618b3319e50a8e1c182a306fd054e3bf8152937326e40364f2996a2252278cd00115cd37965308a4d07b604b241dcde5150d081e41d82069b470b6452c4d6f93e235bc4ca484f909e1db205bc0b70085355e2d58aa49a9f1b3415c86d29a8729a46a78a5499a3005c62ec0191351304e3938d889607294c51e8347060526e6393825b0d9d0d3e174909c84cb13b465b40bb869e02ec8a582650ec6146c63c83d31a9109961a780bb22962c0c63c87a30e6a1f5413284591c0e3b5c6ab8183079e215c66e80db1341189e1f28a4884cb452c23083d300d616546f790fd208502ee1a780bb0ec6146c5fa846107a601ac36686d31a923f843888265159e18048aa4153875a0e0a075c65504ca1b3a05dc0bb069e111434f80eb09922fd42a0900b19a211f4358862713721c0c0a986c52212350a0a9cc13010e054c2ce85e30366446417580c89827195412f86d29373189c3ec823b10ae1d3c043828105120a2c36787651e5a0c5c0788107015e39cc4dc8a6c8c4f1f643138713204a1c4400c8901121a23ac4688903120a3c6486983a706c60f7c799462790ae1d3c140828905960a2c36786d10eca128c18b90e08903349c2a3426b9bde1274046823b180206cc30080c90c4e42c211dc14b02a6189c036411f867a0cd483f804281d702ec1a784810d3e047c11d826b0e0637bc1e986c50a8e317407585e30c02442488c40eb8b2e05dc05c8f9f034604d488480ea84d708ec1a786b108fa02ec13584591b46151a135c08d08c20f4c03585950c0242c211dc11f069e1ac411d87030e26409438880191cc22f5c7328f3511e60d8c11188dc84770d3c35880bb023e39cc24080c50d3e304c22c85472106349c2f184a3219a09ac32a86cb1e5241e411d806d05960b02609ce731a8e11841e980690b2a166c69386cd0bc604e464e8f9f0c7219547d5900906e630cc6a88133125a24ac69d885f2146431208fc0bb069e1ac4062869f182611642a3811f1b461c0c39a90ef0bc6) (ReplayFast.packedGroup 6 0x18ec2ba80a706c61dec4838b5f171e274c48788e3234e29cc2fc8ae70fc2090648987f512122dd41dd8f890f1d029e4e9877b0c76243c47191a7121223543d4819f01de1a0426e8e9f1026225c232804b1cbe0904053450d96ea235436c900f096a31ca053c9d3121223547368b5912261fd45ba8ea300960eec72f8e17047e43ba012c69f0c76243c47191a7121223545ac8b81173a46940538a45150245241ae850d185e01843338705096e111c01285f91521029e34f863b121e238c8d380a72345469e01f803d0d09029e3bd890716be15d430a8f81171e158451b863b121223542248e6d16b2243c4718b750406391433387e10ffa2004223889d043a37f405387e29f0318ec4838b5f121e238c4e087a9033e03bc340803d1f0146964e3835d1809468e4838b5f0d3e243c47189c10ef6242446a8b5916ea2e4c31d8a35132e41144e9835d1e72199c8cc87a904f1424635b916aa03b16fc3ea8c78a03712742674f71858e3dc27c0c4dd0bf539161df8f80989f18b437390ba83ef1adc85381f7156243241c2890911aa02ec56e8a0f1a9215c455340bb8d3e111462780ba93eb1f8404d85b10382187a4abc28313e924a67c189568df331dc494421d801a087422586848893112436c86628ab7088c34283250ab6067484845578b7e1f5437c442b89ba155c215844a83ef1adc853869f03ee1e1c4f589af12da2ac455c8a41145230bc101835d0dae1db423e8909173a027453e8da984060d743b6890911aa199c2238c2f096e243c4718b8100c2244c3fa890716be2e742868705004a0fa463b8e450dbe1d644768da9100900961ae880911d21b7c02a901b05ae0092722cc770dbe23a44768809100a064c1da84168a1b080c1ae876d121223543338447121e238c5c08061173a30bc321850d0eb2262480e8e45060914361ae876d121e238c32186810d06241c5af890919061eb426e819f1d3e37c428680a6813b171479887a3019602728d0c1a302ea072a8cfc565154d46762dd8938a3331db44838b5f121e238c64186811a6e3a7c2108897009542462b5881283ef2b0c34f86b7174224245ce8b7511aa364c85391990a362ac45208a2908ee42441db82030b3e11140fb8308a337146c5b485050b7624e4826873d034605d423e81cb090a049c2a251998d3e1adc5d08909173a2dd446a8d93214e2ac45208a2914fa11dc84883b70406465e29b830886cb0d8c1b289fa9fc303847984d079fc2084458b8d069fc30a3c3748647041e3b5c24e8fe08d57146c3554e898de616fc74451958ac22a0a081c1030085464e567919195ba26828c7c6410d012b7628d8adc95f72e745ba88b515f62d1a8bac51b01d245d26a4c51b1a91463657b89029c4f05c4713518b875a0b4c1be41d9844207628c4c51b0b7631ba865c5c721953c2e1cf86c318e2166c3b385210a360e7c1348f0aa30f08ac2cc87670d860e7a8c2c51b0a8540068008ac8a307402c600509587fa0fe41fd8017212946062548c70a223053c1eb50dfa1be2c2a84ac3d907f60ff484a449f893e444284acf3517ae399473090950fcd3f1e3038fc6a2ff0fdc1fa8018a2fb0bcc1d082c102aa006248dc2f5123545ee5e48211162d45de84981b521892fb65f687aca2eb402c2a54c6b85ce055c6358b0aa2ab402c8655145954e450e2b28a8ca20f14842cb8595029e126403650eb82ae2c2c762839b0b3a402c85d8187097e1782872d0bb0c61432e85d8ace8cdb24ec3368212a18b005c7324f5985da3d6278dc7131e3542ee2de90e4a16f128c38886cc9f433b148054f9b8a3611f46a4c5bb0a85127e24f808a9a6b127c00d4cb180d63e8263ac5e9120931ae2ce84bf1ebe2456635839f056e09b247ccabd145a2b1c52d909514891ce647e891511f2240c84a88ea8cdb0a3c1ce45878a42006c0aa859c88fb1ac405d43d39e9a2cd2135ca4d0ac2292a05dc6bb017609ac65883d288c32aec5158d3515650f4e35d826b099202ec35b84610a42161c7cd85c107a6167400f847d18ea167c3368159034618d46a4869f0e7119b605d826b09921adc63a83d308c214842c38f9b0b8219b284dc3b7148541461ef8e389c2f1e3c47d4cfba2aa2b2239cc8fb20a22b02336c06d1efe432a2c8ca1d0446292a23bcac51e2a290205dc6bb017503161e482e7050642da05dc0bb018a161c0ed40bb889e09ac23b80c5088a1a7c05d8cfb21d6402c1308e170eca195476281570e7111de135851b018a1a7c3368457017633ec2c884771c2f16ec2e2900b0da616346938ec5073a0bd470b8023120a17a4480459188ae402c28d826108ef164417a84769d830a143694e01954e29f46aac55f1519161e35d85869a6b212452c45879a6a161c8654cb39d82247a2c3c587086e09ac2c48d4f19662b3c69ac44f0b0f09ac06280bb0b0e132469a86b708c134d62c5900b1a4e3b1417a88fe9a4f0bcc12e83a08b23451423b458784d6031405d85890b22161c3b282f50da6353c481808704c2402c69a45878b16161c1d0847704c2402c5fa4cb38bfa180400d4ad394a216ac525444d9c022a9a135c6bb04d610cc290859504d610cc290801f089a2b4c2cd8def220d2b4e56985ff213609aa569c26b089a10cc21b893d08a214842cd801f1aaa019c6f78cb31a4e178c01084450d3e1ac456282151582)))) (q (q (ReplayFast.packedGroup 6 0x2ea5acca33185e286a595d00b0a3627d60748546939318dc0be8de0914f067c0fb80250d3e11f47cd88a7144e2af43bd89f5015e28fc534820306ba1db46418909120e1c0c5ba8b9d16be1ebc1ec8b2b076e272418449f5954a11f456e85711419229e0fb80251f3611f40cf86b7113e1a7c215ccf3085625144c389c3145a288c2b889fb15ba2e846c99171142e24245c987050e0e09e45ba850d07d2209468887fe885733cc31d8527085602bc5d08d9322e2242448789071222244c382870711aa2e044718b5f119e1fd45ac91a5234e1ebc1ec8b9d11aa18ec5ef83e915ce202440b88bd114e27d45558a6f148a452452d8c2f1cbe423c17684b705ae424436f83a300aa0b1c605893f01ad27d65ce8b7511aa143473687e113ea0eec51d878f040605c4184442b99e62b74040890716be1ebc1ec91a31bf610ac5324cf38eb21dec6fe897513e628b46798a452292423a679cadd217d2cae2cf900b0f1e09841d18bcc833f07dc012889f033e178c2e590a8913f1b9424e850108b2170c267419f83ee00942f1851b033e1b9c80591831d6a151a0cfc1f7004a178c2e5819f0ef642aa0cfc1f7004a178c2e5819f1c5a288a0cfc47d03ee00942f185cb0d3e067c4968b930eda0d748c9899c833f067c040455b8ae226fa215c5711401067e23e81f7004a178c2e5869f033e10ac3d4904288570d8c31d890f11c6469c48488d516b2244c3fa8b930f5a156c3818c75085602bc5958279146510ae2f18add113e167c2154c75812e026420d489f98023dac7f08f310476430a215c90f11c6088431d91a7121223545ac90c116ea14343f6824314c9067e1b189130fea243c5c081f70d6e1a7c0cf80970132469420d8f5f05ce0f64848419f86c61a7c48788e3044218ec8d3890911aa2d645ba8b93120e07dc01285e30b96149c5b483d90f52067c34084dd101a227c215885d059e42447af90ab1cda14348cc82431cbe080c51d4b6983ee00942f185cb0f5a1c0c63a8b691ed63e1433f885711fa09e44864b698bc6172c2cf900b04c21b3c3b28b6907461e3c8554c758bc63d7c1738b691ed63e1433f885718ea3a8a5b4d00b04c246a436845cb8a3616ec5b48939209a33cc7b5873d0e6a05d40d1847d2336072c075854501b6011a012c02522dd06768cb8666804b009435b81f7033a172c53c901d219d3abe8238b109d2302bc53345cba03a172c7484d25802e39822e5d01d0dc611f46d487870d3e34943ac87831d5e274c4aa8a5f0b9628d4822908f8c7630bc1b18081121223545ce83011312397c1da84b71bf1172e3718ed71c8e0b9c2e58b170e6a09848d4900c9a4b36a4692908ea35316341cf508f810237ec4838a5f16be1ebc5ef83d9211e292a692c63b01022424487890711aa238c5af8b59234e1be46924da98dc6127428085c9099d34963d7863b0dc61e1c6d48d24a11f0bb47c0d0911a2a423a723ced70f45067635b916b1c8e06745674ef3914e026a757c56b1bf917ee858874f055a1b420cec36303ee1adc2828897004a1a7c0ce86010bfa17ec74fc9d315df15844eb45fb8eda241c5af8d59121e238c110863b234e242446a8b590bf62a045398a5f0ef6143473688c719061ebc5ef870307b20fa45258ae705da1f840af8d1900da09847798ec48bf718ec3b6890f11c6469c48488d516b23a7c3ac90d30ef636a47c88a4504ce3d7c17385fb07322bbc1fa8a5a9d3f18ec48788e3234e242446a8b59120e2d7c3d78e9f1cda3aba0cec6b70d3e1db448987f5121e2e040fb8025033a3e028d1cf5f05ce42461cd8399029e08720cec69f033a46927c0c69f0eda241c5af8d59121e238c110863b234e242446a8b590a0a225c7c08a8114be1dec2868e6d19062f0c3d78bdf0e060f641f48a4b15ce0bb43f0815f1a3201b442b8ec504c2055c57b89169f031a7c31d876d121e238c8d3890911aa2d6428288971f0239b4757855a9f031a7c3b68505112e3a7c3bd90f49d3f243c47182210c76469c48488d516b2241c5af8bc30f5e3a7c757c5fb1b52291274fcb750a1a24a2012c1f71d3e0092748ce91143934962b58d2514753a7e80e8ace9bfb1e0c7574d2587b20f7c53282e71792345458b4025804a45ba44bc6e508fa3a7a012c0251c8d209636d83b91a0500960128ad11a4a29da37cc9d30ad6277a121c77b0bd617b457387e1014f16c41dd878e804b424404086b7212218ec2f181f71212243c48988d517021fd405d802505ee090c05390f88443088438380ee8bf70f648a982e71ebe0e6467b839b04c2085475a83168ab7244c3fa890911aa1be208ec4b90cc5029e2828e9f0d3e0474053424386c6067604c80950d3e093c11189cb05ca026404b889708350476484850d120e2d7c34f890f11c627043bd863b234e18542ba8f810f5a2e3c38185610bf6064c1b185e3033a242434f863b121e238c8d389130fea2444412890710da15d42ad811c843b0984036411d91aa39b434f863b234e2d645ba8f830836105c3f087fd074e227410e8dfd117220bc05580a50016112c342823f0486199408e86d714c2281475190bb00da07248264ea384c2215c57b80229d3f1b9424e85bd099d225e04c809707b20f7c20e89cf07460e6467b839b04c2055c85d8f6b117d029e484850d120e2d7c48788e3138223547368b590c2a) (q (ReplayFast.packedGroup 6 0x42147984d8980363ab26c0cd190e263622297c8d5173a14bc45c4cf390be14245474c4f878e09847bf8765073d30c61d2835908292e2653282d314752da6579851b1bf6240c3738d19094a402c7684b139ab228ca572c5af0db231ca494c73f189d0a9e07782a70f59230e589859c875f1b6c1d78d0291573dcc53548a9811612a244bcea90ff903ae32a90b700321c4c07546338ca612942218c311ad518665328b4f147517ee32984a512a517b63f68a688bd7053c85d918702fe18ca2e5c49d1d4107de48b85ab1209077e17a90eb1f8a005a0cfc653094a42dc78d858681373f740364025804a067c74680251582009404d8a6d158e1adc0cf86d715662aec3738d191f62057c5368a2b0bc6077c59585cb015d077e5638a7f14da27bc4b883811ee607dc48c85b316be1f8430c409b804a2b040128ac7033e1cf436b8a2b0d6e2acc55d86e71a321b9404d8b2b148617ec59e409b8d6e2aec5598a2b158e17ac0af877b0dae18ec4f789b312e21a7c53f85ed1552230c2d589c903be247c48c89230fc231145af88cf115208845e1809a8bdb1adc55d8ab314562b1c2f5814f0d3e42ec2f68a43040624a456345ed85ce3d7c78545eb829e057c36b863b13de26cc4b8869f0bc6460c53f8897155217ac2f688c31392077c48f87e1188a08845734897829e42ec872817f230d067e012819f1581155e1b08ae488c322a444b419f833e11f40128a2b0d6e2acc6d488ab08c217143d18e471e62290c0c18b8900da0f1c5364461804a29fc35b8abb033e22ac23e8da914562acc2308a6d17123564521892d0aae3b5c723879f10e22aa458b8735199a215c52c8b690ada28425b4c2e506d20c4c18880d905064632230c6b7004a067c23e8da916d2290c679846105da3e040da83f5218a128c388900d2272098458b4cf3804a067c35b847d1b522da4521846105da3e046c083f507ee1d8c85b90c488c328ac1aa8ab3040629fc55d8a592002118411182d11e1a21bc5ce853506092da676b8e470f3e2c5c39a826110ae2bdc5b448aba03a41e20cfc025033e2b022fdcae31a71067e35b8025033e28ac5598a43040622ac6798ac708fa426c1aa8b890bf629b41768f9b1c2e43fc7168611036a055468e8ec520160f5c0c18f309c5b1f64251871109f6330436882812161385e176851b1b02339c6fd87110e2643140aa8ec5230537ee57989030ca641ca6c0c3f707ea43142518711227e1b42679c5e30b9641e2579c65505e6360204dcae70136064c30f48ab833e1adc0128abb11561adc0128a2b1566290c1018ac715761a7c494d09b06aa0e0453f8ac70ef618ec4f789b312e22a3c28489290ef618ec579892d178620c2579c8671e763aac42f8309088e0b5c5794ce785ea43aa455ca2b156629fc5218ac70ef618ec4f789b312e21a7c84d8355151e17dc2fc8509115624a62d9844915c6385a455c38104061dec31d883110ce311479d885f0612088422382d701a63c62418c77b123e09e43efc3e7125117ee4f789b312e229648008c9910ce09e20cfc47d0bf6067a233c70508ce1a022fdcd492321067e01286b71566067c55d41df9cda1b6c3ef419f94fe2b1c3bd863b145627bc4d989710d3e15d41c081df033e29b47d88d591f5e1b64496892b0b6a311402c8801114a2a3c2fd849309b21c1434045fb8c76142445c82e105be1f8c22384651061067e5158ac707021dec31d869f05ce067c55485ab139222ac8d1806b093a14042fd87030e221c4c3d590c5125605545ba8c368bf71f642fd48ab8b561dec4f789b312e20f643d7892d125624c46228b75119e08847c180590fc222ac44b84d10e0a017c52c8c3b87ee0fd4862489795ce026c0de861e833f141444b8f5f2346067c30085fd218a45dc13386550ca62da648d890283bf077c280889720f12c4e75081571205077e5638a7f03be41e24e4c6d908921f7e57188c283bf178c1c0877b13de26cc4b8869f033e29b41ef83a703ee16d42d987e10c3224b44958c45044238cc0ef461987be1dec4f789b3171e1eb43838e4115cd0e067368ae31049077e46a887b1cda20143f0885115ce06641c081df06fd07de53683a70ef618ec4f789b312e21a7c2ba9157229e247c48c84e10e0e235c2248a8f0bf21424573885d11460b8416f84930fbe3a942238830833f3d7c8d182e7033e2c2c7b5912b1206128c32a82691e360e7c0aa8e64833f42ec1308af712360e7c481858d1d41009635b869f03ee00940cf8a250c321b5c37186e71a322ad4595877b147a0d74453c76d12122dd41134619833e1adc0fb8025113e18642e2901d1c8e3abc74846198d6e067c5128aaf134e278c01285270d3e2ad47cd877b1546229c51e835d0eda2424483891316ea2e745af87f51a2218646418bc30f5e1c1c1f48ae7044e0edc78a8817117a16bc36e81ff058e2624184893f187519fe805867e8c331adc34f819f144a229c51e835d0eda244c3fa890716be24245ba8b9303ee00947cd80af14ce2a8c55a877b134e278c4b2889f16d2089c78a83e70c3216bc3f98242914f067c35b80251f3611f456e8ce68857097c879419f83ee009428d819f0b8a1b8c23e8542833f07dc012889f0d3e067c45386d70dce1cf439f8d1920162724595842b144e2af451f835d13b110ae35b8b2b0d3e18ec2158ba11626) (ReplayFast.packedGroup 6 0x1fb408b8e6a982f145460b4fff8c8e324a7aec20f1eb92eae5d58f31169503461ef80d09b630a243a94d4f9a9e259c3694bab9e6236c45d58ed89b633ffc6d8503386de329a80ecb690f8530561b5877281a30e9c16980d086970b641a58c14a0372984804c56314013ffe7988b729fdf0b6476a8ccc9fc7217c13c40d186ae0344152c2a504f103b605c817701d93f86166874c9b6302bc6d84c13803e148c609859c9b7318ec6dc4b178fa2421c58b8ade9fbf157c5524db985a636e27e2c20306aa00ca47ec8fd14253b3e5418ecf15253e86043808b011226b25a6c04316993e16144828b062d3d263b180b69aab35545534e99802e3a62798c6bb002938c662483249c3f078c02240b786d6183c17291270ed2074c32980b69a57247c68146fda1ae297a2e4c6fd0b91339e2ca8fef0b39328e37f820d0cf1304e27684a896d3023c8964b5d87fe1f0a14cc415082e0a640c68b5c823b12d408e4b2b947a18ec51f49f98e4a34aa05fc0bf1946167425f859693eb171c8058ee11c3e0a0c3674953960a0a141ea48fd9502158c5484217842e2aea00ac6b70029230e1fe80871073148c67347b98dee2f140a791828e8b191c85b4633834605d48914591897e16720cfca5f0b22362c52540bb8efe462a012cb170df63d1200ac0bb002a00940cf8cbf158218cc39e8cc68c67099c38e83fb1e3627d4368438d997e1c741fd8b69071a186617a8dfe833f00940ed8015004a02ec1fd83fd218a067c7e343898946254a0cfc025002a02ec1fd83fd218a1cf456090b70ec6128c0cf88c28177005401280bb0c320e247188cbe8c33005401280bb0f8e186465f87b915820adc806858918f11866012838995821f1c47e40bb802a009405d85ff0f9e23f456040bb81762b3a10bcccd14b102ee00a8a6d004a2b04387821711fa1ef400a8025197e2aec1ff8a59017621bc3a240bb802a146c5638abb156618ec46a8b75017627e43f64217804a0054560851b15762acc31d869f0e7a11f430c88df0712182465f80eb113e085c7ef8b2b0c66304c04485891fc1085e39e860901d611f438783d1042e3f1449e8838871300941c481da8e8b33345154389802a2b0439e80250c3221bc23e87450e1e29b455d8f3120160e2442b890314563f8c6668a5908020ffc8624f31927a406c798461994da2b1c5ba87ed0b3e1862798cf311801309e1768f4896b30d744c64015802a309c0128b590bfe46727a4c3f920663ffa785c0fb1d493a6600c801b11e5005600a90c89cc30fe40ed4dff8b163e82613c0250f9e2d6600a91448b1f29041db858e863b1a1418e885c889b11345614403811e024438d84030f8126b6891801b184d1cfe1ff87bc8c331cf423e91848bd7005c00d8c5c802b00543738d190e7e1cf40128619135a17fc2f549ad959e005468c8619029e009438786e70dc61b5c4d6869f0a36171c33f8aeb0b3618241c684a512523e443f3801906b223cc4ec8e6092530fec57980888c33005439e80250c3217fc4944619959e186400a8d19004a1cf437186d7135a1a7c28d8aeb1bfe18245d0890916ea2d647b98e731f263e425acca6714d218ec5ac4dff8a36165c0a590828c33005437390cb1a31151600b8dff0fce3a6473040159e1618645ff8015004a26b478586192012407449e860901d6181c23e90e101d6085c49e851b01123d242a28f849e930f443878f490f79407630480eb0e1e17147e25009804a186447ec70f0f75186601287c7135a23f41e88f0b08fa1c3c30c86070c1203ac10b8fc5127a438441cc89f0a36022441c806d0a8b037c2a2483984b620e27e2c6090c0e402c2c489851826194c87046199e16227c47e851b08fa009438786191ed6165c798c23b22063cc230cc02503b63c2c80580250f8e26b447e83d10e1e215c10b883904b6167c34f8ba1120e21b44848b751b261f3c1ec83891f8a3f8c00b84011ce61864096c56502593f8e28d847d0946167405c854891fb00943e380159e16146c4d680250d3e2e846c98fe31212402c1158b9d071a24f430480eb11fa23cc475890d076e005249ec653094a24f2655c76302ae32ac48d4015802a257a7f1c0250e1e215c1308af70d9e1b4425189f507b20fec1fc83fd002e1ce24facca103b526b6785851b135a34642e389f49fbf019c8ba4b2b965601b24d6cf0b08fa352456e89ac9f8b3f144864f859f0a01b27eec7ed14c13f163f688d09e173c2c5674f9b87fa436400d8017122d3e1624e8fe29f031fb45324f198f6e3f7c2ce4f0b804a1f3c757c70f0bfe1eea756c0e51c993aae0c781c49d47055c0454db78f0636da2e4c5c90f393a462f48fe49d1b12748234e65946a39062b08a369c5b1bbc3d145718ae2283a4a9c9530cfd28365068569151507ce13481f298372a942b28a8a8d5705f40bf8312804b009435b8ac9183628bc55b8abf0c761a7c1b1876d1212235405d86ab1c81306e35b8025145e2b2c55b8abf0c762b247168e0b06c6247c48488d5173a02ec7328aad21ba146c2b88a1515ba291c1db820306020c243ac80cb1836301a732cd492011172e37285ca91bb086c46e4e41804a402242dc46510b538ce68c80ea9c5b1adc0128ab71592385e5c98e0a9bf70bcc1cf4b638cce2d8c64c4da9856e0e6a65ac2911eb52ffe2e28bff18f21e745cd8cb502f2))) (q (ReplayFast.packedGroup 6 0x3246b181de8203036408080c89b571c4c1338fcc99df3f9452d40ff9eee03fc044808721a53396439801921b236aa64cc957042a0a3c48d422b893a3d7a04dc1570a460b9c11588390b3a0e1c24e809a969b0d9c7bb80451699230e30488c298d71bd467748c991923b62607c2e718d6055c6b18915061603224fcc06704222d02464d033012517261738f5f1ec20c4c10880e300d9164e323836b06ce3ddc35a8f5d21b50a6e32386e922f607de33c847d0ce9024e5d5809303ee164c2e48a8d0c8e21cc14d83fd1cc6181c4fc84a30e4a1eec37688c8853721cc14d8dab1cc5164e0fb8a73146e2a1c0498a930b2620ec5488f15076e247c433856d140a2a3432386b50dc219d40fa809f193229322c9d0bf012507de0fb8fdf01262eac2c990bf1f2e1c0c35a8ce5154e1b843a286751e361b343678d8905060554895908d0a460bd48968d1d036644a257cc0c100363e7479a8f59181d232659f86d5221e3c622c9ce43125a247c0fb80931f2e28ec5d58af90b262ab42e48aab1f36089a2c9c9df134625845d58af911921eac3d688c70bc60f641f283e714a22b9c17690bf155620e478a8d391f06167c25c86d70fc209c48838aa7120a2f4c75085930ce14516762826c9fcb2b2c8558fe4a273027c52e504388ca463a7cdc6d7154e191c43989f912523622721c1f72086365c7214f978abe07da79ec6b51afd390e049887103ee142476c855f12c2268c4ef8aad217e2aac01a809f14a100d61688341006a3f8a6eec609127f0ff43df41f7812607dc5d545c98f8a390c2e4904683ef28d453b90bf150202c4541877b0bd224fc48f892d1e2a34e459a859f0dae292c53e893d0c8e44fc1b381f6927f42fc54083b70d6a219c49f870314fa191c37087451e3619d436686cf218207d48958c990a46318c525493f94ee02c454190bf15021dec1db8c21125624cc5ba87f51e2a34e468885af143a3d3452589d312aa196415082c7013e24fc50140b1852a1f2c7e380b1218218243df4dcb8fea106a494c3fd1b5521ce49482f502ae21ca6d5c1550ce2023430488c317cf12942c349298e4e099c49486530227129436a40b187f63e6a049cbab012600963e880251e79024e6d58de91b2e378c3bd809312b2275c4cd883b016229ca049cd971bc644e404940ff89461c447bb8b3f0115024e6cb8de30ef6024c5d58a7b14ee29e431d8a7d0226128c38882ed167e3ddc0458c7102ae167c6998c07073624641ec8be6812736ac5d58d9701fe43fc30881af036606d42f180931bd136ce17a8d1d1d8a3e64064497d85da3e5c19e40939bc61dec049883b14e62a1c603891916be15b45ef8a05149a0bb48ae409392fa36cc7ef85090c763774338855f12c2268c4ef8fe3012629424beca7b14f218ec6ef86710226024e176809282270edc53b899713a62554525912705a22cd41f28fe3022616c449685130a2a219c6e540ff9b5637a46cb8de30ef625f48a2895913ae266c41d80b195162a1c5448c070c76247c48c887116be15b450280b11bae2932058c77b05a20f941a08fe31a160c843d68b8f016203fa8a2c97d1b2e378c89ccdb31fbe142431d855f12c2268c4ef8fe32272294289fc7af0f560f643818af2a273158c6eb8a089fc71dec16883e506823f8a4becd971bc61dec5d58a7314f629dc53c863b14fa25f41768f77227224ac5ba8227180e1b5c2cf8b0b03ee03ac13483f7229944e63bd8bb118420f64381883915e6245a7bbc6531eed25f65398a770bd21dec525912705a22cd41f2859f125a25f45858f6b10be1b5c0fb850701d60bcc896497d8ef625f411350d3a1a64302896c08d02aa165c2ce84bf1a6632c42f0839f030a077c89584a9004209b2895c4a504d2021a893ca7314ee2a045258a83166a2fac78a51238efe1e0c5654d7f8c8e35fa879d0c315013ffe7ff80b6a1d70dac5f250e787fe432a01ac0351dd140267be9008a1cb25ec51750e18abe362286bc92b1ab1434e6c490cf8abe398a860c01700364302865c7cb0e3a1ef2861c55f1555430600c89169b970d0464c830303fa372a85fc7d1174942e63ea8938a0f71f3c38790778a0a1d22814c35514552eae5d58ace98c30de463049d986aa27620aec01d02b92c7e3c08b1e9c231f4c7084fad8c2a01f2627c1b520f51bc63788c4e9e5b194c7964adf8faa421c66c8ade8d3b1c7c3e687bb0bfe193430187bd036a278434e89f1056e1b54849822589823f6207dc32101f603e41124f258f023eb23efc77b0fbd35961ab907683bf055c0ef4035807a00d24ecc6a713b133ae7928cea933335944cc415da0520572858c659217124561738914a0f7023483d4b0f8d862c3a802c06b2009270635089c09d870b9c76149f58c8e27d2110c6a30441031603580c4a12315048b24c9b836a326a796c7631e59423e17990e696df1e045b74fed80423fb2808c6b120213ab62e38eac9b03019c6c049298e4e24a20a9c2d302a52f3e3bf8bcea043147c8104c2d8ca230b27e7c6451f9d279628f89e49fcf146c7f3457786ba15da6b6c6551ad941461bc90509947192c651505385d2414a7ebc0911fad420e3d390d29e9f068c7a74e138866384a02dc29300b541ce04b8099083941363748e3e8f630f9c38387b08e8b1b843a2504581520a8a821c55f147539ae80d8a5e822f) (q (ReplayFast.packedGroup 6 0x2f441fd88731af61f14699869d9ef63b62262c65105e6006486c872b217d10de01283290c0e3ea421b8645008a2ce485b8c911bcd10de01283290c0e3ea4262801b008a011c0208436898b1cac044849588da34f2194c2af004a3ea423884950d660ca224acfa9004a11c400e852302ae2c2c00b859d0e52128c24a87f7220111c61fd8fd486530ca400c8fa90ca200943948ba6865300947d48d53008a0ca44f88fd500350ca639484710d290abe0128fa90d3a1f342ff8f1d17520fec7ef40259f521314157864f0ca219340128155036a2f1a012cdb31ade00947d486af055e1934328864f0eca131430890ff19ba139c279815721be380465882cd0652016c3a6508d846a1a6a6b7cdb31f5235bc1574d338c3634cc8c04db388263ea26b7cd5302ae19343288765098a43fc6334d3190e208aa633c40b1c012f1e046808705ea380223bc4f9003111363bd8c670f550abe26285e31f521abc012906d055e0bcc27c80190c0205540da81b31a3a19c485f8bfb07461c0c56290b3089a33ba157cfa9098a1abc836802516723244157870d1c0a1784846814f08ee36cc236804493930f9452d447793e235bc80942af9f521abc59c8c91004a1314157808d0c0205546d9804508ee10e46f78cb11a6609b478844779f5213141578c4f004a1abc59c8c910c0242cc2f186950d321c0c10d8ac519de24b4495887116ea27240f58a7d08ee2a9a0f5c1eb14890abe357906d13e20abc0228017197a2f1a157c6af20da006c3088719055e1f5c6988750a0db13bc27986949fdb1acc4f84db3836606d46d94e01a28a0e826f3c4311bd535be39182670daa2f1c2528046855f0acc15786969a63188c3b84cbd856a0ae434b4927947a2a24529892714152b4e5498a4714ba249c50a44c59f521abc5a584c48bc3098437386ce898b3ea401284c50ec619443268d5302ae2c2c2c8859d1962024424a85e08b23055c2c88b0a889b24ac5ba844d1bd113162628e00907734cc65e861b80d234c2262cd6f05e600947d486af098a0f6407f870d04d235b487086970d9e053c8bf821b0dae0e7c1d18de3107641b4628833f1bce1dec3c58f59123e249443887f50c363fb4528483b907643cc3bd878d1eb22b4c48f88710bd23fb67868a3a9adf3ea43578b391ade1c5c81286950b3a11c47514d6f804a13147d486af13e20fdc0aa8d6f0b3a0bd404384391fd9440665885e18bc209b40c3891aa1c3128c3908b3e9ec713b42748c2c990309741cf45918b2232024e4ca5b15a627226b7cc9122592ce62908523008927c685b89e116721a5a262c02510723ea43578d53098a023c0488717174d131601288391f521abc26282f309f242fc00c870d02aa3b141cd83a103d227c40348187197927c61eb808517ca0dbc0e7c10b039e06da262c02510723ea435789f1008a14846b78f630872161c2ce8719029e1a5c2f082af099a13143a64045808a011c34c4d6f8b2a165c0aa90b71a1710e402349f19072342c6b7870d1a3227c44ca814f22022daa7b1c02519623ea435786990d2a011438c8f630a4209b40aa8c911a660e7286dca3d05a2294a6b7c8391a163bdc00d8019008e35ba836d127146935be8368d6ea1a711b47f650bf8d2e08c40f4914d202542de34c8f630d29409627684e90d293f963e68b969fbf43648854fcd89d2120a7e3c2f322fa0e641d0828b22213ea65d680929f370f947ac4f9797a2246c17980889b430b446d04f8f8c92192c0444bc785ea2f1a7acc77b0f5e2fac6814f49867a2d541d048e18ef6238278cc2cd05020a2c1cc4ee1850e04041cf4e818c8e098477086d29c8736a433984c100d9377e3bd8bec9b57064c20b4da98cee0a443394d6385a20d040584d0b97ce055441c8671010d2f9e046808f17cd32ae4b689af13d61ffa629c965134e278c3ff4c3f98923542606c64b187d2f466d4839e97572af45228a2d18a6296a5a6c7530e920acc166444d889a1e3a58bc2f31d0111de2d584769393296c464cc0714611d1650d8a6700be29222e5c26d0739164e2ce8fa90b2d11560f6833c886f122421b8f8e861b0d041a48a1684570d0460641df87ea0fdc060833882030a4c1eb40b78086011419c40b19baa1e3a04dc4a3221e166a049cbab0162024c14a87cb1f8e3774731409381622a340588a93150e2a2c539899b13ae25640498b1710762a443bd809b151218ec05b8a4d143e1a8c1c0805f069227243828707020224ac4988b75119e3e0c12187e108c104061f2877b1a162f7c57382430fc224940e083bb111502de5d580ff05ce3d245a6409b81622eac0498b1705ce191c2c986b50e8a3cf437080ff1b5627e433a8e6302aa02dc01185230136040418681de816f11545e891a28163377c5d5809301fe02dc43980b10f962fa47e3860921c103fe173865504d236ac7e68711003205541cf85cb1ebd02de0498bab05ce358c07f822b21fe2eac04982e71192358c3b180b701fe32ac812822b02ae102c00b90df1d8a0e6c273805b059a1aec3a64cab82ae1d8c1738e428457055c3b18cab04561672677c7ab0ef633ba6b1c09317560b9c5a68f1905ce36ac6b14f199756024c17380fe9ac7148c0ab8d631c87040476c4d6382ae102c00b90df0736016c85b409b82ae148c173808f0202077c187891b1a3a026a0efc1570a46) (ReplayFast.packedGroup 6 0x39cc48d891f10e22e4c12b8259a03e1db212bcc1314d908c611780bf021e171c80585c302b2113c2a0820d203a08bc05f810f0b8e402c2e18159089e15041068d970582146c11881370f8508c628d844f1baa164c2a085c32016171c0e68c9d135a04bc80182cb08fe1d32106cd9705ce3d7c57c83c91af64514189820b02ae07341ba8041008604ba0acd111017d043e6cb851b22a202fe05f845d045e2ffc6cb851b021e056438a82650b2a167c12b415998ba02fc0ac85c70b3e043c8488459089e11741178d9705822ffc28d87c3026e073410683ff226226b423c847f213213d412b858d202e22a419989e4841b146c5b48dd504b1056605f810f21223932087c0bf089e08bc28d810f04ca1c7438d859d0b22451a087c0bf08b2365c11782c1209205642e3900b0a82120423e904917fe146c844810f05ea3b842714159845e412405f845d088a365c5ff82c10a3616542cb8b0b196e127c0aa814f2112268412c80cb15822b5480f876d121223545ce90b1160502fe62e91850b86402c2e3820d045e365c160851b017e2f147ef8da90e4619247d040bfa30a167c1068d9717fe02fc38a8256817f46142e185c70b3e083405f822f1b2e0b045ff851b02b235bc12b41598a3626b40ac87231f45083611782311b2e0b0428d87b9230a202c33d8bbb2016170c141828f041a1d943248af909c60e641ec8738846308bc6cb82c10a36161c118815507fa12042ce87bf09d21cec24145878b22055c0ac859c846308bc6cb82c1017e08c48058af917fe146c2c384fb090611bc56090b5203e163a2c3c01b218a161c2c9448187fa1f0a118c51b0b2a165c58581551a6a056400c84a9008e1f342808d4082b313ec7e640bf9b2e08bc28d8091011a1c748c285c704622d740ac801f017e164c881847d934209660e6847a82b308c48c285c30b8e0234048822f1b2e0b0428d8fa3095211047218d9705821c7404891850b860234117851b04623e8c25485c702b213a469e859f17fe095e2c58ac0846308bc38e83fb0f8508be6cb89a1045e08c41758d9717fe095c22e86070c12005c28d8c6f0b3e0964803833f213e2b0485a8999123e2e4c23e423184622ffc117801d0c0e182400b801f0c32095c2cf845d1b2e120259cd09f0d42306a240c4811456290c5368ab31f8a2b1a240cd93213e3c74484847d9d36443c6b942c18d620052118c6070c1208bc00b82570462120212bc22f1b2e146c8ab4231803e2ffc0ab8c7105ea0fec1cd861b095108be30486071ed20b0422c844f046218243038d970e3a0224174912d21222ce42e3900b0596095c801822f08fa1d347728d3f08fe447a59cc6070c1211642278089225a1206704848086f72f1464642c1a22208c212cc3fb225508c630486071ed208c42278d970e3a022412c85c7201615041658257045e3b941bd89a0845f0ffc11782c084b3365c12c89a091ff0ffc11782ef067909661189085089e0224704825909010dee69f847a84b31c74304860717fe365c1fd8fd5029e098c08083d71dca3f1c23e82cb045e1d341b9847f06f508c6304860711fe146c11886b71f1e3f6a118c51b230a16246cb85c717fe3b9412c8ac10462167c2c5d01f17423c74484447b86e604c2118d101046109668c2900b059616242c5871d1b2e146c1fd8b3904b237fc8948d3f073a0b043b2910d0886016c10d801508c61d3423d9075026a0cfc5588ac119a62ae2581d0db160530164e38c05138508c68858847046202224c2c6090c0e195400c87271309400e02d9002a2af1c8c4d0514f871224a400b5113a2262b54521514d8d5a19146d444e989d210e42c94b6596ca1db28a2c3fd02aa3b1262ecd971341161e2c681550b0e317259cc3f9167144b67af8fd4a2570b9c6ff51298b16402c6938618a24f24245d051119b2e464a887c56514454436880910b88da110a883cd970a364542880c64f0ca20222879c977145543a67b585950b2e12740a58d19047543863238da887131c942518b3f0711437e36882810e9942fe1b483369827085c5154af987f22be248dc59f1331138e0ab859118261674271874d05020a2c48d4af986360bb48248ec50e3a1c6c0aa8af89fbf192c10686749fab0bcc00c826321b20e6247fc01911fd004600887a09f3f2ad45228c2f14593d2639e86ce9adf023c6b7466f8cde11f278ecb9d16ea26648748ab497ff1f1c5ff4ea39996294230cc3fb0c32022247fc83b11fd127e8128651093d2c0e55a90f71605379e23684829bbb42142a14dd599ce12a42c980691f3d36ce0708d529af70b9c1e483c105060e7a6b7c7c3035a164c2ce84391a79358e3e58dc89a671c5459b49819302354a137c26f221922a67d18d351ec622a2658c1f103da3d2259cc2ed1bfd230e1aa89fa9077181c304801a90730edc6b141f9876e07e416883411ba90e2628d83888fef283c2b38a8c8713181c39284a3071216743298ea28f9b005c00d80408e53191c7ed472381b615222e5c567149913165308567140110de8af8a6886530edc18042af8e461b520e7cfa9004a0abc047860907fa05546ee8dc11e3a1f1441c832905e60e6c1d0883b03d20f0c0428f7b039d0ca60aa83fd0c12023404788c31c0214841738597107632c42e542af9f521acc01283290c0e0abc7d484c5086e007c17a8157002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72e31686350302072a10fc7fd1d3a0f8416882db064a087c1034b7996f21db257cc05b030e194c33c84c908663b0403649ff8a3a115c2a5899580b619e23fbc9db017e27da24ac77d09291bd62f485e5092b297405f8a4e822f3afc695402388261abc011811716e62ab208bc023022e33245494117804631441b786af0ace2dcc50a402398a226e420980450d3a125437a87a706de0dac19f8ded0bce17a45428a05022e29841738c91213a1934327802318260f0460746f5892a31441b5836f0dea172e2e589fe8deb1e9c628836b092a1e1c34e877b06de0cfc4dc86af1f7a1e3c1d18995125a21c43fb864d0e1a1a5c10d8af90c4e1bd257ccba318a23d541b78413008a1abc57c82e7003a038428f8c130a92151c4a184c91673019c2ee4af985ce354c34b8af908da387c18b80e916721fda4cac7af0f5635448b483d90e060b9c3268af31a8a26f44ca4c1b8ace283a609cc9918bd2ffe2f38fae971b08cc34b4b5d9596179c54f4b499aa62ce6702870d1ada342c6b549b98d5e2f2c4dc4b259af22b2a581ca871522168c54249b98d5e2dcc6148c5106de12548b0859f0d3a12542d189b895f31a5439dc73b091526e624a8c5106de1abc2098aeb0a36151c2a18af901c227944dc8cdd223a42424f2c64f13c92be628d834e95d72a142b38a06892b1abc24a4ad58b462a840ac8f5893eb29445568f9b155527962188f0693731abc702864d0c1e323c023469d88261a724d8c6d71a0526b67b38a5a930b0e7c1cc81ad04e51c8e4c2872314e5189e71c90510c4d1bd66c58ccf0649155e2d28a7c82b30f94527404597461f5c022820f1c3a1bd437086f30dae1abc7ae836f06d60cfc3228b4105d21f2c39890b31f9e086c6968ed901d219ec2a38317079237b41d18d51125a24ac499887116ea1fd40968d0302b101163578bcb008a1abc2ab49858e4633c22abc46d0aad241657f806c808b1abc02287708aaf1914782848082b3284c516855714dd01163eb86af0c8a01144de8158892b261424a8904930b1dc43eb89ac920b1dc43eb8c290eee2f2c5b9836f067e3b644d6898515563ac45288a09150e03d455683e50d2e086c1928871125a2f7c6f68c8f0ed20ba448249ad8e1a2a9a4c2c64d154d24a67628f99073500462e7801092372f7c1f28d311259240652885e7149d22a65e8840a90fb322431387ac90e728ec52883e50455215e1798c8090872a845ec8ec89077084403648238a9212343b1851f0e763c8421d47cd88ba2b5c2a68763019619dc0fa83088f730444767474391ae403c222856510ca150a2d0c937153e2aac2d08a80854b0edc152473980b63252395c4590a99184681284a8890f11b4228848688871d943b384428c1b183405f86108e47142c2848a848def1e7426386368cf703a422e88cb15fe083c28e851f120118ce1668619855a0ac41cc46098ace28522ffc2e706263d84074829100d916466a88beb223115161db83e51e2a09e4492886710e21fd41808f3f1dd10c861ab83e5164a06464388278831f06440c783208a1f02fc86e410f84062ac205fc10f0a8a02fc2ff850e8a8b15142c88eaf021d181e37389b10e9517ae10886748b231f3c087458f8e4e2d720c6c18d02c221f22c5c3f90f7d162645c8843063d161e39587ba8a8b2b0454680bf217905668198ed8821f02fc08781590a1f34cc7d444e99a5a456a06acdbf01a9138e0aa8592893f1bdc3a644818c8a1aa434a447f83d208da23ec2610da111ee31c88b888ab19444bf438d850609b21c4c2e5020a42fa199c56113350b061d38b4884b729941ed8a5084771a84558415982b2181c3048d89017e181c30490cf218105660ac810f0476432a12bc03b104508ee05f8fa90c9a18243038fec84632874117c3a510d505666aa80bf14f904b67518a64821f2b3c05fc0bf0bfe1f3c8ce40bf845e402c05f870f0b8e346442b85fb021e227c28d812d02b2021c11d82eb01c203240d887c2825b08bc80580bf0e1e171c68c88570bf604b40878d97058208c40ac80870f86069c2008fa51342036c23d4159817e365c160812d045e1c3c80585c71a32056427d84a321bd08c63878bff1b2e0e244949013212a1f0a117c51b017e2bac6cb812d021e1c3c87481598bd64312096c10f1b2e0b0405f889f0e1e2ffc28d808d10e62d740ac82310b3e171c8058d19045e17ec6c0825b059603ac3b286470b1a02243e183d9222e0384064810d200e39cc19f812d14da143c609412d84ae24244838b7510da04b47c0425796721db2118c51b021e165c05f8873011a446a0acc08d0122370432689f0821f18243038d97021e32fc41d8cd0821f02fc1189107017e043c0ac8231a01616246c0410f821e113c6cb86090c0e334465f422f9a3226e2106c743055a1b3a0acc10f089e182405f8d97134240847568e330111043e30486071b2e02fc3878bff021e4614805898513ea16242fd8d81197e15147c8410f8c0e365c05f8bff071a21cc672914f107626a205fc0bf045e365c160851b021e171c80585c302b211742278541041a08c41728c9320063e1412b871504ca1c6c32b8ce721a2115212bc51b16ba1f0c3a6813709f626b2118cd97134208bc05f810f0b8e402c2e18159089e15041068d9717fe117428d82310e2a099438e871b0b3a339c3198b8d067e) (ReplayFast.packedGroup 6 0x1c4c388801703d61d0c0d381b5035a1cc439786bf0e061b5c1ec877b0f2610141cf876705ce16741b987730f5a2fb4496892b0b3e2e4c5ba81891a9a1e342d08d8721ee039435090e286e71dc41b9484385b23b546c54793835a1c0c36b877b07b210141cf82e70f5a27d451f474387b21b5c381872f0e620fdc3a1879310862afc4758ab68f270fdc6a387030dae0f6453887930f5a28cc4fac92b12f72dd469c48eb87ee0f6436b87030e5e1cc43a1884311d630545648f731c2e247a475d0e5148d210e1fb8d470e061b5c1ec8fb50f591e4e1fb8d47034e06d40d687030dae0f645f6859f031243546a680e9126d1d0e5658ab5157a29bc8418729182a29144bd8a2c8e532b2c56387ad125a2e4c0408a2c83d7069c0da87310e5e1c0c36b83d90746016c86a8d4d17b207ac1fb83d1182a1e4c3c68acb158e2aac55a8abd0f5a2d7449687430e511e4e48c8b5f0f5a36d20f5c3a303d60f0c20241eb87b236344fa81eb15aa23843c988eb156e291c55f8a5d123e18ec168884283d707ac52d4c818ec631c636784ed0da5130636786d50982129a61ccda117bd30a63dd87bd198e06d400b4bd78ec63d7c1858547175713242a4462587ea18925b5c39f073206b42054b5787fa0fec00b4b498b8e3ea206fc0df010d2c2e7b58b0b010d2cee55f8a5d145e333453849dd8a422daa4d4c2691bf50fb638383ed0f59258e236844f0905252e67d8ac6922f0694317490d81d217442a349038a3e1474043820f1cb923de1488214909319342608fd9109123ce2f38a7691d72a4c2268a908a47148c2908086917f1d9c2a1488197b224244838b7516be1e2c80a8a9090931af434a414b8296166a3fcca7f0b4a2a7238cc7190e2e005a3f3c46f1acd1dbe57387eb0fc223dc28687088e77193474a47298b42113487d4641958e1134564462994c20b6452646098d6e3f6a29ec50b1dd9004e0fe800900260c040b78dbc89d3223448c42ab8f560aac3d7445f802e180c7ca43d38d72329c22e8ba51eaa12343148ad70a9a1d8c61c43518f7a2b2219dc401002d0c863d085d51a2d0c7e3b78a2083b31b44582874f088213f425341cd96d21ef427987be8337336c29e8e36830b0244205408b8c122ab2044c091094d00963e883c50f42022c04480bf0b8a0092045c3c50f3e1e84266819b05ce00740458d1700da3b0c05c90048117019c4a54089878a1e7c3d084cd03360b9c4b1828719b601b4274818503ca250a043c08b0112021c00b419b85ce0f143cf87a115fa2dfc37f817b1a5a083c48a41338eba0b5416b87e31be2203438386828183241c436822306a2243c47186a50d061d74191831f033619043438643170203d407c8ea50fb61fe40ec40b783fa145c45c40478b0612cc3c5404186b209e201bc2d10641006642e8919180d005e7ce801b0032030400b845f0e523c3c01b8dc306da02dc19d87cb05da102201bc45f006e365c8334037802e006400d845f0e76398c79a87291e1e011c020813306de1f9c69280371b121aec244844508ba23cc1e9845f0036006400b890d109230a45eb40379e6a117c09987291e1e0dbc3f382d11a4a0cfc1f280170032006c39d88bf110200dc3eb8ba317ae41c4111831f10e209e448681358b9e31e2099cf350e523c3c39d801b0032005c0208f9d026a04cc475817d121a07343ea85cf18f241c2394c0170032006c22f8e63008e01042b3872891d71cec00d8019002e22fc0208881006e3e7409980e701961f9c468c3e506820b44152473b88be006400d8017008e010448b8e630abe1ca66c4856b8d763b3222fd0c50032006c00b845f218a1ca447590c50036006400b80151352006400d8017008e01042b584858a0a12122b5c56b1e1e15a4731456b888a27745eb801b0032005c0208f9d0e76240c29f812f02661adc22c81c91e9e0cfc4798d2500da15ac00d8019002e242448388d510da397c10187e706d235ec79a8ccd11a11cee222873b0032006c00b80411f3a167c2e785411f2204cc692877d067e398c28886b711e61db45bc863b12120e8c1db88d511721f9c72f82cf1675240e222801b0032005c63787e70d6e23cc692835d0406397c596890f0ad523ae86280190036005c0238041091614144d4473b8032006c00b89030e762f5c47986a311d5240e00c801b002e011c34f8041091614146c4848908ba433c48b473b8d3e006400d8017008e0104060869b0e52240c39d87708ad71db434f80190036005c02380410d423a64244848b08ba141448b856b1b111ca600c801b002e011c02089a90a0a1ac4245454f80ce09847f841eb95560c6c8b08a910c2a296c6f490b5158e317c63880cb01ca036c2a78a5b148a0b441a08acb07ca28b40f5886317561aec438892d202a2f8c28d90b3060a1ca473a454f95961acc5a4854f14892d268598b49210507ae5658a5b16be21b45f18e9103d62eac859870304361acc5ab4c7194b62a4430a8acb22c237a485a8ac718be29141f28c710a92146c5ec9015125a21c45d586b30a9d31c652d86151596317c522844508ba42b405786b314de153c5ec8c711c99153e16883410bd20f945f1891b125a24ac2a788711cce1622638cbd92166402c326870d0bc1317e1b78be48bbf061c2ef4c5d950616ac5654c139fea360a607c04d09190f86765808f1b0a)) (q (ReplayFast.packedGroup 6 0x146c2aa89b91466167c4a889cf132634bc2a345918aaa1abc2b18a5f16a6167c53287d114de168c531851b0b2229aa5a9ccb30aa916461b38f6b094a41b46f7860c8427078c10945639b5e15542b18f7b2035158e2aa86b314ca312c5378a610ba640242d28a63017e29c4519855512a2273c4c98a490c4e30cc1a088d1032209e4296821b10be18e434b87030f5a3d3450d45558aaa2d4c7d48a6314be1f446e18a6f0b4a158c04f8d9714e240cc2c845639402158c5a9c55514d61b843238b078d722eea3ffc6b516951e865e0883903ea2d4a3bcc649010d15566cb85548e731e8439c83cc8aab299c50d87ff14c215544968b0714ca1f5c3bc87ff14c21f444b58a710c4e35444a78dbe8aab29a452482230d461f444b58c45176a15442aa4b078ffe29245308a670fa225ac5348a710bd2286c3518223160e31145da85558aaa3752583ca710ffe29842f487d112d6459a3ffca1b14c229c45348b970fae29942f487d114de299c35183810ffe298c8758dd88fff29a43bc8a7114c22e5c3eb8a650fa225ac537851b0ffe3cc45e547ff94ce0e043518951139e264c5198fa7224232541aa86d90ffe219c79d8b0706111ffe2f4891f125a34444638cdf05561ffa6ecca6f14ca168c533896b139e264c5198fa7224244d464a83551782247c48c86d90ebe0b5c16a88671e76223457883089bab29a4524822314e2189c6a883491c6113162628a648ef339ac53087791b8f375c524477994d2299c52f8fa914c6365c53885ef1b1e142c31d8c3914660dbc2af86bb14ca1f5c3bc4cb38c9a29aa64accb3044d14be0fe852f1d4d174e4b585d30aef15dc64a496b94de353405f89b48ba7174c53885d58f9207622e9c7d50dc625ac6c7456394be158c53041d9817e1b8c3878c790baa33642e981d906411386270829f1011370e35d8a6116e617bc5384dc1819603226dfca630bc646726d0c7071b4136f628689c10ffd337e1f48cde9b430f9c3d64d9998e635a405f8a708aef02fc882430586ba15dc18283091dde1d7413f8c2e9b170d743538e150cce37e413f8f169a8f0b5c06783048a5f1d5c3ad875f0a5d33be3e4845f88be3e4c30287be8087010c0a380c898fb1f143de4c4184662f1e0ad876895e300a457842c18efe0b022c8cd470b2106461a0819093cb1e9c677411f81c2047a1f6c02113c90ace3c183ec841b0acc106471f82a22f1a312c5cf2171147e63e82f485e30bb431242ef8e3e31020adc51d05e10386177815a810f0384043414d829a021a0a3c147010d05460a8808681b7036c04340d981b2021a0abc157010d031e0638086817b02f404342f18a3e021a05cc0b9010d056e17880868187030c04340a5814a021a00fc01f02b5007600e815a821300740844d89880227822c7c091011a18342c748d981ca174446c4bd385ea2f4a0bac17f02ea26a24e4c9c915952bd66728a30927f24fc00b410b95ea042a6bcce7113f935be2cf854c88bf3e4c200845e98c30f6c6304d69936a1e2a4dec9bd1a8a021a6aac5ef1fa50d9e1b38e83010d354e0578a489a9b448c6a38a6e9a8319c48328b3e85eb0bcc17a4d3f88a2379a258c5850962124269ac0e7081934ce168863b06861a8c6fa4d3184460d0c3518dc69a5f032c4684c6d869231b20c8c1911e1934b631d894f163e24b416d82dd10e231141928f0b176934961a482d11a492bc62bf857d02c6108c5784d1798922c321e3c7a1078e2c5466d879c8f431e842ec8d169a57154c7ac407b80f201ec3844d2584063482636c3b705a231b25e0cbc10601348613c83b71a4127c60da89f09a170db46284cfb8a36402c2a18547210a116475a4cf19cae19aa673c7190d3533961f28a468deb294437a8a4c97532ea405f87d121652ea63e88cd28b0f1efc5d4858719bb0ff400b4cd39aba2b0a37fd03919b61bfc7a2454585a20d542a248c399a6230c4fe4cd386ae0d8450b4cd1936a44d2667c7250e4e005a0e6c64d1de21c7c65781b50c1a07346b484ef185933260578a1a90870f6c4214cbf8a4e3b62479c8f314e91f4635d87d08dfb1bf454141d9850a0a2c0ec472d811e023439647d18fa21dc264ec3df14c532664a78a3695b32b6451140c98192021a083c0170c1a1c7459b4043820e010a64aca6b0f0a2a6a647ca57154e2e1c54d4c6b9d162a5a4afca3114a6257c50c4c1594ce409c69783a71ec92fb635b8c6a96bb13341488d19178a1c0256ac5ef1ab127d67bf854f09da384a48eca371b3217a405f8a4691d73d442be42eb85d20bac04340dd81ba021a302c6030c091e4e279860c8e870dbc79547378c8e1b846ec46058c0a005a0f7cf9717a207bc17ac2f5010d1cbe27781b3002d1ca63238b1717a637ac17a8457010d1c4e39b87350c6e06a431644058e221c4c00b41a5834e069419e43739c421e2a0c2c08f030907ae3708d190dc60f6438187130d7e1c44386872f0e621af43878017035a06d40f5874306e62ad4202839f0ece16745ec87710e511dce173839e86e71c3c38686e31a321b8435e87130e22005c0f5874306e6101437186e10e261afc386872f0e621c3c3888017035a346435e81eb0e861dcc19f8abf156e1b5c1cf82cf05ce291c1db891d145d1dce55f8ab70c761b5c202839f05ce1dcc5238ac9185e28ba1b9c70f0e1a1b8c68c86e10d7a) (q (ReplayFast.packedGroup 6 0x178c231859504ca120a053c1470ef608ec4838b5f1b4224245ba81df160215ac0538d508ad70fa468445539966096211dc23b19661db2154c68505521a02204c3e91b5510062d18aa687c70da476f43dd986a1e3a1e8cd97158108ee11d814686e3043c8538147234e25b4697418f9fd624e20b5c5a91a1d051e55c810f828e295c0878715158a1c0c03a8ac117520f943d6816b14823d34514416b80ea008c560410f80ea2b043578147021e1ddc0118370821f01d4560816b0fae2a9c0878ac5028e295c357877714520dbc5208f4d166a2a320b5c07517462b02087c07515821abc36b80bf0f962a6c3a4816b154e0dfc195810f1482358c5b8818f141d0dfe3e5858709ce30a20c7c33f028e318452b416b9bf601d60a38a5722862a9c03a8ac50e2a0ce453583db22862a9c3c38075158a1c5419c8a6b074e051c52b82d9017e2a6c669834d02d6221c442887117262dd443d913d13320dfc34f85790b1105ae36b8aa70f9e1e1c05f8cd3153605ac19c8a6b069a25b40ef8c7518ee1f8441a818f0d3e1db4484890716ea21b44cc878913a2105c75580f515190ce63e782c5998e18143dd418f8f9e1b5c3a58749058613f46c18c2914d505ae1a68241077616a489e878f0d3e24943a587f5107901d68a18aa7028e295c1a686d70ef645e403a8241227a1a7c2828dc3141e2a342b08a7d031e1c0c3a682c302d6221c441887116be2f7c4a78553153608ac8c48a40831f0eec69b88e1126605b44454075828e45e403a89330fea063c6e18079228625b40a38a57069a31d40ef8c770fc220d40e2841b058a28a20c7c33903161c644b6814722f2295c1a6807512661fd463a81df18ee1f8441a892d172644f434f887122862a9c36b85050e9a0b0c1f1841b1b061054755818f14d60e8c7bc82cf0436406430c8016867325b40a3917914ae0d3403a89330fea31d40ef8c770fc2215441a892d1726450c5468569038a106c19c82c880eb051c8bc877b03be2e3c03a806f00e2354203ac14722f21dec5c781df00ea354466f8a8c80eb051c8bc8d3714ae450c553896d00ea0aa40c88a41151a15842b4894f14fa283c8c48a9a86733a6c558426f8a222a320efc6d91561051e36b86b1151a37640a3808f01221c5c62587e708de13ec6168d3d0ec61d340ef8ac11c2a1f3c16690a5051209bc4958b750ac215a453e8a0f01b634d42a383dd148109be5628765145209bc20486911b9a29042b48369141d09be166828b05023c641cf83d902ae253c54d41df828e13ec23786b11a1641720a3cdd9151a1ac40a3864f08da34f485b871503be01741378aa7015e0cac17683f7066e0db460d426f8ad6372402641df951a2b042b28aa70d622a3428289632179051e3588339028e1c648468016828f051c0268a0f151a077c520826f1be215ac195810f154d09be3588c2b07ee1c7a0efc05d1582051c6e18a0e828f1ac461580e1028e03641b4897e828f37640ef86b1185603845468787196628a436b8401066e0cf41b6823507a22b0400b919f0a0a071c241848b025615dc48485611d3629f40ad8459019206bc0a386350c5e01b43e7859f04de2b141618c148aef44843c38b751e3a167c3178601035e2a6c0648cc502b629f2200c6b10aee1a4c20090c68d271c644f0869a83bf038434981df066d1a4e3588c2b01c21a4c19e82350e3e005a349c32d07ee339a19cc0e11bb228a435886d71bea385c2828dc915820ce41b48a410aee2fec19e82350d26005c3a682cd05020a2c348815107391a461db8ab110d629aa2bbcdc91582141435886d70d220fdc2bb46918e323f2c00b45778aee29041db8cb31452071c0da862f0b3e2de43538ab08673038470b8dc9158214146ec8cb314521ac436b833706721a4c119869113c236243a689f1038e0fdc56290a5058618bc098859f01b2305489086a716f137263eb836d1b91385e5468d0b1c2b2a9c2b28ac09beb37d45464dfb88262b026f8c5691581376654686b11bb211bc2368df11beb283c2b48ac10826379e6f38a8c8b27073c28d85929be3041423b81029bb33764082804d141e2a343588ecd1bcf159c5534dd98d6230ac38c869b1a7a08d40818017009a375627d848a9b8f15a45074dc38ad22a32087ccb314520eb416983790aee370c54d85a3021e2f026e1c2f70c2a02fc0574dbf815e0caa6d7c7190e99354655886db195534be55886db13d636f455c4cb394520cfc1b18be51581312e35884fb0e912d865b081ab00392d8685181ab003d14965e187050a4904d63ea813493733e3419a48cb87ca01022b1cb61129d15562fa83e90f5d0bee17d878c898b0edc662432b8ac615544a889cf13261abc3e88a6f098a01143ff8a3316e60cac5388a011b8e151450d44c58fa229bc2aa84c5004628ca262c4c51402371c53387d112d629bc2b18c6d143513162aa841306572994195856d14bd0d0e5d1845d10161d0476d432b868613142aa832b06e231421b3c64d06cd0cae46585550466056c535864d0ed20cac62848cb8aaa1abc39d8a6a868715546858a1b098a28cc2b18a4918660d0c3e88a6f12d631b441c912114ce032c5e081f5119513162aa8f7b137213121f1c3e316a706ec20d49b9882615522b1c5550826158a2c8c60f010d158e2c88a4914ca1f4453785a314c602fc538856314be) (ReplayFast.packedGroup 6 0xf7c05d82530cba19640a387f7173a25dc5e781670972135c3d3841905ee0de418f8575128a16dc30a8cc8863f2dd478a8d390dae21ec1ef80bb04a6197432c814713a62f3c32c8b9d0efe0b4c17b8379063e10dc2bc8d9a8fef2dd41d68527198a1fdc7d489d38c9a1cfa3fbcb9d063d19765ba8f1510f60f7c5e781671a7212e416984d708322e7432e8b510541197619f8355194e289220ccb9d16ea1dfc1d682d3012e026457789d30cba27bc3fb83df0832220c5af8c2901960c0c1aa89c28fef27dc3fb8fe5159a277a614c9d71762253c4ef8de113b5308e39b8caa8cbb2e741d682d30cba032c6a5465d86b22dd461489db173a014c027807100e601440378c2318a61dfc1698b470cba30ac45c465d8cba22d2614caef13a62dd43bf83ad0a3638343c74c23984601cc038806f00a6013c0288c290c8e32aa615c51113ad30a657789d315f7117457d4c2386ba270a577cb75169e16ac4ef8aef13de308c3ff89e298472e744bb89c2884f35bc6034425884a109a60dc5a916f1305622788e70a912fae1d38b78960f02fc5838bd7817e0122583cb0715912dc60248a2f06ba2b225b3c0491b692d8e0248ac8964b42ec6da4b078ed602fc5838a830b7636d2583c0bf1ff9259e29191151c12166a26ec6ad002907de32386e103ed112e22584d909ba15f216fc63f05be21720a5c523030e060c0a584a50191236e2dd81550c02300241dc0db0a9120d6010865512e51fbe29181570b363a342c347b98f5614043d6422184421c1c1f38c6888931b643f784488f432f640e78d4c8e832fac7e8467b8b4a17bc7d745019aaa05621a1cd1f14e5022e323904d0dd2353c3398e1308b61144048896712e5012602486b90116291c5b8845d194e19ec7aa8bc5091a330c280883a81171f445658049175a022c3dc8a1522720b4441a408b8fa22b2c35c845d1afe2ea40458a5d05a21e82045cca708ba2e9435c902b0686122424684fb0e8210f45834049975a28bc55b808b148e2f5c55f8b710fa21aec56580491efa0134562912f0d763df452387d115960edc3b883550d46080c41184451cbe3cec46d891f16ce0c043ac878f0b3e1de4592482385da208c2468e7909f624a417883f7002d01261db8ab7157e18ec51786a3040629746918b6310d211145c088e3009234c25ebcbad1bc62b145d687d115961acc0458a47156e28bc39d8bd70a36056c5928bd9046631b452e4bd78d663814236864d175a022c8978bbd85ea1da25c2c2e521a60baa045cc5f15262eb40454b838b121b3a5bfc51d0a8e150c07286ef20452dc65d68de28423039c1084b278e0634f2571c0db0a8d24fe63182ed1a8a056c1348973190224fa507c2850da127fe0d6801c93cf0b9c32a8bd7010e0c5a4ccc2e7137a09a458289a892e71b3c36984ed094d24fe30d888a9237169434bc5ef08990aee1cc898516d60aec34b488b87320fdc1fa801690d701ac2668b4c908702440468612907b1e9c18d8a3f146e28e457a8a171a2e253a41ac7ff0d722dcc41a9033148d20d635c8b73155a1f441a083b7158a3cf439b845d03ea31740198bc10656073c5ec47a18f42167c5c18b248f430edc1a087a08fa71f4c7e744718122023430684708fa741f422e815b03c62fba1a2ca8714a22a5451d834514111dd6043831282530fa40dd906e80231f4c3ba85cf00222ef40948e10868b14441a282d11661068607981a08fdf2b8c639477985da3ddc3bc47899356279c4b48a55228234923bcc51b18c63a0c585815705e2166c77580171936328239fc70d0d9d161e2c38bd10b2e166c27580168b0f055459343bd877a341475d43159cf224a2108c31504222e142a4831308ae0baa18ac3150b0e0c6237bc0d700124112349c7ef039d1a4689f91688c3307d472f4589997a3eec3a645878eca27fc17543cb99b60f2c2ec8cdb16fe08442c383170eca0bac22b86788b0f336c10885d916fe150433c8ca30ef115de302893e8aa71a8c11182211a590f865ec891a850f0a1c1ce43d1818e308a1b8c7bb0e7e1812094d0470a9a04a437b4265923e217c125c511151108ee1118842832719341768c631dee056c75082691ec645fc00b908b17f5051e0188ac1028e283c0ef8193158a2ac44f589af12da0f9411d8a411a4a28a211dc0311582051c62f8a0e83bf1aec7be8a56832700c41e8414780622b040a387d71bcd051e0188ac10222043c6f386bb0a0a01341f040319b86283c8648787021e154c48987f512122dd46598031158a02fc66986d722862a9c28287cf028e29041db8c070b3e18b431b860503721c74053c0a70839051e0188ac522862a9c3e785050dae051c2cf862d0c0a1c7483487bc828f039c3c38031158a450c55387cf0a0a043c2a9890f11c62e044848b75203e32cc51480bf19a6051c85386d716f226641d182e7062e0f8c0fa8a57189a088c381824b014f0b0c3a740318ed6051c08790a70ef608ec484890f120e2dd44718b5f00621a7c00a8525153615544b983708063029c55385050476244c3fa890716be243c47189090ef6051c08790a70dae32cc80f81df0a4a0dc41f481931a6e106c381803083bf043c80f8cb3014e2a9c282823b12261fd448788e312122dd43bd8147214e1b5c1dd8f830f1e29f42cf85a902da2a6c28d841d05861d343818c830d02)))) (q (q (ReplayFast.packedGroup 6 0x22c6fb808513de1a9417b8607121e2e04602865d0faa0e0a32ec579010a27bc32e89df1f5a273c37f86f88cbb3d1c4e78e8913b615e4037807100a201cc0278053011637dc04289ef0d4a38d44eb4607810a27bc037807100a201cc027805301163a3c6fb4579810a27bc1b1806f00e20144039804f00a6022c6fb86a50eda181c04289ef06c627dc2bc89f300de01c40288073009e014c0458df70d4a243c4898b810fea301437983bd1611181e04289ef13ee15e44f987c715be3af437c45eb93de15a44eb4579810a27bc037807100a201cc0278053011637dc352857906c61db22bcc08513de0d8c2bc89c712261fd44878b8113ee01bc038805100e6013c029808b1bee02144f786a50132025404b824f0436088c4e582e520e6106c1d183a707b2273c19a833d17660da45aa457992261fd404289ef06ba09222adc31106d2156a042c0850fa227ca124c3b720e502165ed8579138e022c124907318ea0e8c1d383d9139e0b9c04289cb07ca27dc7f287cb0f7e1ef468e8792810b0b9c60e808503c608e404882b5111509262bc89c700de01c40288073009e014c0458df70132025444388450bd61a7c35189e30c0e2f2c0fa89cb04460922303c06f00e20144039804f00a6308a2f5c845138e01bc038805100e6013c029808b1bee026404a824f044643ac4e5457980de01c40288073009e014c0458df705ee0d541db9073110e21142bc8c530d4630122bcc9eb076e0d54839888516ea221c433878701161cdc0fa83010eb2301c2cf86b5175a1f347d485a0811701cc038806f00a6013c028808b19551066227854287971ab45d187d30e62202a1dec3a320e5022e326808b13de0ef44f186e1191a3a7a1dec099011627bc1b180950d4e1ac41de80808117104c04589df1ef626fc2b389d681170f2c0458e1b13c5022e4e3808b13e61ac439d821b08320edc5c0888906aa41ca296c35d1d3510661018099012a0d5412443cb8c9a24ec1e5821905221cfa1e5c93b05371b844e9408b8832278c35886e90fa227bc296808b17920f2c74f408ba09a022c14d8d068a5b1ac420c89e30c9a1ba4826893b0e7d143e25f86d288331f444f786a706c61ac404c80950eda0ef64878b81049e0eae10d873a855b1b3c3a58607055a0b321d4c90f1d350e0e72989de86e30a1466c435f889e1522183c99f1df2266a13ec6470bd509d603c835d1cd10786043854683ab402c287411b84c20e7a083c653094a24f47bf90ba819b03342d485a7100903363c7878b07761b6440240bb80da3fac5ca40b79506012485740b5894a0bd203cc107016e01e45648b9d075a0b4c5b88303019a28bc7018b59005610645ba877f116a389c3c7407996ea22d43bf83ad0f1e12e4066827d0056106443d82d307be02ec5e781d502ce201447680b5117215e403c40b584fa3d4a03cc0cd16ea22d413e877f075a1e3c25c84190056201442887e9105a21ec16982a3016a051403c819706e103365ce82d3075a0c1c5ba877f0f1e14cc5ce8c09020e29fc5ba88b50dae03340838ac1019f191c64640cd973a0b4c1d6830716ea1dfc3c781710052327c066852d015a033c08d80d6819f2dd43bf83ad0f1e22d425c80b7083221ec16988151036209c3f48ea904ea135c55b838307de15e40a240cd973a0b4c1d6830716ea1dfc3c78171116a12e40148c9f020e106445c80cf06be03344d98ab31e06225a067c2d3173a0eb41838c9f020e0bdc0678d931565033e5ba877f075a1e3c0b888b5097200a420c887b05a63aa475387e9100a20b440d88510dee0a8c2d28b750efe39141d6878f116a21ec169852d019e22e40a2819701762f3c32e81e086e3396405d41538ac22a1205bc10707562b041d5815316ea22d436b80b70f9e1c3c1b883a88757054c5ba877f075a1e3c45a84b908322e74169835911722d441d583bd1e2e0a820a9cb750efe0eb43c788b5097202dc30a80bf020e106443d8b9d05a621543fc835918122d4418183ab04fa14b42db8801132e054a42ac527016e185405f81070fee2dd43bf83ad0f1e22d425c841910f62e74169835918122d441d5827d0b6e2004288899b02a51fde7428a9c8cbf18ec54443db936625c457443a9820e21ec3bf82d314b222e41ed8639075202ea18fc0cb0a0e151a05bc0b7017e2dd43bf83ad0f1e338c18f8a9b0c8e041c6c387870b422bec17b8d92863f02fc0838b750efe0eb43c78d87016e338c3c385a105ee364c1d6837916ea2d6c4b089a30efe1e3c2d488b50972106443d8b9d05a62d1c13e880102a622e431c8afa82a715e428b81d502a502de05f8107083221ec5ce8b750efe0eb416980b7153a257454a8b591a2222d43c78ea9097216ac3f0880510022154428881906b23024181865f0dee1db45c88d64816f02fc083841916ea1dfc1d68379116a1e3c7548b5b0972361c2d489a312c220045ce877f075a0b4c1ac8c091e2e02da083c31f0fee2dd445a814710f61b5c7f287cb17d21c3c3de83d9036a02ec12986d109d6041a18fc31f009110de566831f16ea0eb421b8aa1198a2a0a21bcacd16ea1e1c7f28436959b0c7c5eb49f1a0da27c2137c26f11711fde35a831f00923f9405f8b9d16ea1dfc1d68777067e22d43c78b470dae07d471f8d5a8cbb01e40a244378b422d3a18fc2d316ea3c5469c86d710f6) (q (ReplayFast.packedGroup 6 0x2e4c56d876d1aee09ac0398bdf0ac235cc63541279586051c560901f18fd00c685d8bd90b3e07940fa80310bc6093409383430d3e0ccc0c090a71586051c3c5891f1232235c5af866522d22ada199cbf716ba016c1994343a1763fac4358b4d00da177c380833382f626a2126d0bb0d6221ac5a688430e021c3483141279ce6093448c89071ad2049c36b89ad169a1a7c3f6913d14d900c685d8bd90b3e07940fa83430e0600c43868333169a1a7c0c08e7312960d7c201cadb17d50d7e534874514e1060675084bf106900c685d859f17ee2d3434f86b100621cb4139818100d200741d04343a176167c0f281f506862fdc5a6874f06461a7c35882cd011a0604034801d074200c68538bd9158239cc558803119590606036818116d90d0e85d81e500420ccc368874f097e0224166433396ba060431a4327841642ec0f381e505d200843e783270e1e1b3c26082011a32016c7638402864f078c0f388470f9e082c85d8feb0b3e083c0fa8cd317ee429c5a6869f11f6051c3c5891f11ae2e4c3328a53227a2aca191c74f20d20b32183cabb14da28ac7f78a5885f3368c53642b1a1a20cd2127cd43157d09365af886d1b222cea100c6d509d613020a4c14912d5049e4da878e80ef1dac74d909e807b1dec24a403b836a184a01cc2eb0ece039c1af400f8dae123c3684007806233f2001c0030072268a001c987000e26cc00189ab001e21dc48980810562269a007c0071366003c4c7834d007a00ec7bc89d107ca264c03789ba8073049c4cd400f800626ac007803902b608cc3b18201108e26ea01cc007136600e41b18986807301dc4c180031356003c83e8039130d08064cd8007136615e400389b3130e0d8c00189ab001e15a44c182010e0600e432286ad20fa11747e78baf02b500e60078007136600f401c89a71d361a9c4878b811b9e09344c581f51a69080600389b30ad2260c1b1800f0402269c74d86a7121e241c5c08b5f1b9e0c1c8c4898a8403001c4d985691306003c001824f1355049e0038e3a80ef266c0038569136500fe38c9056801f265c00383331365001e00388b1133600ec01f800f137602fc4cf851106861572007c0031356314419f800f1346001c458886d0d66266c01e803b007e17a42ae85670ebe260c1918f7d131d001e48c899b000626ac01e803b007e001c4c7800f1346159c4c18f7b13160b441a0832310ea21c4447892d174601dc4dd85e917c61d5c2ae4077817e1f144cf89b70b46196a007c003082626aa003c00313561acc4cd8f7d13062eb42b389a28007000c4cd4005960a09a44a94003800626ec00287cb040200164d981270d4a261a001c127135e000c4d986a1134e191c3708c8d1c31000e01f8327133e144401d85ef0aba22cc4498b750f0201dc0038005000624d417c89a30fa226dc2d1857d0afe13f467e878f0db61b640b2800e89fb0c9c4cf8511007600fc2f7855d05f2268c3e889b71166224c5ba89350aed0be601f8327133e144401d85ef0aba2f744968307064e26bc093855b0e060be44d386a3130d0be63eb86470dc23cf43a484fd1c261b32093c327133e14442ad803d007624d401f812713660be44db83430aba22cc45b8b751126238c5da8687134e1c0c4d786e10aee268c3eb90768aef013c3be85a319fa1e3c2be857f04fe12cc0b282a0868717bc2f280491fca268a17cc1270fa226ca100c55b0ee1049e193899f0a22156c33e803b007e0ccc4cb85650ad2268c4c1857711be239447188d5111e243c2ae85e30bde26ec1a189a70c7608048078445024e26dc3be8b750eda0cfc3c688b907460be41678edf1315049e3e485cf0c62150c2a681270875080636b85eb040226da2f5c6d720f600c21a1c55b0cb211741a183831fb515de2ad803d007e2ed434289a70c7211741a18fda864f0c9c4d985770af315944d14577864e26cc70c85bb0a360c9c4d9803d007e0d6c4d386a1176a238c4878569130631bc4c5852d130d0c9e2ad8b4b017e26ec2ad89a3064e2f7449685770ace260a2bbc7d1136e3df459a898e864f02fc4dd89a30bd2156c01d803f0aba1d5c3af856713063df44c789bb007a00ec5ef83e5064d156e2ad86bb1365156e34f803d007e1adc4d38bb511c6243c0408986877b1d8c1c1c64b0c9220ea1a1c763134e19cc4d386e1135d0ac64cd85610aca15a44cb89a31306093e40588d9178909263588bf305622dea0a4c9b50f0a2a7a04cc91d1475025e134826102a2052424d806c812b0234047888b16d5022e42e8bbe810b1f4454e407395020d0c7df8a4a80e32a542b38a84809f013c4e1406f8f9e0ce4663871b0aed014e0a6806c80a3038422788be809f02144f78363009e0ef44df404f810a27bc037807100a201cc0278053011637dc352876d012a025c04c8dcb12250256037807100a201cc0278053011637dc04c8095010a27bc3528579070627cc3b6890f1702093c11189cb0436244c3fa83d907be09244e789c705ce0da419a43bd810a17aa1c1c383138e0ef456f89de877b01bc038805100e6013c029808b1bee02144f786a50fe202144f78383138e01bc038805100e6013c029808b1bee1a942ad8b990779156e037807100a201cc0278053011637dc04c8095010a27bc352824f0446272c1728e2f03ea156a1c1c06f00e20144039804f00a6) (ReplayFast.packedGroup 6 0x3df40ac481b8d7210ea038cba50fae01c4503481592ba293c0ac82230321204e1fc87bd09e6439c61381b3035e25f23daca99224a2882307c44305e91396048808d0c191226643860e8453125441f8228825f071c7e1812e887b1384112443b88ba122424684e5087a10ec7ed41e783ce255c36a44f586761ed43db84f4901b0dbc108480b941e3672402c45d194e2b5c35c843b100a15320cdc19b02b5202611186fa89a701ac59c440785ca0f8a108c0e70422414c0ad40a181221da40508406895b28245438a5101ea21ca230cd61095a134c1268460900b04ac02646fb970e3124774433181c20cc4064428980ce127c1448b4086770ffc19d418d831a105a337c763138a056a336cb13148d0626072818889c71954369449982ae259a152ce93141507e67af8bd0826f05cc2bc40158a3602340aa80150042201409b82e71c0206d42ce84410ed104de40280150042055428d81370b8a37bc6008967093219b482386fb0f4504de4028015004204dc0aa851b017e0a940fc85e3189e20244958b750cde42cc2cf84e2901302fc404804883f3055440282a511b604dc00a808f0a3630042ce859f196e11046318ac3017e42cc143891916be051c024851b0a92032c40586f5019a2f8c0fc8a3a901702fc8b48048854b0a94402c0150a362f9c25286531bde402c1308f7f05263c42152c0150042055404682a505da0fdc70042a5817e42cc46d8137002a00840aa808d0a36444c56082a51c020f640da8c010b3e42d44028287123e2e4c03b8ad91b690a9605f88db026e444c859801502aa023c28d82cf1016178c85586f5180216742cf8cb7050e247c4338f291b6a26742a483e501960a92405cac1216a42cc4028db5101342cc8b4480592562dd414388038b3e1062337c9670a85138e1438ac288af407c3ee4287828e1e2a0a5c155011a3b141cd8e0102960f5a00ac15508ae30042e288db05ea460c05f84e30fb20a1c13080950516016c28d859d0ed2193436280150e95138e0aa8457180217148c180bf05ea3b141438261012a0f041d188db07ee06c41ec859f0a36012458b80c90196036c8b1877b0f1e24645af87af0dea033441c8be31475115e14382f50a3606d40d98dff08ae37ba26ec6a714510a1e28d82f5011e138c0da8dff0a3605546ee41378a3604dc26e82870cdd115e0aa839b1d8a1274338814b00d90a1e14386e115ee24f4130900a850f115c3248021026e13740aa808d1c020b9c14391830cdb0084046851b201609b46f7854b1e2212648238f98826f0554046851b181a04dc80591831bde06d4336854b0cde1264252806d04da060c788466f981a2f4c38f466d8a36115c5e99084826f055428d866d08ae0bd45e981371d8919b628d8c0d02aa19bc762876505ce0a1e336867905260a1a337c51b036a1ae440144dd8a3613742a48155036a460c0d8851b0cde04dc22b86e105ea3f7c06444dd82aa06d460091830a36150426e8803811e36a4870864909c52006393872519b91ff629181570b351fe61b4810303a503fe07f8f5f04c2055c3b947f195522a3c83c85e5017e2a723f5cac71b0e02c452147e98a36161a3f2c8251f0608923f1cd3310dd15de2ad8494885b10b42bb882c8fc328dc2888a388fbf340453d465f8cbe2a2a01ac34104f221c401a47db8a1e08923e9c35f044901d603a8aae819b2564548872d146d013e02780cc87b7013c1ed42a1809e0a82001c003009e232a3e6c003009e3d0a2a9c04f0aa51f260278d8a860b013c001830489c3013c00184e08f7f013c0018dbc8f27000c0278af08edf013c0018d248323000c02781908eaf013c0018d208a8b000c02785448027013c00947558006013c3b740c18006013c0604133809e000c0994041809e000c020421f8006013c10f47458006013c777472d8006013c46842a58006013c1524037809e000c01b418d8006013c0c64207809e081a07dc04f01f5095e02782568dff000c60b46f9809e37e237bc04f00063f8a01ac003009e00d2068c003009e0342343c003009e20c2230c003009e1182339c04f0006204a32ec003009e1f7a121c04f0006090a32dc04f0006300a09dc003009e04ea13cc04f000609e2318c0031e05181e001804f1e4917ae001804f1b59145e0018516805f000c027802e8bbf013c75245b7809e000c6e84579809e16da2bbc0030fc9156e00187e28a1f000c3ed44fd8006013c57344958006013c406435f809e000c40443438006013c3f543338006013c401407f8006013c03f4327809e1fa202cc04f00b10b8e0278800849b013c3f04225809e1ff2087c04f0006256451b8a1f152215145264075947e289c3c48abc806300c42cf8adb041e079c0f181e500ea093436b822480eb008480f8847021e35dc5ec807518e6247c48c8b9316be2b6c6c680770f5e0f9450c424d841e07d43b687dd12121d543bf877d11aa2dd43328d99156203fc54b40318ed61414018422580e6051a093c00305c501ce0f381e5044900c6107820b1fd642ec2cf81e703ca0ba4193803100e6049c39a8f48824f00840f281e7041642ec107859f1fd62fd419382e9006201cc24181270e6208962878834824f42ec36a82250d9d043e80c870d098101ce5ec812711f6043c3c5891916be01cc54e8ac92002253c547407397b21e2c48c8b5f123e))) (q (ReplayFast.packedGroup 6 0x1714716814f1da202d43f4408b9b4e363c5384077819640ea018c76b006226746be809d0aca25844d08ad1159e022c20f844f0a3a066c0908aa30a92032c10186a706ba01dc12d89090eba0b5416b88d5185e199c28784b7112a012a0cdc76b159e022c28e844f15fe0d1a045cd7d0ed600c44ce809d0aca268456781230116057485a819b03a63ac402d86d70b3e0d7407285c702f62a54288825f14ca0eb43c8891f10ce217c180898d0c7207d4551845d0d6e19da12fc2f50652097c551432988ba1adc2a487630cee24ec1cf419b8ed62b3c091808b02ba42d402d86d70b3e00c44ce8d7d06ba02742b28759059e0b445c48a5103361f7422e8bc50d4a05ec57f8aa502b608cc62d917f073505762ec8b9a8117048c2cf876b006226746be835d013a15944d08acf01161d64167875d1712048455186a70406066c2ec815d02b620ec03b84451885066e6be876b0062267404e856515461a9c1ae90b5076e2de20aec5d719b61714823815d10ad048622e83bd1919022e04e8565154e048c6be876b0062267404e856513422b3c09085d719b617140cd8a9502b61444759883b088a117455186a704060ca431c808a86532a544fa897314ca0a1471a8b09155904860918d7d0ed600c44ce809d0aca268456790b506f6056c12f81211545097e1ae825f04060d74194437b86ba19546468aa30406097c180898d074629944d48cf71d4205ec2c689fe84bf2e744848e9a8337175c66d85c504be20d2091c76b13422b3c0cd812301b50d1e04e856503a7346455341238ed6268456780e5019635f4018899d013a15940918a5105a2074c12d837b1545096e1ae860883a70d7431c87630c961944551901f04062142091c76b006226746be835d013a15944d08acf00a2074c55286a50eda242446a81230ec6192c2a18c591545048e3b58031133a35f41ae809d0aca2684567805103a62a9435280e50196048c5c48a65109e0eb455383a31c5a42d2091c09d0aca1dac567805104b602fc54a8eb3006226746be835d1342074c55286a50eda24245ce8b7501960fe481b8123216a33fc1d183090f1a1e3c10186d7191a338a12dc76b006226746be835d013a15944d081d3154a1a943b6890716be243c4718acf01ca36d40578dfd14ca2a9c68c8d6d227e32343818551176e2a8a0e9c6510466048c80c884722fe42820cdc76b006226746be835d013a1594567854d025a111422e8aa30d4e080c0cd863b154a2a9c38686b100ee242446a866b0dae274c70284750b11066e6be876b0062267404e8565159e153422e8aa304061a9c222835d0cce2cb41d4412d8ec6151a039c15b0a8d00c604e856514461dac56789a101ce00e404e856500623adc1f1840d102a08444bf851b025a153402d8073154d04b604e85650ed62b3c4d08031102a146c54a8eb31d6e084455186a70a3a1d8c073840d12ae07d401c83e30746111422c8ed7216a066c67840318ed62b3c4d080e7007202742b2803118de39342a6876302b61474222845d08b22a8c3538a951d662b6c03b890911aa04b40fa89570cd6066e36b8346825b241c436890910f6294418b83c9074604b412d8a6504360b6471240318ed6268456780e7007202742b281d315ba15243b1819b02b642d40188aa3041e265418b4031952a3acc2cf8adb0d4e2de41d18031062d074e2cf809d0aca1dac4d08adb159e039c01c844508ba11642278aa30d4e074c85a8ed71c0e336c18b9003050607d41c189d50ccd0e0e31c834792e62a9a0e9caa30d4e3ac403b8b790fba24241d186d7154e235418b81f512ae199c72f86390e7e2a9204ec76b13422b3c432809d03a62674637803901ce15242cf844508ba11642278a89068e2a4450f8d73070624240fa8b7507923f721c1ca89149a0d34353807712122354333865f16422a321a3ca8910ca039c2a4844518de3b5c7038cdb062e400c0fa8283143e35cc353890911aa199c31c89731519074e526886505a20d1c0e98a89143e20c435382030196256c42a8a911c0e20fc82d885119b6176431c8a8d0dde27d41c14855949a074c50f8a890d4e080c1db895a90a341ac3b6484588de375241fca4d05a20d1c0e98a8910ca15240658831943e1826353820316c90e0e1d28a6083a72194090c45d0706182204ec76b159e21944d08815133a027422e907d0d6e15247ed843b0eca192c095812103a5027650f8a89106235cc4848b9d12ee298482082ed120e2d7c4848893173a235454482030d4e0d744328a8715262a3437183c716422a2c32f8e5f1be611143af8543013a167c3cc8f2f150920c654482030d4e0d74548876d121223545ba8b9d084f0edc1848ebb0602032c3338759088a109a40acc6f1d6e084401c80e71dbe10344bf8549030e082c22c806c858b1ac438a824920c505de0a98a7481db0b145ec40058caa0012022c6bb16e601145d68a94810b0b9c189831112ae1dcc04a80ed02ee007400f80d8808b01243b58085153e205451c8831008a2a5c510895d149e05643b7483197ca0db4575481597ca0dbc5754045974a01143e5804880e31ae4653902b087501164ae87a70fa22f6454f8a2100e21ad44188815008a28e441f8f7d149d20fe7a681910f5a086c3818fce902b2a6441f86b500e228843e88a9f101a3df440a8a38907f2e943eb8d9e9063) (q (ReplayFast.packedGroup 6 0x15f4226816309b6154203acd970f0e02145258a190222294c01e8a5d17ca0cfc1b7899111920edc03e8203123e24641958bc111ae219c5ee8c4516be0b3c35d81df0612032c6a2813300ea1c34326873b0d261f9c0e9413394ba29442b582d70ebe080c088894d04421a8c72f8b0104ae11140998549084237b42ae8a4c801f1e143b0886110be21fc448891f06fa15f43c88253001d05760ae8b1d1581057666d8285051605742ec8537017e15945b48ac10e1e202c7f8844117f1159619d855f99822ca229bd03f206d12b61fe83fb002e1c6c3718b2909d61b441c3879e86ab288405f8a2e808f1df4460891f008d054e0228153153903b63c38bd91aba1f3c38780ec868f191414d870d0b110c161b186a504461db45768f78833b0eec877414592661fd430e407780ee051455d407785ee407c03b8b9d224d01de80f84ad09721b5c557820306aa167c4b48e9b068e242455e88d500ee29ec6a38305154a1f543d283a31d760672182c2030b5a1f2429b830480ef1e8c1d18ebb061201dc333434786aa3a6c4848b9d11aa080c2cf8969076e1b6c1808ebb06120b5416b8667019605c43a284450a9a29ea0a2c355155e167c4b48bad0fa22a9455e8d570b4616bc2d88a7b008a02fc28d8abf0f120d1c2af8863173a219c43c8885123e089c75486d7028e0c9c49e87791d0620b4534907f014a44cc71581448abf2abc3e88abd175a2a942d180451aae29ec28d83b704060d542cf8e0f061112b62cf8aaf04060d5417b84ad1d7e247c2b28869173a2cb44848d951742157a2b2c20306aa0c0475d8759185e32542afcabb0fa22af2256caaf07460edc55e87d1157630bc58890a688c31adc22e8505181d03ae00a80e51a32227c075840500da17ec06d41fb8a0a1f5431b81b903922e6c3a787a505863b4a004c0491e2a247c4338bad0f0e1dec5ef82f7015e0cac25688c3076e01140fd8aa700921dec4b68f151246233c3d783e9055602142af800900ae070411b41fb8f5e0f644618315059e0bb42a2895e80131dec1ad881710523c5449188cf1232223448f88670f5e0fa415583b70aa2002416a814306060c042c080d703f611822afcb011571154678a8919111a1dec3d783e905560edc1ad84951052145c2bf83a90abd0c5618a85470aa21522256c2f7118601243bd8bad0f0e0edc28387670a36056c02280af065612b43d787ab0aaa44fc1ec8aa70b463c5448c888d0afa3cbc2bf84db02720d6c693882907ae0ea40af855f81620b5c0a144ad85ee2eb43c380af0656146c0228763009224b4495887116ea3c5469c85a30dae12b449f8d5a8aa313242ee817b165d0ba617486d08a8b1ad4394451f84d233dc30d8834863f0f94396831f006914761f2819089ab155474b835e88ab194432780d908a911fe3a0894e886f1b3c7dd874e87c31f5c7a04085975a02121e5c02d005214e2042cd9701090ef63e58b7a87071f2c409858a810b02148758383010a0ef42b68dd713f90ef61c185ab00920f2c02285e71f5e1e1c29387a107790f4e30389188797149c7d481cf0d3a36fa1dec5e70a1616ac78a83b7123e246422688af16be223415585550afa15fc26d84fd1052228c1d48539084632121d4c0a902c6050a042c383009216ac29383bd1f5201142f38faf07520e0c1de80490a4e3ea402285e70a161e1c3d085ab0656021448f891912462d7c44688cf0f561ebc1558fc90afa15fc8a084db032e18ec27e885f105202cc0a1805702c208de11b861e810b0ea41c183bd0092149c7d480450f0e16ac66283a3197e157c087836f01090ea61c185271db201243c385ab20660ea21dec38300921e1c29385ab0d3a0ea62af810e87070e0c6cb8aac8707149c1c18fa9126e1aec4b08cbf1efa2f94528836f1446151451d4383950e1aec1c18045212e3dec51d8b7300923bd41f28d0b14a10e0e2938099017e073c024869d065628ec21b90d686f71f44049cbad012637a21aec15107350d6e2aa82ab09f9027e04f81c48127024c5d68aaa8127024c8b043479752420c3cd832985da1de400a851b1eee2d2480584051d06346413081570da20bc4174c4a3002d08de26a823684bf18c4333423786be3bca04fc333106d024e6eb86bb14b61ddc1b78a4505a2024c3b8833f1b2e27245168ab515961f5c555809f153e146c11b8abd0fc62c3211bc77706de365c5658a5b0ee20cfc3eb80af14de28b452282d11556027c54f8ead0a3643c4561873b1a323bdc11b409f90121bec55e83ab1585024e04983cb15222a045d690c281271ae45a58093013e458a049cabd1b2e2b2c52d825f2066329c5168a45067e088c5d682d115561bec54f80931d5a0b065e2812084bf296c5488a1301ea365c565916311fa0f4c1ad8a451cfa0f820e9c4c1056a11fa0cdc08d07fa380207fc2e91ee902665cb80990f96363205ac17916c1026607f832b01321bd416c80bf009202d405780231f5242a4666886f16ea21ec28d83df0bc60b0204cc0bf009203fc195819b03a6017403e809883a702fc0578fa90a363ffa07fc0bf00921dec0e7819b0a3600542f1867f080a2c5c03586e704c217ec585851f0da203fc0ab859f094602647628c07002e0f6448f82f110e21bd4115883901e2370205aca23016a287a0cdcaa7151a02d62f485e5009202fc022409d8a36) (ReplayFast.packedGroup 6 0x14da040c70311b901fe2f28eaa8077054c01d404586d2084201dca750076011454e895d01022a6403f8a4f069a189454f80ed022a2a840ac84411212241c4898b9316ea2d7c3fa80411a6e28e454d870302da167c2e68feb0f1e1fb437383a314c60b9c13085e116d61b44329808882db00ec3128a9f0a0a074c31781b9082e0e9c53181751ad9045601d8625153e14143e78939031e18d408a871d0e363b9c00b411580761f3c31a81b90b3e03b43e083d9034e0f740e583a7076e298c51c82e701ce3e14801874e81df3fac074c15b0832078203fca7500fe2a5c35b845d0c3901fe01d8a750c4a2a7c07685ad008a2a7418d8081153218544ae86a10c761db4484890f120e244c5ba88e316be1fd454d80e90f1a2de436d86d90b3e15e449c824102da06743e7829d154214941f48c9d07be125403f889910b2028c08a8203047e28e407781d30f5244fa08acb9d16ea235421386670096002c006880f084903a630a8045007629d43128a9f01da2a740408a990d4218ec54d85ad0eda242446a831b12ba0e8c1d383bb07720edc5318a390aa21f7436b86d9044a016444d80e90cce012c005800d105e1092074c2ed07c6281c0228a9d0076189454f85ad0d421db448987f5120e2d7c48788e3121218ec076850512ba07d41888317144201340748115091a1214730846315422edc34282a90a4a08fc3aa83e916a50456227845913ce0872040c03b14ea189454f86b10a0a258c040817b152e288454d870d0c9a1cec119815b022a1b5c5c14115808a2a742d68e9b12122dd47b98bbd14c502063588045153a293c1a68a7502f62a5c542867d0c2a2574510860901022a7c74d8909121e241c4898b930a0a03b45ba8b8116be21b43fa896301162a840ac800319c21eb44128241171e28e438182eb02ee1b5c36c874d064e196c1618837104234a420d81c5022a087a0bbc045153a2884527834d153e3a6c5c9895d1542000c51c890916ea20940ac88d514ea182430a88811a0604dc1d184b522e640d2045c5050f9e0b12040c6250077011454e808b153205dc54b80810bc6088c55081fb01da022c54c86b10a0a0114421803b120e2d7c6ac8bdf14c6293c176815314ea258c0c884ef0e5e005c5fd833d066e06bc24b815b0661125e06d808706ed06463588e05153505de02281771539022e0fd80ed04462a84421803b0116178c0c88441120e2d7c6ac8a6315360bb478c865f152e1adc37084968cbf011454e85e303f603b41118aa10882241c5af8bc3150a337c1558a210d4a3564531808b00762a6c579835f0f5624245ce8b7511aa16b44ae850d104a1f943aa8a7507761e3c2cf81d3147215b6101842683a7056c20c81d2888316b40228a9d0eda15b422041918b5a1e1c0228a9d149e05645ef865f125a1a840c84623868630620fdca9f008a2a741118aa1150a022c2f185610ad229d45038f471c96298c6ac89330fea16b40fd42238c46293c0228a9d069a1f3c30285050492288454c82230d26241c4368ccb0ced1a4e0228a9d0c0a1f3c2828249153228843528623227a293a33bc06f14c5188e3e7845f1535125e3a586230e990ffe176888b016b02d41d0403b892e0f640228a9d00761edc1ff83fb149e298c16c850504921ed201dc497012200ea32fc045153a1e6c485449787b2178c0228a9d0c0a33545508497152e28841b18e9b120e2d7c3d78f4717b1125e7a3879b171615b2045c08b0cbe2a82045c497144219dc0228a9d06c61e9c38185e30d26320c7a3808a8d2728840228a9d0d3e1a9c3528a97153214143798e6f1b622d3233bc045153a0d8c38185e30f361eac641892d0d4e06465c9867680cb0edc0c882d100c919de2b68a96892f1ecc24b87d517b1125e3d98aa10e06178c0228a9d0f5624b45c985ad0eda15b454b86a1092d197e30287271535087610e89728c630afc30fc1b509e6005a24bca990e1a2a6a04bc5050d6e1d22029c26704c2025c00b84971fae014a30ecd7f153518260228a9d0d4a1a9c54c817b152d17a636c824c8bcb0c9c41b45cb81ce1caa2d6c045153a0d8c51045ab8c7614943df456d808a2a745428a2106c615843b68a750d4a05ec54c456593f22d32040c0811441154608e81368a8b02d41cc417782f605da29bc04500622a7226dc853059103b607689b488831a8454b42f3952e02fc55b41f385e607ca210c91f123221c45af87af15a505ee356864502f63f6a109c7191f9d05ee210845d229a1ab45f7890304263f3c381893b0c8a2eec3798bc5108e15343b386d70b3e3fac02d817b1bda02bc1cf8a7118ca29ba210c45d229a1ab45f7890304263f3c3228bbb08ba2f1439980e5181d094e386874c845306cc48b41e182b6150c2a3845901be01b20e9c15b03c102761e385c5013a0bd43f741338c762ed41548228808f169c0234075975a01d2075c04d103501d603a8a50813b171404e8797127901d62e586bb01d601d43bb40eb949601f6042837a80eb1dc43e88a5b00fa1f5c075859f00ea0dbc05f851b015e0cac2a28a5681d7146c2a380bf06de077c0758d5280671e046038bb9006501f63e88a5b1432293c01e894d0eee1dc45b9833f06de1f5c52e8a3114a224042d188c9123e24644338b5f111a00cc03e820314a501f60fa873714ad00ce1db8bc100660c243af82d50afe))))) (q (q (q (ReplayFast.packedGroup 6 0x5943ed409d8ca60e743698b43013901ce0398af681bf35141738a37004a05b4049800900ea00ec58180de82db0f1c5bf879919f2336a083cd4505ce0174381800900ea3f940088107019b0124066803b00223f945ec80490bde2df4173800900ea0c347f2804906f60b9c167800900ea3e1c209883c8227009402e810b089e2bfa085c2f518ae2ef2074c76505ea10cc7bf405d80ba03a417a8765004a2bcc130815b02161b34570849b1209042e02e80e9072e0e2c17a8765004a2bcc039826702b600240d88017035a10c4089801118fa05b4377860b0a962dfc0be810b036d044e07482f5035a10c40128af302b6150c07482f5035a10c402e8765004a2bcc039826102b63fac08941b181d20bd423581ad80ba1b0c07482f5089e110a089c5431972133425f86cc81d30094579805d04c203a4012811307362bcc0ad805d04c2061c03684c90a9201740128af304c2336c089815b1a8a1644494411380ba0094579815b1a8a09840a680b900da2eac0128af3178e3514086c0b9025901ce1338261002a19fc805801709d63bac3fe83971eed01760128af300ba01cc3b2811305e901ce6a28157074101760128af300ba01cc6a280b9074101ce039802515e6056c3b282f50daa0276219854280e70174065803b004a002403a859f1dfa0274036807305261bbc1cc80930bba1d941738fe50daa012406f8ce5021901ce5798bcd0d9e3d7c82387650ca602e4494405d80e6017404ec4cd097e1b4202ec02500e63bf402e4073804a2bcc039405d80da1784012806d0eca34540968bad0bb900960048025072a0e4c6a2805d02b6055c05c814d035a09cc68c86d1013a129c70984bf0a9502760c284eb166d01760128395162e146c1c98d450caa06b40048273098208045f48184804b0274012805d04d226a40d888350fa2186a0d8c05d13522c5436b83a304d21954010809d07b206c40f590d90e4a08045f441eb812602647ac80488363017404e82690caa00840048fe5030a07ac260418184d2016c0c0405d8fa201746a283910ca6056c1ec8009012606c436a86d30e0609cc36b83fd0092200c6ef41b1812601746a2815b004a02741ec800900ea10cc2508b57009222fc2a4859f01960436247803b0efa037c51b87e10bde23ac4a740df8efa20e202ec15b004a027417a8bbd00ba1b2c1cf87d1053a186c25384eb17d101760d887cb03620ff41fd801703de056c5de82f50f76139c02e839f04c21b04191405d83620b141fe81ef05ea056c0128009070e1b44080805b01be017408680c8858b1f141e341b183de056c5de82f50012061414e86f119b60b1400b81b11e5a037c3778e2d070e1b42162c2b717a22c54368429d8012056c5de8639004a02741ec8093175a0a7401d80490f0202641a284210b46301c6bc429d85ea056c00480db00ba032426981b1047e22a20f7c15b177a18e417a8025013a0f6400487030d8e09cc1cf83fd03623cb41d1804901b61f4404983e100761e041a285a311c1009604e803b004a024c3be82e71a8a0f6400481ef0ec6056c4d483a31ebe0f0c4cc870304e6023c1fe80490f5a24ac5ba829d1d4212f425d802308e61aec241429d9362024a0f7c2e71a8a002458b8c911916164406481b103de09cc14e8261070e250a14ec7730da2132c7af4273999e09ca0f7c6cb0ee63d7c25f84bd0a95027600480bf002a102c04e82b70ee63d7c24e8fe6813b146c58b8015017e0f640048185081609cc04e8c010b36129402e83e1002a183204ec0bf0092146c58b809d01261dec2cf85bb201617ec0f783a30f1e24645af831480130bb414e80090a360b146a2836706510b165f2902b00120bb414e851b0ed20b14322881a858b0cbc0048be5053a0db416282ed0a3632c43b4432f80121f4404980bf17ca0a741b5836d19f6019c1628bf11bc22ea4176851b0ed204b42cf828712322d7c02483d9062b02643d742c597ca0dac1b6829d0012146c67d8067182a40ac1768769002a195c0ab86b31d8a0fd4197801701923bac2a08c54847f061c1eb41df8202147a004c23f0011064e0f480b519fd01760ad8ae2805319540f9400986f601745d68049005200ec14e831b0326077c55385e70076051c82c892b0b4600248758a4083270a740c9845921d61e1c14e8be50d760db481588230ee1064e14e90eb0f0e064c49f876305da2eb435d8be51efa40ac18a83f707ea101400b84fb09161d347ec847d0599064e8758bad009200ec3c086d71a320e0c48c8b5f053a0bb46a28049013244fc3d78bc7029a0f6436083a080e33d7c2ff405d805201c414e4029858a0a7417686af00521cec3268c40805300ec0248781175a064c02e83831232247c43386af1efa0264553888d16be230c6bc85a3076e00a40198c2515610e0e67e878d076e28ea198c2ed16410b160bd829c83270a7436b8193028d0a766eb8bad1db108fe1fc83bd0705088e32986c1029a0e7a10fce9706b508760de83e9082d00a6014802b061107ee1958a6c83c3336c07441cb9eae1b4c3678b6b09da222a0cdc3591a1906463268ef70bc20b34358874a831f1b8406741778caa27b20a2c3df028a185c6ac41758c9619143fc416d878e1e545e6826119b5056638787c7095a1ef20a9c2d70ab5045667b8671035e03b60bc801c811306bc0cd403b8076) (q (ReplayFast.packedGroup 6 0x26e05f8d4d014201d430d80cd05ea03a4585809b01d60bc400b81b50366052a075c00901362c2c29180bf0ef6291c5b183a305ea15d43ac803d01d601b40c180c901e206cc00b826707420f64115886f10ee2e7448983011dfe07d46ba81f705e503ae01e80bf0ef62d8c17a85750eb2098476282930d9e0f643268abf224a0d52074c0750ef62c1a066c0bf00ea1dec5b18fab001202fc03a877b0142353404cc3c11ebe0f0c24e8005164a1ff203ac0bf0142353403a83c11ebe0f0c24e800501321ff203ac0a1017e353417a80cd05e2037c29180750192060c4948101070e0fdc1744075801202fc6a680a101be2b1c081807481bf2cfc33884a322fd033605080bf1a9a0bd44e480cd01bd005605f8d4d0ce200a400a89e081bf002456390f91bc242d2066c009030624a408083870d9e193447c40a1817e353417a80a109461b1436486bd0742424c00b8015802a002405f88fb0ef602da050c0bf1a9a02842ce85990a4609a4271805b1351028600480bf1a9a0bd405087030bc635043fe859f217618c41cd83a300621902050c2611d8a0e7c15f82930da61d8c30f859c813b02fc6a684a50a4227742cd80990037006c2fd409980122b1c85d900b21f5006e279865304c23dfc149839d1e220afc00d4085817e35340a7858d010a055c3298d6b017e3534049c155080902162c680bf1a9a05542028b3e80fb002447d4075848a284a02ec00915810126004903480570b6476a89d080132eb46cb800900b9008e05f803a801343ac0118c5f0fa2024c6cb8bad01320024195877f009200243138d3b187e00aa039c76508a9008e3e88023012501760048dbe80570024195807505b23c246dd8e291bc900460f2838c801301f406687d101262eb404c801100ba19640a3808500e632ec0048ba900ea365c0248aa707ca2f8c7df8f8b1eb224b42cf85af0b6200ec1db83b911ae146c2a18445089e1264334866303a200ac3518206810b01cc0088ab880bb1dac02e8d9716c501761bd800900ea0f940088ba9014224b4495893310ce2dd43fa805d010a02741688c0706822d44032859f063d0216042805d0022051c039880d01d5021604280a1801200445d4916915621ffc04c4085810a004453e892b16ea31cc2cf8073100a0044558405d810a017204ec011148101ce0088073013a051c1bd407381be00ec004807d0826146c03a807300921f4404986af01420fb404c85430b3e3efa050c00900fa005400886af00e6146c87880a1002e055c87f85928143024405087650c9e055c63340df80222ea43e8809301be1e2c48c8b5f0aea1abc209800916e6323c02440df8aea104c3e880930022356a066c011151902760bd807d80fa0172039c6af0e2a1f2c14a837f20c5017653e8011975a0042012c6d7091e0dca008c7d1012602140088955039e00ec3be85a1001201d41bc8723013229cc0128a3505a2301c1db83411072247c48c8bc110e2217c4468dd303ae15fc2be80a9085a0ea2012c0110fa2024c04281cf14ee29cc2b38a0305ce12241b7802501b2329c4bf40258022073c391803b0fa2168404980990efa01741d1878f123222342be848f078600943298d191635017600887d1012602140e7872314ee168404c8a730ace280c1b7848905ce009401d877d0e860c4c18880d90ca6324421f805d123222342bf8139073e0e6c130880100da1b3437588f680bb00943e88093010a004453b81cf007633f436b8b1a804b1f440498085002229dc4aa81cf00761df42d0800900ea0de402488f31f162f7c496892b17ba2dd4449878f180e0e8c1dc83bb146a0b9c391848914e615fc2be8567027212cc501839b17a208941b7840b104e2284189818b01b2050c20f80f9092213642ae401d8eca088a008c009004a017438180730a0e146c01d815b19ee19c40bc81390022007416286ef009237b475087810f72123c73f892a803b0094039815b0a360274012807302b633dc33881791a320094039815b0ce2146c7508cf702f200740478e130ec60604046805d00121534185830f0eee07cc345823c80230094039815b0ce2146c67b8179003a068c0c08115002218bc04e8f5f098e12ec750409d8ce233dc0bc81de80e701743818025162e027403982f5177a05340ab81510d8e333c1cc80cd175a167c1d180491b1a037c2eb844d0125037e82385dc819b2c5c04e8073021a2ef2039c09d004a35143298397019a1b4c21980731dfa39da039c09d1a8a0e5c32980cd0da610cc24d848f162e01cc09c80df0a8600ec02e87030b3e177416280491b1a1e042c08f510f55037e04e8d45072e194c06686d3086615240658106819b02746a2839700ba1c0c01280090dae106477e84cd0dde0334049859f01be3f946f0804918ca14046ef40cd804a02746a2839708323bf417386ef099a1b5c02e8703001201d4065854101be3f946a480cc81bf024c2cf80990bba31945eb409d80ba0094085809d0d7e0e74149805b0a86114c6b8409d804a01740858d45022602742a4845301d201b204ecb17004a017408580730076044c6a282e7059e194c20f80090196239c083816d0126026406f809d04c21b2403684ab08a6183c2a18b190b3e1c3c2318703009201d428880930efa1dac4f2892d125631942268bdd10be224c13f90f70aba15fc31f855901f2) (ReplayFast.packedGroup 6 0x26400e86390c762aec00480bf00761c3c03f8015158e003c6c387f1004a00ac17389bd159d026600480bf0fed0076004807f158e025c36b800f002a02fc6c38eed059e00ec5548cfd1232223448f88d715661b9c372870f0fe200942bf8139003a0fe45d983a11ebe1b04521802b15762cf4515402b801200ac567401d801201fc56380970dae003c00a80bf1b0e3bb401d8aa919fa246444687f10afe04e43878025059e247c46b8ab31a321b9452c82d114863d7c1cd801d07fa02648088aba8133002404d8009168a07d481a8ace80ff1b8c58487c718f201fc37181590e1e02fc0c383cf05160a142af8ff10ca62fe4806407f8dc61f1c0ac870f210e1e7c1e68ed70f7a12fc6ce4053891e1602015c15b0fce1ac46b3847116ae404c23687c302a206cc02982f51f320322012cb3f004a05da008c031001f1c3c2ea800f0f9e1ef2007c06f0f9e00445b4800f0c0a005c0d38b6c801f1c3c3e7800f0bc61eea007c00901321c3c3e7801116d2028455d8a55069a29a455e83a7017e00ec545851105b225a400a83d90c2a033431c847b0ec22174007802b1662221443f89190b52169c03f40cd80120adc05f803b01321c3c545851115762af400a90930daa1b5c2478373141a167c06f40a1817e193465781b50c0a278415b8e3d055e10e4260409980121f3c0088097017e00ec33e80a116ae076400a8099151e2acc288863b060d0266387809700221f3c0508b5703b2141404c869f0d421d243a88ab514ce294c36b82c3069a304a04cc09700221f3c1ec80a116ae076400a80bf007603344a88a6f14c229245338511069a18ec89e82411212243c4838b751172238c16d82dd013235a477186d9044a143c2328a1b063a0c1204cc0a116ae03343e78a6103b2025c0088098819b00441ec80a116ae03345268629224a287a066c09700221f3c0508b5703b202fc01d8511019a02662cf80df001234ec05f803b0a2214141ec87cf0c6e18b475c81a920be18140be906906ea1b5c152801501d2242404c88d51eda0c62074c67d04b1037e28287cf0c6e18b40e486051a3241a2066c0cd002a0d345f58ab50c7608ec51640cd802a100c52d407f874e105c26b807e81431c3c3e786030f750266483886d121230cc6cd8926812f02643e7870f0dc2025a04cc0091342002404c8ace813b002405f803b151e14443f88015158e361c2be40398012044405f803b0f0a0de4387801115520c6c54787f1159e144404c8ab300722c8c3e187bb158e0cec6c383a716b6134427d891f12322f74622888d0afa15fc247813f028213d4231846f157618ec2ae82570552026e3518a2a8073002405f803b0f0a004401c80cb01ca039c68c8a43074a0b4c04287eb0f8e31e40ae8b08807300240088a2b01322acc05f803b151e14443c283790e1e2aa43d3809b039a0d4455d833b1b7213ac521803906d234d40f3897e813700245158ab306f202fc01d87c70f6e2b1c1d38b5b123e219c4bb8a4300720da48ac8d3481331b840904085801240a2008c7cf08bd001e00883f905da02fc003808d010a0cf447f82b5046a0e641d083d102f2007a042c007017e02441fc809d07fd001e02e82ed017e0fe400380850326307c04c81f10ed2026c1b48093190d026e00482ed017e0fe400380850326307c04d839b013207c40f2825d004208fc1bb8105211e1c6c82486050245026e17680bf07f2001c0428193013207c40f281ab211e1c6c824860500620172049cdc710c90216700809b0a89001e17683f9067a02fc003809303d202141d081af20921cc42c540938022001c0378edd05da0fe419b8d1307323adc080400785da0fe419e80070ed207b411c86890c9e1a3c38f90492026139c044cf190e99001e00482ed07f20cdc19f833d0436004405f803b011208e40f48085074206bc03790490e062b048538259203e24244878b7511c61a0c55e80071549022600482ed07f20cdc5fd8e0102b6031c044826d073205e486683d681130fe45fd82ed017e019c00f80890e2a4122008c3f905da024c19e80a119fe388c5d982b51a26004411c86450ed219e421a80c681430bb41fc8093067a02840f482b5071e380205ac0090985028617683f9074205e40498bc500de0bb41fc833d016a028415e84e5209102d617683f907420cf405f864b03c602140d781db0ce9028611c871509021aa482484ef189e404a049c3f905da02fc04980b50731024e04983f905da02fc04d809d8572412419c84e481373804136806716c1024e1fc82ed017e026413180928133422c042409380de0bb41fc80bf0326307c04990490b1600244d08acf024a05ec39a843a81270bb405f83f90326307c0d980170212049435b8d84810b0e6407683a0802b005466980bf216501d6222892e80a70bd41ae403d8d9e014c366401b8012371200ac009002a00ec3be8ac702922f6403790b4802b02fc6a6801502aa006c17a815704d2195401e86d519da05dc58784a322fe102a01ec0bf1a9a024c00a401b817e353400a814f010a346449e4015817e353400a84a50a4202742cd877b16c607544ee84a50035005600480bf1a9a0bd400a839f1352098429191550b0d005600480a1017e353403a877b013202fc6a680a100ea1dec5b183a3148e026c59f817701be128c370803d002a2adc0fa8d7512b5))) (q (ReplayFast.packedGroup 6 0x35642e941538f06337a067c1e50539014e02983150dd2033a078c3df074a0b4c1808b9f10c60b0c5af8f1f0e99039616a815280a7014c17982b8815f080c075405380a60bcc07281fb02fe02ba072c17f16ce03940bf8ded02b6077c283876300a61e04018809900fe0c5489f826912561b8c07888931d4231c4066848f22fe161409c867081cb05fc5b3817f05e601fc02980990142002418a82070f02144418b892b112603c406682ed03c2039407c41e1878e167c66d87990afe098409c839e81e31b8c61c863901e2153c0bb81e0862f081c3c087af227e0f6408582ed1a2a078218ac05d05e705fc01840e5972a151c82380e505e5081e10386e30f46411c189c1e700760b2e165815508090c4651b85ef0cd90c3e0fa8cf482ff173c0bf87d50a0a18dc0e48b9b0f390c3657a8c9882ff173c3ea85051d7218dc0bf8e5a86170be42a54307940a280456a8a14860b2754335405395be00c4029426b8ece09aa17cc03b1c12087a179cb9b0f4504d63ac875f0b05014e179805300ba1ce417c8ed70f32172c09a8cef01f104d676b87390f32172c04b80a1078a07ec1d18b63060a04d4074430587be1e0c7fd8bb085f3017409a8053080e03e2141cd450b220c5a029c05d0e72033409a90810dc603a45b182f901ce0c142cf820719b617643cc8781170e179c075892d125621c4449805303f6044c326870d1fe20a0c02486b11709014e173826100d6261409c805320190c16073872b1c8d0be602e813501d2025c2b380a085e70bcc01882f90b9e172c1b282f285f30bcc1228ed7080e0d92179c24501d60d8404b8d3501ce101c1478ed719b61caa177cb93020d0ba63c085e71905088e19388c480d307ac1114021804235b459f806904550b763b286550ca61dd216dc1e70da50b3e2d2853c8597053c1628d6d02ad0b160f486530d990b062f780a080cf07ac0338ea105690afe0ed85b111990ade3268721056d0af636685e103ce01b215cc00f00b90ade0f586cc856b07cc0f282af83d607dc11142a9829e00ea152c1ed03be2b5a14ec157043d0a5628286b70ac90a163548645007d0a061b485c883e707bc0f9806c84fb122c2788eca84e70a041658b6a84db02a429c426b81da0c4a133c2f5002e11dc65e8157074106f60e081bd0fa5098e042809880e70da4039425d88c223641604257801e2902122cadb019a0d24075421393c2084a039c64500e508fe3288233137108f60e481f30c5d08ee0ef81ed0445013e3be804e80030b54000401d8ebe00720ebc6a903ad08e632989e6834306ec0d0403d82ee00f20bac64902e9019e0338e80846b15d4309401f8aea007a117c575190d08ae2ba84a68077166c01d42238b2a00ea10fc5970075055e0ab803a842f170c01d42158b8e00ea0a7c14f007505560aa803a840f171401d42018c0200ea0fbc5fd007507ce2e0803a83e316fc01d41ef8b7a00ea0f6c5bb007507ae251803a83d3129401d41e7893a00ea0f2c5230075077e28d803a83b71e1c00a8d1083b31e1c00a878e806b1e1c00a8c0680270f9401a40018002004a00ec7590039075e370834683ab1e041ad41cf8b462ffa0e6c781043d06d63c084d4834317c40d0412986ae04a20d9cf9f017d06c60a58c10835b250406f404381c2010a0d5c7810aa900b6016874480d701ac6bd41a99ae602820d3ce0b16c505d6175817483471ac4422419985da222a0c9c6451301060e3568d3e83031c5c3f3417d8d5a121a0bcc2a500fd05b6506808882cb09ac066415d8dda09f20acc519017d052e6bb8b628293158406f41418b3200ea09fc59d007504963c187ae801300243f8412380120be2090c00907b5047e004894a822b002461d41138012085a086c00919e5042e00490008213002484d410780120e12081c009023d04060048e5481f300244d040f180122ff2076c00906e903ae0048a2a81d3002455440df801225c2066c00914b1032600487d8817f002456340a180122a3a04ec00914fd02660048a42812f0024508408980122aea03fc009156500960048ace802315ac155835e801f00240078011159d00762be858303323ee2008c01d002201fc00780970e1e022401880090ca61b34250848f0042005405f803b158e2acc55d8a8f013a00946c3863b0a222304448803d16ae217c49182cf186d0226004801d002201fc0078015012e1c3c05f809900622b1c5598a2b1486361c636808914b205dc2c783f90472047a04dca450b4628ea04cc097001e01fc008870f00120bac05f801500622b1c6c389a101ce02641d1878f1232223404e848f0d9a1b4432a812d12ae0a144bf89e71fed026617583e30092255c36787630caa08542698c6e8113002400a808914862914519901f1b262faa044c0090056334448f8867172600e455990f314d900e680f8ba0805700245638a6f156a08bc516401d8022007477b870f05de193405f87e70d62359c2368b571fb20bd425d8088803b0044177870f0c9a1b3c05f801d1abe01ac7ec8d66804b002405f8ac714da361c04e84e90fd9007632688468023003c05f86e7002200740e6873d10921cec6af8468803b002400789a1001202fc01d8097001e01fc36b8011004a00c400e40258062002400a8ac715662aec6c38a8f05f218ec2888eec803b00e453640118022002437380971566) (q (ReplayFast.packedGroup 6 0x33aa04dc01500a612d4257818a807b1b5c01e81470c9a1c341318030807b014c00a80270002149c4ba8159145a45243b6802b1212243c483891112260de446a8b9d11262e045af88cf0fea06ac08180ab044600f40e081710bce026a055c05318ee02ac4e44103802a015c25b84b90966199c63d875b0c7e18f479b8583105602a42ad40ab80a628b40ac86d704e231dc4d2821915860f6410d80290c9a1c344a38f6f020500f602980150eda241c5af81ab12261fd44848893173a23544ba803d04460ed478b8c3d0602199c055816302d21d7c16a8135082e15fc21183e70be615da111c05312ea1be201ec05312ea05c401e418b9cf615f20b9c6b11e2505c60b88173061100f611185b8804f014c00a8a3d142e3a6c4838b5f12122dd446a86a7004e28c45238949148a0004293822d03be2bd44128bdf0f5a2e3c12085e30e0608dc3ee878d0b3e448410f814f007a24740c5403d8c72290468c803c846f0054381800103be21b45af867d0dae051c36c864d044a23c4384829707e230cc15e821500d108b651e8a171d36241c5af8027061a291a04dc2ab046d009e51e80270d4e285a013ca470cfa00040138fc10136077c1988a408137014c00a876d120e2d7c51d856b1222233c522809b0bce0ba45b78b790556188c2088e4e804f014c00a876d121e2e044848b7511aa241c5238a3d1292291400085270c2a0b3c3ee878d2242009c0ef818b0c72318a013c05302e6291450b88251292169c027824d10821fec5af831b0cfa28dc4a783e7081e08b42b48026859f014c52282a78dae09d40a3428d8a0a1ac42c442758e1a1934131c5050d622e0a0c5c1730cca047413d857881630054204402d802a16aa00cc05321e9000601280190002098a00cc0010572062c000807f011218ec04e802d00a6005404c80bf0212006418180b110c614a442e4019802a14cc2958018805b00040c5808900fe00b4057c6a301d500b6029801501322d8c05f80af005a3254075402d80a60b5416b809d0a6214d405f86db0cc200b41df830910ce247c78a40af80a6026404e80890c7609d405f8109015e2f843334275802a014c05f853305fe0bf479d8f2683c316cc22440d3802a0efc2da80d3016104de00a8707054d000613a8a3503161f7c1678a7914f600040f08a828003014c00a86a1150225543b6890916ea2e742868ea9026e1d7c146822514e615a400086fe826f0054350876d120e2d7c48788e30a4a242445c82d105ae014c00a86a115021db44848ea712aa243c471890716be27045ba8ea9116214345ce8a73066e3c5400a89550c2a15e409b8171187a337c2ef8132866f005475389c116ea3aa42868079112617bc0b5894f044a1efc2f5850f08523eca167c35914690a3600a83bf16f205c4427427580a600540c582750046003c853828d156a051c167832980a6095c86d82d3000e299a146c18b051a09d419480230b4a0054007814704ae0d643ee432b801e2ae2194c05304ea0bce0078ac285e3053c68c82ca84eb32a47208359031601f413a828d8d4245b213acffd002a1db4484890f120e2e4c46a8b7511c62d7c5ea8ea922da18ec28685250d0d01f6029807c84bf14c4331418b84be0ae412f809900fe062c02980cd16c602fc06f828d01d5062e029825f013a0284358850916c602fc33e82750c9a1c3414c82550b4a17bc5d3818b02120f4c662428d82161dba13ac05d04bf097c124c7cf0e2a003c358850504921d443a48605051a2fdc316425f84be28d41ac8a8314f202d40888a7d00a600545408a3512aa2874353852d04ea24245c98a5f11aa2dd45ce8f3905e2000e0018a4a85e3014c00a8a811d521c343268955053206046b3816b004211b417183b7014a206406b8c3c84bf014c2b08e4106b201f45448959143e005435382030a5a242446a8b75173a14bc7548e451e72351c112802d04bd0a66386864d0d62359c39d846d046603840f28b2084ef014c561401580a60052118d0a7185e28a2034c069043e055400b41f18a16346a0f0c00f14f9014e029800f05e502b6021860c80a702b40298024829305244ac40ad80a602b45b1809d046207c403f83371e8e2b7c04c81fb03c2022405085091b7203aa118c05d015b014c86e82f1015a08c42b081f115be09dc51b835904b109de17880ad04623d1c19581e115be24244838913173a21ec5af87f5035609dc6d08e9709fa213418890fd07be0b4c1d28e49181109de83f8a69147e196c3d6829f186108c619b82f0815b07c456f8053146a0d6453c823114f61f7c350876d1212241c4898b9d10f62d7c3fa8f4703c2297c1ef82d3074a30246db8d59226609dc056423180a607c453c8adf146a0ca41188a5e83e31b8c3ea81f0815b0df418181fd015a15ec0b18298865f0d8c747432194f2297c5398a1d0d4e38d20f8c79d03e22b7c37187d51e8e191c57e879d0642335c1978cd8866f1b8c386864d0d9e0c863ea8c7906e20c82197c28f18e21b4c57c822a86571f540f88c788653193438686e30faa3bdc2f08cd90f4a411c2818436835306a45444323a342087a18fc1550402087a18bc4ff08b60c5a18ec7810be613642be43198bbe13f405988a309610c5e0f384ce862b0d8c50e42f380ba0bc602990c8853b0bc400b42078402005a0f0c7830ba505fe30a86730f9a) (ReplayFast.packedGroup 6 0x16bc0ff40a78db21b6c36b829905561ec40b18011037a13f43818225032e0afc49284f70fea029a0cbc1b515ca076c12640538b4614444468607032e056200ac0150631004600a8010800f014c00342ef802a1a42002c05300090ba600a8456850f005414342df802a0b7a167c0150fb9043e029810e8597005422542c7802a0fc215ec01507b90ade00a8524855700545804221802a0882151c0531ff10a6600a856a852f00546d0428d802a2f0213dc01519bd09c600a879284df005464a426580a6272208fc053023d098e00a8b7884b70054155425780a624a2128c01510f9091e00a913e821b0054086424180a6254a11bc0151f9108c600a8240845b014c8554227802a0a8a111c05322a5086602988d2840f005479b41ff802a3bb20e2c0151f05070600a8f32837f00541f941b5802a3aa20d9c0151d0d067600a82268337014c76e418b802a2e3a0b8c01510bd05be00a88b882d700545ef4169802a2f8a0b1c0150f55058600a87ac82b300542bf4137802a15f209ac0150b0504ae00a87ae8193014c06440bf80a602fa08cc0531425041e0298a808207014c55e40fd80a62aaa078c0531595036e02983d4819f014c38040cb80a62ad2055c0150f15028e00a878c8137014c516403d80a629ba01cc6db0bd1009e0298015004e00f451e8ab50072008c0078329214e051c13282268073009c04d89090071026e029803d151200c430a8ab5156e009c5578a3d0072015600a8b75006a34e425c890712262d7c3fa88c719be368427e835f117a20cc36e80550fe615a40e24077842e1b94189403d8062009c01e832b001e01dc0a3800f0d42095c0118e69002a18ec35088d516ea2d14137801505f501de02982f30079019600a86db0f1a09ec3324057802a1a843b6890716be243c471890900ae0ec460d4057802a2dd41d786a10c76149428687bf0b6e25ba01ec065007a009c80f800104b2242446a8b75173a015c2b68a2e80af00f4032802704b224245ba901f11aa2f5448987f5120e2d7c48788e3000201dc00a863b0a4a04dc02b801516ea3aa450f8cdf1e2a1efc1af84db033901de51380771e290196032803d004e407c0008b2b147e026c0518a36814b00543b6890716be06d411283bb1835028e00a8a33148e1db448788e3120e2d7c2928a1712122354736894919be1efc0af83bb048234645bc83d915ea167c2d482ed03be0b2c1898ec500d9026e1bc803d004e28fc50b901f148e1db448488d51cda244c3fa890716be14345ba89490c2a0004293911922420c441ef8f890af1019601e80271482051c118403d80a6009c55e863b1596407c0008259036624244878907122623545ce8b8111c62d7c3fa801500a62af451691491cbe12dc31d8525026e291430a8527007a337c548403d868623bc36f83b3058e1fcc605809b02320942013c0310116009a00dc053003500ae0298a90804f0054029802b007a2ab44bc8ab71596009c0008527145e052c1018e9b121223545ba8ea903b63ce41718899015633aa01ec05300562adc5658027145e0a9c4ec403383da077c191862e8057014c00a8033004e19f4000802b12ca2ad451280a5044e247c492886717261fd43b6869f01960194529803103be14144b18331007901961f28064807b0bd40f681df014600f2065ca67204e30c41238c08814b014c55a80a50157032403d40a580a60a9c55a407b8dae051c028c64d0e1a1ac4156402b806600c4013800100560a9c03d86a7143e01441db8a1907ca34ac652407b8eda25ec484405183da077c358850512c6014401e829900f6028e17c815502ae1c643288b8c80f70054890878d05de247a015c053000207b40138159145a452401581b3060a1d74051402b80a6009c015800103da1b5c13b870d056e0b1477b8177040e033a01ec6b10a0a258c0b9854d009a04ac11f80da8067014c0138001007a2ad455b8a2500f643dc0188053156a34e448f8b930eda1a7c48c8b5f035624943fa888d17ba219c33e85270c2a14144b18a890a2217bc2b4809b0066169c303409b80aa07fc16389890612107416b81c51fe6035a019c053002a1db455a89650a2217bc4a78569204e026c2d480330afe091c0b0841c8137005477c87030bde0aac5ef8511035625941268c53103e134426f8ab10042029203dc053002a2ad44b2867d0dae051c04d869f151214442f780310a0a43dc055807b097212cc71080348157094c512827103fe0b340788ef714cd01ee00a85ef0a220a8436e816b0b5223a448c869711e201ec303409b80a62ad40a3870d0c9a1b5c3b6890916ea1b3c01a85a3051a2a8a01ec027000200f40a5809a8147111481e825a8137014c5658a2f1d36242402bcb7511aa2e742b6403d804e0004293803d013602ac34f86a7128a00c430a850512c60edc69c891f1232249446b886717ba2e4c5af888d0fea06ac07e883310a6032c051810300ae07142b481a8819709c41028c0b1fd63aec065903b0cd103f600a81ab0cfa207447881070e1a287c28885ef1df2253c2b48fb117be0aac38483d91436137c57980a58aba029407e4103802a214c45d8225014616a40df81610ae614442f7857e81570054453409b80a600f401380010a4e25d40ac8a2d229206cc3b683050eb61d74484825b11aa2e7444989cd02de026c0cd82e31132)))) (q (q (ReplayFast.packedGroup 6 0x1032001c00314ce2594813901f017b1db464b8909122603845ba87f51ee602c663b805789720a82001c00312d229a483f8a8b203e0e9c3b68c97017a242448380e1028a2dd45af83af1ee6253c36c8578800718ec350876d1212243c483891311aa2dd44718b5f0fea2f5403289c1056e015c001914a80af1a843b6890716be18ec48788e3056e270448488d516ea01945ea89130fea035c001c057000602c40a9802d01c30f7c11840b1950e0e9c1ef80b102fd035e00086a10eda241c5af863b121e238c4e0890911aa2dd40328bd50a1a298413d80a5005a077c1dd82630b3e31bc89b40d183a60002063c5b507620762061ca6914aa0fac16c8b5f10da093c163818b037e19ca05ec3a70eda325c4848907122608c42d98b7516be1fd41d78d59191202c421e8414816f0bdc00040ad8b4e16a4112813b1096089a04cc1ef0dd60c5a029c3ef00a500ae2b4802a810b015403cc26103e5018e152803080ab0c7c1578016804f1c3402e4001804e364c00040278132021400040138dc210143a6400396ea3694791802c8003000c15c80008007004c0018000802703940184003801e4322000c079016e009c03c8013000202fc04c809d0142042c77a4001804e01e402a8013003219f40008659000616942b0810e800707c451a8a7312aa292c00182d10bde147437b83e510ce05ac0ee8ddb0411009e03c80b500c6015400080270d52191428281d7030600fc08283f717f61c7a031c07900c602d204fc223011f253c0154063802601e4013805500c60004282818301c21aa43228769045e02f406180c71bd60a140e3812f026211e434c8695065a1c0c0db85e302c602da031c92b16ea018c03e85a52231018e0318a3480f300040bd80558026009c0008055017e02645b1810900ba191c37080a10bde144412e809d0b4a246c262870312321b34446848f026d019e3a0816280ab004c013800104ba399412e90dd04ba01f412e916f04ba185432c8055098a2ddc02040378ade1a944fd400392aa000a009c0270002004c03380bf01be02645b18079013e02b40508097011e055401b80cd05da045476281f301a101e603380990002004c01380bf03f601e44428b630d52141406b859f03e6047c1ef8f4b0e060b0c24f40d78a0a02fc03c892b110a2d8c1ef8d5920de178c78040d182aa08043548645063e050421f8bed006a1842056c09f0e321aa4322850501a2035c05640d1830203ea056c5050e321aa4322804d02fa2fb4056828900da053c15480d1043d027e04f81c702aa080404786a90a0a060c11e862f05ea2f140f781f31d8a0fdc0698253095204fc7ef81e481f711dc0f240d7851207ca069c28b04e5027e2828183013d03460fb84a8813f19140c086a90c8a084c1334067804e004c033800080d305ec05a406782f6432401ac6e104e9004e013800101ae027c01a80bf01be02645b18089013a02842848013019a017417686470dc20bc40338f1b022a005c762867103e6079418f403581ae437406b8e6501ae432406b916f004e000404f80d700fa196437080690c8e3c6c01a804080d3185402aca7300aa0cbc50e40358dc2019c00b8201006901063b68561205d00d6178890917262dd40a48041006a0f642cf867103ca01a202ac0551211027e06b80b701ae009c30a80fb0132022404e81fb017e01e44958885075a0b4c06f80d301a20f7c64480b1082e062c383809e81f7035c01380010a0a1adc07d80198032041a07dce65224200048a58079110a24ac05a83df1ab2322420a85e30e060b0c11e906081df29a41978a1a81cb097400040d78002097401340af8e1a0ab2056c29b1276386a031c10700f2297a013c02500620004008c18f00b9000601382b9015a02bc34f802716c6004404c807f017e037c000810900c607ec06b805d0c9a1c3439d85e1046603ba06bcb6301ae0332056c027015e02b403f40d780ba037c05f83ab0a3902be0578027017e01fc04c801101d609bc36b827500b902be0138b63013201fc05f80df011218ec05080af019a042c168801304f2144c4388c4508ce03ea057c02716c6037c05f807f0132042403180af0142022431d81fb0022000429380e50bde1444075820304de08841c086d9024a16a401c82e3039a2064496893310ce31140b887f5187a119c16b80d7025213f2092c1d9051a247c48c82d505ae219c79d888d04e20c2208bc653045503960ef81ed014d02be013805c814f0c7c17882af0539018e169807907be221449581251e9605843ab80b109c20a7c101820509b5014e2fa81248023009c15c80110192009c05f810900fe02b40728001004e01fc5b180c9002202b434f80bf01d2026400480a102d635640b180cd03f61c0c031819d123201740b1870302560f6433e864d048e095402980a6815b02bc04440a782b60bb403b82f104ae3b141cd806d030e01a401d81e903d602b2008c0c9004e02fc0848b6301d2026403f80df001202840088089014e03964958b7500f6028a053c089014200240648b6301d202fc6108d590e0607ec031826f01d5018e36b819100b9004631d8011125a24ac4998c4516ea1fd42338197043a13f41f3870700c63fa2008c63b05560a640b5825b014e004424a826f033a045c429891f124a08140fe82c9188a1fd4099841d08ca177c0de80e50a2a) (q (ReplayFast.packedGroup 6 0x173480183c904ea1d343a9820b028e1c64315862100b605447e183d9036d025600080e705ce172c0968f5f0792255c15d401f80022b6c00182e704b224244838b7516be02942cf8feb0ba2173414383c104c20e645b58095073e06146c0801f0455029600180d120b617bc177409f80f200c4001806b010a4374016c09f203e44248b781ad04b20b3c13183bb1212243c483827f11c62d7c0d5802d22d5027e80f85a50b4e255450e8a79062a29ec1c08221014902160008d35080e0a3c1e180c281071374558403b80020b9c01d407980060154018807921ba2b6c001805501061ac40b2808d010a0a9c167408d811a1584818408d943a1a9c53c40858b3e000c02a83e50a0a1db4483891316be1fd40b581610bc61c0c317823d0372106c161874d1a324322041c00115b6000c173901f04b2242446a8b75011a076414383a305e2020c5e8877303ca0212046c00105ce167c046803b85e2020c01d408d9562051c853825f14f901e600180550062442403c806b80d6000203cc001000609644848b75013e076414383a305e2023403c8772813f000c2cf90c9011b020c0f280a680d71ac4039803f07ee0e2202ac00101ce077c6378549042a085c227806d0792082c0ab806a8077079401d805503ce07e2041c00105e209a44d486551ebe1b9416d400380060d9400191090002000c04f8003221200040018adb05ca023419f80e71a6a101c4bf820b01060a8c06d904f05621aac01886052095027e19f82108123000406c8fc302610236046824500050236001833f00620d94022910880c7178c11e404580020b9407384071a6a01144bf8219051e0a8c0f1905500da077c0e48505066a18bc0468cd480370d8c04d400380c6006403180030036027c13b408b88020b3a043cc930001018e0018031011602f405a8091017a018c018850521921b5c31386e10176021c06380aa8177346437086d7047a178c8a58f731f6202ea067c0010c8a27e2048c031000609d405e90c8811b02440468234818f0b3c48f891902962e4c5af894f035102f600080630062141400186b102f6258c175809f017a066c063804d01da05cc22c8cb5019d031e00080c305220a4c4f440c380023fac2e5806c817b0004001803100c6027c019817b028e1414358896305d6189c02d804d01da05cc0c9876910ca14fc13583a3014615a448c8b5f060d016e00085050d62258c175817b01621d343818719038e030c05e859f00b502f600080d10c5e082c2f180bd13d1030e00081c71fd6172c317806d0bc606bc0c480bd8746028c7ac80bb923e2adc5c981a68163000407385050d62258c1758f851fd60b3427c80d08067000428286b112c60bac0ef81ed121a034463785430176082c076803308b201247ad8201051636ba04fc09f04ea0004386864d0a0a1ac44b186e51a32243439d8181045640b204fc00103be243468c827480c700c4001803d00c602d2043c5a506422a0a031c00100060b9401885050d6201cc1b4803f047e02340e38389020a0f6466a81310c5e03642cf846d0306381469e81470e06016e1678ddf029500f600082e50a0a1ac401e804d02e63b340d180571fd614ec2a08f8520061da4346874c80af000417285050d620344328823308ee0694114862f13e22fea01ec00102f60b94358803c80a70004358864d0e1a1cec7028255046611b4831815b010e11d42a4403d81ce0da411f897e802f000422e80e71ca215340ad866f00b603fa001c003001e09dc0018017007a00c4007825d013e45ba01ec003001e014c00b825d007a000a029c003004629ac2008c96807b008c5358557192d005e12c8003001e051c4848b751155000e00180fb00f9000e00b8003007a2afc53880531506169464b86a5145d014e51786a5192e168c12e8aac807b000c01e810304ba45ba01ec017007a015c029832f1451015e02b803d002e000c53581cf00a60cbc12e8a2280a70f7c4848907122603845ba8b5f0fea3dcc3f68e9700a60acc63b84b9195500f600b80030cb200f402b8063065e02660208a1c80c70f7c1d38909122603845ba87f5198a3dcc3f689550161015e00b895114be03bc50d85a50a1624244838b930d4a098c16788ad16be0ee41dd8e9703560a5c0528333008e12dc416826d028500f60c78002802f000c0188017157e29c401e8a5d0c4e0b648928a2e807b004c5624017807a005c0318a7b0c4e00c430a80030cb2289c02b85610185015e53489691232220c2f680c71ee63dc402b403d80c6432400b80630006010c3818251125a21c45c980410079010e00086e10c8e0b14175876903ca083c35b8674802f018c8b780170d4a00c400180131451005e0188003017a004e00085050d6e191c37080991afe057414a867508a201b410780dd03ca0ad40218017041a004a05ec0030cb244ec05e406380c6000a05eca6b12da02f2081ca6920fe2a941d3814503823eba015c02b023103ee00180d784ba00c204fc6a5145100f653d86fd033d000e0018103007a03c406586a10eda241c5af8d59013e178c116827700fa00040ef81ed047607a42c885468007000c549919500062adc55f86a10eda242446a8a71192e241c436859f01ad03960008c6f01a2141405d865508563ae476587350481035e0008abf0d4218ec5498569142a039c59d854d061e) (ReplayFast.packedGroup 6 0x18ec5b181fb07be03ac3518381044200a404b80a1001217bc4a78fb11f5e24b449986d90b5231140d0824d08ce13f2004c003005201340758009002e01fc015809d03be07b415785051d96029468c8eb90e8e0392014c003000e03ac004861503f601fc5b181110052006c0508045013a19ec015c007001e000c050850901121a8c31d8b6303c208840fd802b023e3ebc3f687050bf2247c49089190686043416f88a505c2177c0908493088e10ba015c003000e003c04486a30c762d8c0f080a104420e042da824d005617e42fb84fc8057003c003800301121a8c31d8b6303c20e042da8225114202842848d59125a24ac29888d7188a043472f846705c200bc249885a8053001c001808901d608841ef83a7019a0914089805f10de21c4382887b110e063467440098006003c00381fb16c60f7c1d3808900fe18ec074802501d61a8c1c082210012025c2ed90ed03860d844438885057a235c5ba811d04850026003800303f62d8c07481cf03be00247d7859f01290066005805c802f000c02e400f8006037a003c0bf0007003c00b8069000e020c00b80b5001e005c02680030032012c018400f801e001c0308017006e45ba007c029001e001c00b825d0ae2013a014c18f001f407c003c007002e2cca003c00f14fa035c003400f8196063c003400b807600b402082f1023600ea003c007002e00aa003c00b0046005c001800f00de051c0038d3b0115002e00b80b500a600cc0148147002e0d943b6890916ea028c1d1890716be0b3c2cf804d0016000c02081730346111402b8ac5009203140fa830480a700a40a3801706ca0b3c20080338052051c00b8365059e167c005800300ca00cc001800b0052051c00b83650eda0b3c2cf8065120e2d7c0298ac480cb077c04380bd0182193c0ab830a80a7295c5538169151900a600b80b50006002c00b8019009a00a4025c64d0e1a17847f580d103460082014c0c90c9a000c00b86b100a602bc076804a80330004001400b8016008c00b8003001e001c1a980190016003c0a380170006001c1a9825912122dd405183a311aa429c020804903ea19940bc400b8196002c8538147002e0d945588017012601d2005c017016a000c00b804d0062002c07680cf0b3e00a4025c6e500e1002e0018001002e0d9412c803112122354449804d0082002c17482630dae0e8c0148feb04c2072c0cc839f0c721d8c3298655018602c43888139017207d43688549091e111409a86670495002e18d80030002005c1b28259018e242446a8bd5001500a628280d102ee1014389827c801716a42d3859f16ea2354293801700060de40bc80d10c76074403282e31132145c0b7807d0016012c80786670dae07d40bb80810051000602081df00ee0bc4047809f12ae0002067c01701da0d94001804105d2098c36b83a301863d5c5b589570091032e00b80b480eb0b3c3b6859f121201d42a140c7802e05b2062ca890bde08da00bc017000601bc018400185060002061c2dd000101ce0398000818336cc00040bd869e000205bc0b7024d02ee0ae8000816308e400040a9880e0002053cb85000102964868000813f1dcc000407180e2000204dd003000102660628000812b31bc000404980920002047cf5f0001023676f800080fb02dc408405b92fe0002023c0e7000101061738000805b0f04000401d8786000200dc369000100660a3855705d1005e00d801d002e006200ec01b002e4374001801b00621414023802d003a005c32c804100b5011e00086b70c8a033c0c18bed1ebe01b407180ff029a011c3868914808f00043228bed1ebe1adc06780791229010656d811100c215840238041151501e600086e10c8e3c6c0ae8fe0808f02dc2d2850b00060de44848b93115a2dd4449804680c328743528a7a80b700b400d8003003a2b6c00b86590eda241c5af805b14963bec539405b816e1db4484889316ea22b45c9811100060de428585a5008f0f2c7e88cc504fe07141508047096e12cc29c820701520352016c0310006006c00e802d00b62a4c55f8979145e297419780c10e06010c562405b80c2000c00d8031005a141400e8adb0d6e005c02d916f0d4a0262016c6b70c8a033c016803b83e600ea030c003003600c4282801d15b61adc00b876d00b7000448987f5120e2d7c0018adb00360b9c0b283e502d605842f18703047a2f143a682c301a610541d18632809f288c3528aa4805b000435b8bed13f23d7c036814f01c603fc48a401d800205d45f682808037007403e801d0196006c04d8e9b120e2d7c078800300aa00b40428265011d00b6000800300aa039c00e80cb0036026c74d890716be03c417380fd0bce2dbc132836904ee091c4bf401f800207b40ef8c6e803b00c4001837900f2027c56d801f005a25e455b814b034e2a0c484890f0a1616942b08b751126238c77182cf038a0a9c36c8039157e06c4193889d0c7620b4165816f08520072016cadb005a013c153808d059d013e56d85a5143a29e45258a731d360f942b1401f8002027c56d80790062000c073805b203e096400f8909121e25e455b8a2f14ba2afc46a8b751702238c31d8e6d189a06c402784df11ea02542e683c90e1607d403040958002039c2e5854d0792111430c405b8002039c04f8adb0062141400182e70d6202c44b180951fd6))) (q (ReplayFast.packedGroup 5 0x2447db846d164d00260128001800a05ec00182b90006000404b800516c6002400680cd1a76042c05085ef0a2203d477d892d10e22f7435883250aba086c23180270d35002600180090032000c003800f16c6000404b807f0a4e07ec0048615074e0f7c00680cd01420d2c437887116ea21ec4968f73104a1fb4674894f0db2059c2bc400d801200f4002400981f2000600182b9000601740048001003e0014386801c8013000c003800f0002007c5b1807f03f60e9c1ef8009019a048c05085ef163e3bec7d78fb10c7a18fc49586db10f602b2004c00100360112000c00700062d8c00280e9019200042d185e7001203347df86d700a20172004c00900d60012000c00300020026001800703f603240748b63000a040403d8fb0800b000c15c800316c6001400680110012027400980a100ba001c00786470bde169428586590d6e14145f680bb00f201b4381815f12363be403383b912560a8444984b3026d004e00480248023000c003800d16c607ec004809d0b4a0b047d7400d800600340048030801b000c0028b6303f6002400b802501d600343818c89125a21c40098112801b005c02180048013000c00880058006001c0078b63011201fc31d800906f2028401785110bde001404e85a501d61a8c1c0822103c200ac006892d12562f745ba88931fa207140d981370072016427e88a5032a1244232855c801b001c00780030b4a02842f78511011205ac13d894f039a125432e88a3123e2464086888d0366003409b4005800600bc004808900ba003c00180a116c617bc288837900fe18ec07586a3044200140108ef900be24b44958931019a31140b888930c86410c3408467016e0054042813d01ee0fa404b81bb100d0086001807f000a02845b185ef0a221c0c00e80330b3e3fac01686e704c2027c5e6813907b205647a8894e803b0104023801d1fd61734016809b0bc2098404c80a90051007604a815b15e600840428184800b000c003807f16c603ac050804101d2168c07c8037000a023438183a30d2d001600180eb008201fc0238037011a016c00e8004806f000c0078b63067e006c066810b02d2311c2a94033800e00ec41287030e0a1c1c01b8033015500de003800f0b52169c019824d006d00ee00180a10bde24645af824701a100de0018007012e02842f784fd03aa0fa40dd80f312623d6440383a3027226a406840338dae05dc068402f80060024017803180ba002c012400180020172017c0030012006400180090142015404b856701d10036059807d001a1242015ce970e0a24b44958c4511260c7434040298da2061408b40098006001c007808900fe) (q (ReplayFast.packedGroup 2 0xae4001800700020014004800d001602745b1810b01420a9c23f400d8006003c0008005016a0094124800d16c5003e0038001000a0a9c012400b800202d4003800300120014153805d0006001c002850500462d8c005827503f634640318fb0801b000c00380050d62029c00d807300d608fc01f81fb038e) (ReplayFast.packedGroup 0 0xc02e8009000200d400240018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458539 : (runProg 6 (evenMask 217) (s2458539,get4 s2458539 0) p2458539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h53 h58 h59 h64 h84 h96 h100 h107 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458539 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z4018,Z858,Z858⟩,Z1579,Z2412⟩,⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1841 100),(R Z2615 u59 59)⟩,⟨⟨Z501,Z3840,Z501,Z501⟩,(R Z1291 u58 58),(R u120 (R u100 Z2049 100) 120),Z2804⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1452,Z2300,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3425,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,(R Z4039 u84 84),Z905,Z905⟩,(R u1 Z1644 1),Z2464⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3661,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1122 7),Z4139,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,Z2649⟩,⟨⟨Z555,Z3877,Z555,Z555⟩,(R Z1345 u59 59),(R u121 Z2107 121),Z2844⟩,⟨⟨Z709,Z3962,Z709,Z709⟩,(R Z1480 u125 125),Z2330,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3505,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z953,(R Z4058 u53 53),Z953,Z953⟩,(R u65 Z1685 65),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z408 65),Z3737,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1158,(R Z4159 u53 53),Z1158,Z1158⟩,(R u70 Z1941 70),Z2733⟩,⟨⟨Z599,Z3903,Z599,Z599⟩,(R u32 Z1376 32),Z2161,(R u120 Z2899 120)⟩,⟨⟨(R u32 Z755 32),Z3980,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1512,Z2359,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3560,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,(R Z4080 u107 107),Z1039,Z1039⟩,Z1744,Z2560⟩,⟨⟨Z457,Z3787,Z457,Z457⟩,(R u57 Z1235 57),(R u7 Z1978 7),(R u120 Z2780 120)⟩,⟨⟨(R u6 Z635 6),Z3923,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1392 32),(R u44 Z2226 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z811 1),Z4000,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1539 32),Z2381,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z4024,Z868,Z868⟩,(R Z1584 u96 96),Z2424⟩,⟨⟨(R u71 Z309 71),Z3617,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),(R Z4125 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u100 Z1849 100) u108 108),Z2624⟩,⟨⟨(R Z522 u107 107),Z3859,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1295 u58 58),(R u57 Z2067 57),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z682,(R Z3946 u84 84),Z682,Z682⟩,Z1457,Z2304,Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3443,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z919,(R (R Z4043 u53 53) u84 84),Z919,Z919⟩,(R u1 Z1653 1),Z2475⟩,⟨⟨(R u1 Z373 1),Z3690,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),Z4144,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R u120 Z2674 120)⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,Z1349,(R u44 Z2118 44),Z2849⟩,⟨⟨(R u71 Z721 71),Z3966,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2339,Z3231⟩⟩,⟨⟨⟨Z141,Z3515,Z141,Z141⟩,⟨Z972,Z4063,Z972,Z972⟩,Z1710,(R u121 Z2522 121)⟩,⟨⟨Z417,Z3756,Z417,Z417⟩,⟨(R Z1186 u56 56),Z4166,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1949 70),Z2742⟩,⟨⟨Z609,Z3907,Z609,Z609⟩,(R u32 Z1380 32),(R (R Z2167 u108 108) u122 122),(R u120 Z2906 120)⟩,⟨⟨Z778,Z3984,Z778,Z778⟩,Z1517,Z2363,Z3293⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3568,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4084,Z1048,Z1048⟩,(R Z1768 u36 36),(R Z2566 u58 58)⟩,⟨⟨Z466,Z3810,Z466,Z466⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2784⟩,⟨⟨(R u6 Z644 6),Z3927,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1404,(R u44 Z2233 44),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4004,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),Z2388,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z4029,Z889,Z889⟩,(R u32 Z1590 32),(R Z2433 u107 107)⟩,⟨⟨(R u71 Z313 71),Z3625,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),(R Z4130 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1875 u5 5) u53 53),Z2636⟩,⟨⟨Z527,Z3863,Z527,Z527⟩,(R Z1317 u122 122),(R u57 Z2076 57),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z694 7),Z3950,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,Z2317,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3467,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z4048,Z937,Z937⟩,(R u65 Z1670 65),(R Z2484 u108 108)⟩,⟨⟨(R u1 Z383 1),Z3716,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),(R Z4148 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1914 6),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R Z576 u108 108),Z3885,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1356,(R u44 Z2128 44),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z729 71),(R Z3970 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,Z2345,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z4069,Z977,Z977⟩,(R u100 Z1722 100),(R u121 Z2529 121)⟩,⟨⟨Z437,Z3763,Z437,Z437⟩,(R u57 Z1220 57),Z1958,(R Z2750 u125 125)⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,Z1384,(R u44 Z2175 44),(R u120 Z2910 120)⟩,⟨⟨Z792,Z3988,Z792,Z792⟩,(R Z1529 u96 96),Z2368,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3575,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4089,Z1057,Z1057⟩,Z1784,Z2583⟩,⟨⟨Z474,Z3818,Z474,Z474⟩,(R u121 Z1258 121),(R u71 Z2003 71),Z2788⟩,⟨⟨(R u6 Z651 6),Z3933,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1422 u84 84) u96 96),(R u44 Z2242 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z837 65),Z4010,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1552,Z2395,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z897 u84 84),(R Z4033 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,(R (R u32 Z1611 32) u64 64),Z2439⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3635,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1113 7),Z4134,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,(R Z2644 u123 123)⟩,⟨⟨Z538,Z3873,Z538,Z538⟩,(R Z1321 u122 122),(R u57 Z2083 57),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z701 7),Z3958,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),(R Z2326 u125 125),Z3200⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3488,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z947 u84 84),Z4054,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u65 Z1679 65),Z2488⟩,⟨⟨(R u65 Z399 65),Z3722,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),(R Z4153 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1925 6),(R u100 Z2687 100)⟩,⟨⟨Z580,Z3897,Z580,Z580⟩,(R Z1372 u123 123),(R Z2142 u58 58),(R u120 Z2892 120)⟩,⟨⟨Z739,Z3976,Z739,Z739⟩,(R u32 Z1496 32),Z2355,Z3257⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3550,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z4074,Z1032,Z1032⟩,(R u100 Z1730 100),Z2541⟩,⟨⟨Z450,Z3780,Z450,Z450⟩,(R u57 Z1229 57),(R u7 Z1971 7),Z2770⟩,⟨⟨(R Z627 u69 69),(R Z3919 u107 107),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1388 32),Z2183,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z804 1),(R Z3996 u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2374,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3589,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4116,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1829 100),(R Z2592 u122 122)⟩,⟨⟨Z490,Z3830,Z490,Z490⟩,Z1270,(R (R Z2034 u36 36) u56 56),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z667 70),Z3937,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2283,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z849,Z4014,Z849,Z849⟩,Z1573,Z2401,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z4021,Z860,Z860⟩,(R Z1581 u96 96),Z2416⟩,⟨⟨(R u71 Z302 71),Z3614,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z4122,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R u100 Z1846 100) u108 108),(R Z2616 u59 59)⟩,⟨⟨Z503,Z3841,Z503,Z503⟩,(R Z1292 u58 58),(R u120 Z2051 120),Z2806⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1453,Z2301,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3427,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,(R Z4040 u84 84),Z907,Z907⟩,(R u1 Z1647 1),Z2469⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3663,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1124 7),Z4140,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,Z2651⟩,⟨⟨Z556,Z3878,Z556,Z556⟩,(R Z1346 u59 59),(R u121 Z2109 121),Z2845⟩,⟨⟨(R u71 Z714 71),Z3963,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2332,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3509,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z4060,Z957,Z957⟩,Z1687,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z409 65),Z3739,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1163,(R Z4160 u53 53),Z1163,Z1163⟩,(R u70 Z1944 70),Z2736⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,(R (R Z2164 u108 108) u122 122),(R u120 Z2900 120)⟩,⟨⟨(R u32 Z758 32),(R Z3981 u84 84),(R u32 Z758 32),(R u32 Z758 32)⟩,Z1513,Z2360,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3563,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4081,Z1041,Z1041⟩,Z1746,(R Z2562 u58 58)⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,Z1237,(R u71 Z1988 71),(R u120 Z2781 120)⟩,⟨⟨(R u6 Z638 6),Z3924,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1393 32),(R u44 Z2227 44),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z821 65),Z4001,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1540 32),Z2382,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z4025,Z876,Z876⟩,(R Z1585 u96 96),(R Z2429 u107 107)⟩,⟨⟨(R u71 Z310 71),Z3619,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1097 70),(R Z4126 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R u100 Z1850 100) u108 108),Z2627⟩,⟨⟨(R Z524 u107 107),Z3860,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1307,(R u57 Z2070 57),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z686,Z3947,Z686,Z686⟩,Z1459,Z2306,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3445,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,(R Z4045 u84 84),Z921,Z921⟩,(R u1 Z1655 1),Z2477⟩,⟨⟨(R u1 Z376 1),Z3696,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1130 7),Z4145,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,Z2675⟩,⟨⟨Z567,Z3882,Z567,Z567⟩,Z1350,(R u44 Z2121 44),Z2850⟩,⟨⟨(R u71 Z723 71),Z3967,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2341,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3517,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z973,Z4066,Z973,Z973⟩,(R Z1715 u36 36),(R u121 Z2523 121)⟩,⟨⟨Z421,Z3757,Z421,Z421⟩,⟨(R u120 Z1193 120),Z4167,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1950 70),Z2745⟩,⟨⟨Z610,Z3908,Z610,Z610⟩,(R u32 Z1381 32),(R Z2168 u122 122),(R u120 Z2907 120)⟩,⟨⟨(R Z786 u96 96),Z3985,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1525,Z2365,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3570,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),(R Z4085 u53 53),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1773 100),(R Z2567 u58 58)⟩,⟨⟨Z468,Z3811,Z468,Z468⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2785⟩,⟨⟨(R u6 Z647 6),Z3928,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1405,(R u44 Z2235 44),Z3052⟩,⟨⟨(R u65 Z832 65),(R Z4005 u53 53),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1547,Z2390,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z892 u84 84),Z4030,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u32 Z1608 32),(R Z2434 u107 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3627,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1103 70),(R Z4131 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1876 u5 5) u53 53),Z2639⟩,⟨⟨Z528,Z3864,Z528,Z528⟩,(R Z1318 u122 122),(R u57 Z2078 57),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z695 7),Z3951,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,Z2320,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3469,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z4049,Z939,Z939⟩,(R u65 Z1673 65),Z2485⟩,⟨⟨(R u1 Z385 1),Z3718,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1146 71),Z4150,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),(R u100 Z2681 100)⟩,⟨⟨(R Z577 u108 108),Z3886,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1365,(R u44 Z2130 44),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z730 71),Z3973,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),Z2346,Z3245⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3545,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4070,Z1004,Z1004⟩,Z1724,(R u121 Z2531 121)⟩,⟨⟨Z440,Z3775,Z440,Z440⟩,(R u57 Z1223 57),(R u7 Z1962 7),(R Z2751 u125 125)⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,Z1385,(R u44 Z2177 44),(R u120 Z2911 120)⟩,⟨⟨(R u1 Z795 1),Z3993,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u96 96),Z2369,Z3302⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3577,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),(R Z4113 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1798 u107 107),(R Z2588 u122 122)⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,(R u121 Z1260 121),(R u71 Z2004 71),(R u120 Z2790 120)⟩,⟨⟨(R u6 Z653 6),Z3934,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1423 u84 84) u96 96),(R u44 (R Z2245 u36 36) 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z840,Z4011,Z840,Z840⟩,Z1553,Z2396,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,(R Z4034 u84 84),Z898,Z898⟩,(R (R u32 Z1612 32) u64 64),(R u44 Z2442 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3641,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1116 7),(R Z4135 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,(R Z2645 u123 123)⟩,⟨⟨(R u44 Z543 44),Z3874,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1322,(R u121 Z2096 121),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z703 7),(R Z3959 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),(R Z2327 u125 125),Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3491,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z948 u84 84),Z4055,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u65 Z1681 65),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z402 65),Z3725,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z4155,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1935 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z590,Z3898,Z590,Z590⟩,(R Z1373 u123 123),Z2148,(R u120 Z2893 120)⟩,⟨⟨(R u32 Z745 32),Z3977,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1497 32),Z2356,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3553,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z4075,Z1034,Z1034⟩,(R u100 Z1731 100),Z2545⟩,⟨⟨Z451,Z3783,Z451,Z451⟩,(R u57 Z1231 57),(R u7 Z1974 7),Z2771⟩,⟨⟨(R Z628 u69 69),(R Z3920 u107 107),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,Z2188,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z806 1),Z3997,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1535 32),Z2377,Z3317⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3591,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4117,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1832 100),(R Z2593 u122 122)⟩,⟨⟨Z493,Z3833,Z493,Z493⟩,Z1274,(R u120 (R u100 Z2043 100) 120),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z668 70),Z3938,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,Z2289,(R u57 Z3106 57)⟩,⟨⟨Z850,(R Z4015 u84 84),Z850,Z850⟩,Z1575,Z2404,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,(R Z4022 u107 107),Z863,Z863⟩,(R Z1582 u96 96),Z2418⟩,⟨⟨(R u71 Z303 71),Z3615,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),(R Z4123 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R u100 Z1847 100) u108 108),(R Z2618 u59 59)⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,(R Z1293 u58 58),(R u120 (R u100 Z2054 100) 120),Z2823⟩,⟨⟨(R u70 Z677 70),Z3944,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1455,Z2302,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z35,Z3437,Z35,Z35⟩,⟨Z913,(R Z4041 u84 84),Z913,Z913⟩,(R u1 Z1649 1),Z2470⟩,⟨⟨Z368,Z3670,Z368,Z368⟩,⟨(R u7 Z1126 7),Z4141,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,Z2656⟩,⟨⟨Z561,Z3879,Z561,Z561⟩,(R Z1347 u59 59),(R Z2112 u107 107),Z2846⟩,⟨⟨(R u71 Z717 71),Z3964,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1482 32),Z2335,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3510,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z962,Z4061,Z962,Z962⟩,Z1693,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z411 65),Z3746,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u32 Z1168 32),(R Z4161 u53 53),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1946 70),Z2738⟩,⟨⟨(R Z602 u5 5),(R Z3905 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,(R Z2165 u108 108),(R u120 Z2902 120)⟩,⟨⟨Z761,(R Z3982 u84 84),Z761,Z761⟩,Z1514,Z2361,Z3291⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3564,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z4082,Z1043,Z1043⟩,Z1760,(R Z2563 u58 58)⟩,⟨⟨Z460,Z3791,Z460,Z460⟩,(R u121 Z1246 121),(R u71 Z1991 71),(R u120 Z2782 120)⟩,⟨⟨(R u6 Z641 6),Z3925,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1394 32),(R u44 Z2229 44),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z824 65),Z4002,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1541 32),Z2383,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z4026,Z878,Z878⟩,Z1586,(R Z2430 u107 107)⟩,⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1099 70),(R (R Z4127 u53 53) u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R u100 Z1851 100) u108 108),Z2632⟩,⟨⟨(R Z525 u107 107),Z3861,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1309,(R u57 Z2072 57),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z688 7),Z3948,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,Z2311,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3446,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z924,(R Z4046 u84 84),Z924,Z924⟩,(R u1 Z1659 1),(R Z2482 u108 108)⟩,⟨⟨(R u1 Z377 1),Z3708,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1139 71),Z4146,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),(R u100 Z2676 100)⟩,⟨⟨Z574,Z3883,Z574,Z574⟩,Z1353,Z2124,Z2858⟩,⟨⟨(R u71 Z726 71),Z3968,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,Z2342,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3519,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z975,(R Z4067 u107 107),Z975,Z975⟩,(R u100 Z1720 100),(R u121 Z2525 121)⟩,⟨⟨Z424,Z3759,Z424,Z424⟩,(R (R Z1210 u84 84) u96 96),(R u70 Z1951 70),(R Z2747 u125 125)⟩,⟨⟨Z612,Z3909,Z612,Z612⟩,(R u32 Z1382 32),(R (R Z2169 u108 108) u122 122),(R u120 Z2908 120)⟩,⟨⟨(R Z789 u96 96),Z3986,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1526,Z2366,Z3296⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3572,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z4087,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1775 100),Z2570⟩,⟨⟨Z469,Z3816,Z469,Z469⟩,(R u121 Z1255 121),(R u71 Z2000 71),Z2786⟩,⟨⟨(R u6 Z648 6),(R Z3929 u53 53),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,(R u44 Z2236 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z834 65),(R Z4006 u53 53),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1549,Z2392,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z894 u84 84),Z4031,(R Z894 u84 84),(R Z894 u84 84)⟩,(R (R u32 Z1609 32) u64 64),Z2435⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3632,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,Z4132,Z1105,Z1105⟩,Z1880,(R Z2641 u123 123)⟩,⟨⟨Z532,Z3866,Z532,Z532⟩,(R Z1319 u122 122),(R u57 Z2080 57),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z697 7),Z3952,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,(R Z2323 u125 125),Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3470,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z942,Z4052,Z942,Z942⟩,(R u65 Z1675 65),(R Z2486 u108 108)⟩,⟨⟨(R u1 Z386 1),Z3719,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1148 71),Z4151,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),(R u120 Z2684 120)⟩,⟨⟨(R Z578 u108 108),Z3895,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1370 u123 123),(R u44 Z2132 44),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z732 71),Z3974,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),Z2348,Z3246⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3546,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4071,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1725,(R u121 Z2532 121)⟩,⟨⟨Z442,Z3776,Z442,Z442⟩,(R u57 Z1225 57),(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨Z622,Z3917,Z622,Z622⟩,(R u32 Z1386 32),(R u44 Z2179 44),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z798 1),Z3994,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1531 u96 96),Z2371,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3578,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1067 6),Z4114,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1826 100),(R Z2589 u122 122)⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,(R u121 Z1261 121),Z2005,(R u120 Z2791 120)⟩,⟨⟨(R u70 Z661 70),Z3935,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1426 u84 84) u96 96),Z2276,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z845,Z4012,Z845,Z845⟩,Z1571,Z2398,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,(R Z4037 u84 84),Z902,Z902⟩,(R (R u32 Z1613 32) u64 64),(R u44 Z2448 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3644,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1118 7),Z4137,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,(R Z2646 u123 123)⟩,⟨⟨Z548,Z3875,Z548,Z548⟩,Z1336,(R u121 Z2098 121),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z704 7),(R Z3960 u107 107),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R Z2328 u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3498,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z949 u84 84),Z4056,(R Z949 u84 84),(R Z949 u84 84)⟩,(R u65 Z1682 65),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z403 65),Z3733,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1155 71),Z4156,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1938 70),Z2729⟩,⟨⟨Z593,Z3901,Z593,Z593⟩,(R Z1374 u123 123),Z2150,(R u120 Z2896 120)⟩,⟨⟨(R u32 Z749 32),Z3978,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1499,Z2357,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3557,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4076,Z1035,Z1035⟩,(R u100 Z1733 100),Z2548⟩,⟨⟨Z453,Z3784,Z453,Z453⟩,(R u57 Z1232 57),(R u7 Z1976 7),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R Z631 u69 69),Z3921,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1390,(R Z2196 u59 59),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z808 1),Z3998,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1537 32),Z2379,Z3318⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3593,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1076 6),(R Z4118 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1837 100),Z2594⟩,⟨⟨Z495,Z3835,Z495,Z495⟩,Z1275,(R u120 Z2045 120),Z2796⟩,⟨⟨(R u70 Z670 70),Z3939,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1450,Z2297,(R u57 Z3111 57)⟩,⟨⟨Z854,Z4016,Z854,Z854⟩,Z1576,Z2410,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z4023,Z866,Z866⟩,(R Z1583 u96 96),Z2422⟩,⟨⟨(R u71 Z308 71),Z3616,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1093 70),(R Z4124 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1848 100),(R Z2619 u59 59)⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,(R Z1294 u58 58),Z2064,Z2824⟩,⟨⟨(R u70 Z679 70),(R Z3945 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,Z2303,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3441,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,(R Z4042 u84 84),Z916,Z916⟩,(R u1 Z1650 1),Z2471⟩,⟨⟨(R u1 Z370 1),Z3689,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),(R Z4142 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),Z2662⟩,⟨⟨Z564,Z3880,Z564,Z564⟩,(R Z1348 u59 59),Z2117,Z2847⟩,⟨⟨(R u71 Z720 71),Z3965,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1485 32),Z2337,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3512,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,Z4062,Z964,Z964⟩,Z1701,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z412 65),Z3754,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u32 Z1174 32),Z4165,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1947 70),Z2739⟩,⟨⟨Z607,(R Z3906 u84 84),Z607,Z607⟩,Z1379,(R (R Z2166 u108 108) u122 122),(R u120 Z2903 120)⟩,⟨⟨Z772,Z3983,Z772,Z772⟩,Z1516,Z2362,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3566,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4083,Z1045,Z1045⟩,Z1763,(R Z2565 u58 58)⟩,⟨⟨Z463,Z3792,Z463,Z463⟩,(R u121 Z1249 121),(R u71 Z1993 71),(R u120 Z2783 120)⟩,⟨⟨(R u6 Z642 6),Z3926,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,(R u44 Z2230 44),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z828 65),Z4003,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1543 32),Z2385,Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,(R Z4027 u53 53),Z880,Z880⟩,(R u32 Z1589 32),(R Z2431 u107 107)⟩,⟨⟨(R u71 Z312 71),Z3623,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),(R Z4129 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,Z2633⟩,⟨⟨(R Z526 u107 107),Z3862,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1312,(R u57 Z2074 57),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z691 7),Z3949,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,Z2315,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3465,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,(R Z4047 u84 84),Z935,Z935⟩,Z1661,(R Z2483 u108 108)⟩,⟨⟨(R u1 Z379 1),Z3710,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1142 71),Z4147,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),(R u120 Z2678 120)⟩,⟨⟨(R Z575 u108 108),Z3884,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1354,Z2126,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z727 71),(R Z3969 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,Z2343,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3522,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z4068,Z976,Z976⟩,(R u100 Z1721 100),(R u121 Z2528 121)⟩,⟨⟨Z431,Z3762,Z431,Z431⟩,Z1216,Z1952,(R Z2748 u125 125)⟩,⟨⟨Z616,Z3910,Z616,Z616⟩,Z1383,(R u44 Z2174 44),(R u120 Z2909 120)⟩,⟨⟨(R Z791 u96 96),Z3987,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1528 u96 96),Z2367,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3574,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1056 u69 69),Z4088,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1778 100),Z2579⟩,⟨⟨Z472,Z3817,Z472,Z472⟩,(R u121 Z1257 121),(R u71 Z2002 71),Z2787⟩,⟨⟨(R u6 Z650 6),(R Z3930 u53 53),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R u44 Z2239 44),Z3096⟩,⟨⟨(R u65 Z835 65),Z4009,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1550,Z2394,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u84 84),(R Z4032 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,(R (R u32 Z1610 32) u64 64),(R u44 Z2436 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3633,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,Z4133,Z1110,Z1110⟩,Z1881,(R Z2642 u123 123)⟩,⟨⟨(R u44 Z534 44),Z3868,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1320 u122 122),(R u57 Z2081 57),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z700 7),Z3957,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,(R Z2325 u125 125),Z3199⟩⟩,⟨⟨⟨Z88,Z3472,Z88,Z88⟩,⟨(R Z945 u84 84),(R Z4053 u107 107),(R Z945 u84 84),(R Z945 u84 84)⟩,(R u65 Z1676 65),(R Z2487 u108 108)⟩,⟨⟨(R u65 Z396 65),Z3721,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4152,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R Z579 u108 108),Z3896,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1371 u123 123),Z2135,(R u120 Z2891 120)⟩,⟨⟨Z735,Z3975,Z735,Z735⟩,(R u32 Z1494 32),Z2351,Z3247⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3548,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1031,(R Z4072 u53 53),Z1031,Z1031⟩,Z1727,Z2537⟩,⟨⟨Z443,Z3778,Z443,Z443⟩,(R u57 Z1226 57),(R u7 Z1968 7),Z2753⟩,⟨⟨Z625,Z3918,Z625,Z625⟩,(R u32 Z1387 32),Z2181,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z802 1),(R Z3995 u107 107),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1533 u96 96),Z2372,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3579,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1069 6),Z4115,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1828 100),(R Z2591 u122 122)⟩,⟨⟨Z487,Z3825,Z487,Z487⟩,Z1269,Z2011,(R u120 Z2792 120)⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1427 u84 84) u96 96),Z2280,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z847,Z4013,Z847,Z847⟩,Z1572,Z2399,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,(R (R Z4038 u84 84) u107 107),Z903,Z903⟩,Z1640,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3645,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1120 7),Z4138,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,Z2647⟩,⟨⟨Z554,Z3876,Z554,Z554⟩,(R Z1344 u59 59),(R u121 Z2100 121),Z2843⟩,⟨⟨(R u7 Z706 7),Z3961,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),Z2329,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3501,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z4057,Z952,Z952⟩,(R u65 Z1684 65),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z405 65),Z3735,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4157,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1940 70),Z2730⟩,⟨⟨Z596,Z3902,Z596,Z596⟩,Z1375,Z2152,(R u120 Z2897 120)⟩,⟨⟨(R u32 Z751 32),Z3979,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1500,Z2358,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3559,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4079,Z1037,Z1037⟩,Z1736,Z2554⟩,⟨⟨Z454,Z3786,Z454,Z454⟩,(R u57 Z1234 57),(R u7 Z1977 7),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,Z1391,(R u44 Z2224 44),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z809 1),Z3999,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1538 32),Z2380,Z3319⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3596,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1077 6),Z4120,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1838 100),Z2607⟩,⟨⟨Z496,Z3837,Z496,Z496⟩,Z1277,(R u100 Z2048 100),Z2797⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1451,Z2299,(R u57 Z3112 57)⟩,⟨⟨Z856,Z4017,Z856,Z856⟩,Z1578,Z2411,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458539 ok2458539)
