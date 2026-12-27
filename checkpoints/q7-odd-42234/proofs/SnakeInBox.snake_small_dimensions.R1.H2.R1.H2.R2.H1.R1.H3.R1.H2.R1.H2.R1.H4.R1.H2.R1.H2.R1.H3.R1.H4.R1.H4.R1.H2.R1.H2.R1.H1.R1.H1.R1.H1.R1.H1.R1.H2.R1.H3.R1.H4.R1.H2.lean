import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644866148) (lf 155655) (lf 155655)) (lf 3959840803) (lf 121510733439179) (lf 3326221)) (node (lf 401425) (lf 5033730115) (lf 140202699612375) (lf 3252619)) (node (lf 1286173) (lf 129207314768067) (lf 131407546245291) (lf 15033491552)) (node (lf 8412490009117514285188) (lf 14430134419) (lf 811059) (lf 17047027838))) (node (node (lf 172037) (lf 11584834534455804051482) (lf 68725987057693) (lf 3424547)) (node (lf 12013756563) (lf 117111747289283) (lf 1585320401457250336) (lf 57349)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 15906726117) (lf 1376401)) (node (lf 96768365985928) (lf 990910679573217476) (lf 1711436585126035516) (lf 119859250413626))) (node (node (lf 7379454313395251101828) (lf 8389107771) (lf 139103053717709) (lf 3178833)) (node (lf 5838659603) (lf 127007486189767) (lf 15369789635) (lf 14630821978)) (node (lf 1318945) (lf 14027448519) (lf 69826438291535) (lf 15435874321)) (node (lf 11879686315) (lf 972895731106496662) (lf 141304358756543) (lf 139651399532616))) (node (node (lf 647185) (lf 8523341883) (lf 69825364451415) (lf 3318163)) (node (lf 972865490711117960) (lf 119310502109321) (lf 125909249589412) (lf 1187975)) (node (lf 11476983971) (lf 15101206729) (lf 140203773485231) (lf 14630977626)) (node (lf 16040468655) (lf 136903762026649) (lf 3162371) (lf 138552827412566)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644882534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148170899) (lf 999920078253867162) (lf 3260687)) (node (lf 1450129) (lf 13624729795) (lf 140202699579599) (lf 3375485)) (node (lf 4093878293) (lf 5436448843) (lf 131407411962027) (lf 15436144742)) (node (lf 6912598055) (lf 1744981) (lf 1859763) (lf 14362771542))) (node (node (lf 1351813) (lf 103916399648923) (lf 139103322218715) (lf 3424567)) (node (lf 99516071190675) (lf 125907840344261) (lf 123710025179345) (lf 1245189)) (node (lf 6375596059) (lf 15906611405) (lf 139104127639781) (lf 12483436602)) (node (lf 129204361732267) (lf 990909030104334484) (lf 140754468831452) (lf 15704997946))) (node (node (lf 9887797121271134814212) (lf 103916399665325) (lf 9298167940976811344028) (lf 3375445)) (node (lf 118207768879251) (lf 127008023109831) (lf 15504007331) (lf 15301910628)) (node (lf 123705863954585) (lf 14966972619) (lf 17114718443) (lf 2031633)) (node (lf 11879686309) (lf 136903762043093) (lf 1153061708313116862) (lf 125358553464916))) (node (node (lf 9961593105864873607174) (lf 8523341883) (lf 69825364418591) (lf 3440993)) (node (lf 87421711769747) (lf 972891882211819656) (lf 7449927751) (lf 1474567)) (node (lf 8338730055520019054755) (lf 6107603027) (lf 17248936173) (lf 1917080)) (node (lf 12819226791) (lf 136903761928345) (lf 3227907) (lf 126458467762266)))) (node (node (node (node (lf 1204359) (lf 16913350780) (lf 1204359) (lf 1204359)) (lf 103366241173668) (lf 1810525) (lf 3195157)) (node (lf 1812127763) (lf 8338874188302428700867) (lf 9371954918371161194654) (lf 3506557)) (node (lf 12684861595) (lf 6241755205) (lf 1071986469458690218) (lf 2031751)) (node (lf 127005338427555) (lf 12544200348022960848916) (lf 2097401) (lf 15436513382))) (node (node (lf 581639) (lf 105015911211163) (lf 121510733455517) (lf 3522875)) (node (lf 117110136283283) (lf 8412634141899923931268) (lf 9445746397715736690848) (lf 12482723845)) (node (lf 14966595743) (lf 6376005711) (lf 15906676941) (lf 14228267092)) (node (lf 129204361715875) (lf 1540278906820018198) (lf 2089087) (lf 116561655005256))) (node (node (lf 1286277) (lf 139100906021021) (lf 1826911) (lf 3359063)) (node (lf 963853893275631750) (lf 8486466157489772093574) (lf 1876069) (lf 1917061)) (node (lf 1008894837687255184) (lf 16040845519) (lf 16040911055) (lf 17046683665)) (node (lf 15906349229) (lf 123709622509721) (lf 17249067257) (lf 138552693194836))) (node (node (lf 1302663) (lf 140200551866527) (lf 140202833862875) (lf 3309933)) (node (lf 120407060603027) (lf 120410416455883) (lf 130857387704518) (lf 13422878792)) (node (lf 99517413499043) (lf 5839151171) (lf 17248919729) (lf 1474728)) (node (lf 11879702701) (lf 1794139) (lf 3514795) (lf 139652607492186)))) (node (node (node (node (lf 1597587) (lf 139654889193596) (lf 1597587) (lf 1597587)) (lf 103366241058964) (lf 53332555767885) (lf 3162395)) (node (lf 14161191059) (lf 55531042086981) (lf 1843297) (lf 3408255)) (node (lf 14832378013) (lf 13758980293) (lf 1941613) (lf 17046757502)) (node (lf 97318121808009) (lf 121510599237829) (lf 2072701) (lf 17047126142))) (node (node (lf 1630343) (lf 855787295844155546) (lf 139103322218709) (lf 3195205)) (node (lf 117110136348821) (lf 56630687948871) (lf 6778806339) (lf 14227767301)) (node (lf 12819095703) (lf 7449731147) (lf 139104127590605) (lf 14630920282)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 1720444884026638398) (lf 126457259802696))) (node (node (lf 1679533) (lf 1135011022429847708) (lf 53332690001951) (lf 3359067)) (node (lf 720660063086346376) (lf 114912455614661) (lf 130307497681093) (lf 17046683653)) (node (lf 87650737709102135901454371) (lf 14027448525) (lf 140203773485287) (lf 12483493946)) (node (lf 7449600047) (lf 136904298930389) (lf 141304224751841) (lf 125358687682646))) (node (node (lf 1695903) (lf 139650795946142) (lf 123710025162911) (lf 3359091)) (node (lf 120409073901723) (lf 129207314784459) (lf 130857387475110) (lf 14362402902)) (node (lf 125905692598437) (lf 14295916739) (lf 1153052362329948336) (lf 15033761888)) (node (lf 1466419) (lf 12765561280206010400794) (lf 3195149) (lf 16644833376))))) (node (node (node (node (node (lf 286727) (lf 138553766936676) (lf 286727) (lf 286727)) (lf 3959840787) (lf 121510733373595) (lf 3162383)) (node (lf 663569) (lf 13356277955) (lf 122610245099679) (lf 3449251)) (node (lf 1946378261) (lf 981897982156300482) (lf 130307900334251) (lf 15301640199)) (node (lf 8412526040113556504708) (lf 14698569923) (lf 679987) (lf 12483723322))) (node (node (lf 565253) (lf 105016045559979) (lf 68725718556701) (lf 3162411)) (node (lf 7748434236364146507923) (lf 125907840311491) (lf 1585320401323032608) (lf 1105925)) (node (lf 1302559) (lf 15906513101) (lf 16980484331) (lf 1474577)) (node (lf 1400875) (lf 8117540287063797563540) (lf 141304224653533) (lf 123157785346106))) (node (node (lf 237585) (lf 68723570860061) (lf 139103053717661) (lf 3211601)) (node (lf 5838725143) (lf 127008023060679) (lf 15369789603) (lf 15033171973)) (node (lf 6509830175) (lf 14966989007) (lf 69826438291503) (lf 15436226662)) (node (lf 11611234469) (lf 999917878962077846) (lf 140754603065566) (lf 117661971955796))) (node (node (lf 647175) (lf 1040447) (lf 69825364451407) (lf 3342687)) (node (lf 1269787) (lf 972891882211819716) (lf 1062975421309026468) (lf 1245191)) (node (lf 12013854883) (lf 8265082710607389065360) (lf 140203773452495) (lf 15033630816)) (node (lf 11745452199) (lf 136904298930377) (lf 3187075) (lf 139652339056726)))) (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 12550824099) (lf 999920078253801626) (lf 3293455)) (node (lf 1712273) (lf 15235342531) (lf 140202699579551) (lf 3391869)) (node (lf 6241361941) (lf 7315497035) (lf 131407411765419) (lf 1916935)) (node (lf 96218610196643) (lf 1531274456545771588) (lf 1728691) (lf 14631207002))) (node (node (lf 1613957) (lf 103916399583387) (lf 123709890977949) (lf 3359035)) (node (lf 117108257235091) (lf 125908377215173) (lf 141302345490641) (lf 1245317)) (node (lf 10805829787) (lf 8707854109071898132676) (lf 139104127639757) (lf 13422362641)) (node (lf 129204227498147) (lf 1761367) (lf 140754468831420) (lf 16644522042))) (node (node (lf 1286289) (lf 103916399665309) (lf 9298167940976811278492) (lf 3391829)) (node (lf 118208171548823) (lf 7896134315035445444742) (lf 15772442819) (lf 15435874309)) (node (lf 123705863938201) (lf 16040714443) (lf 16040943823) (lf 2031761)) (node (lf 12685025453) (lf 119311441764505) (lf 140203706269886) (lf 126458065109076))) (node (node (lf 1302673) (lf 69823216705567) (lf 105784551419033653416149022) (lf 3490145)) (node (lf 102815008792731) (lf 972891882211803272) (lf 131407143526599) (lf 1474695)) (node (lf 1351717) (lf 5704933443) (lf 16040960209) (lf 2031768)) (node (lf 16040452263) (lf 8265118743802991411352) (lf 3326211) (lf 15705260122)))) (node (node (node (node (lf 1335431) (lf 17047568510) (lf 1335431) (lf 1335431)) (lf 103366241173652) (lf 53332555817045) (lf 3227925)) (node (lf 3422773267) (lf 1613893) (lf 9371954918371161129118) (lf 3539325)) (node (lf 14832345243) (lf 7315497029) (lf 1071986469458493610) (lf 16912449543)) (node (lf 783718705347707014) (lf 1531274456545656852) (lf 17181909208) (lf 1917108))) (node (node (lf 1122439) (lf 102816351084699) (lf 139103053766861) (lf 3350935)) (node (lf 99516339658901) (lf 8412670172895966150788) (lf 9445746396616225063072) (lf 12483338298)) (node (lf 10671579287) (lf 7449747535) (lf 15906676909) (lf 14362001425)) (node (lf 129205167055019) (lf 1540282755446259734) (lf 210015244632158) (lf 117661166649416))) (node (node (lf 1417349) (lf 139100905971885) (lf 53332690034775) (lf 3408215)) (node (lf 963857191877664902) (lf 8486466157489704943750) (lf 59930162520133) (lf 2031621)) (node (lf 1335331) (lf 8781650092566125297862) (lf 16040911023) (lf 17046839422)) (node (lf 8707709976289488486564) (lf 136903762043081) (lf 141304358969569) (lf 139652204838996))) (node (node (lf 1433735) (lf 105015844126878) (lf 123710025195679) (lf 3342701)) (node (lf 120409073885339) (lf 129206509478091) (lf 130857387704486) (lf 14227767303)) (node (lf 125905692565667) (lf 5839151123) (lf 140753462198480) (lf 14228455508)) (node (lf 11879702697) (lf 12765570287955625001034) (lf 3547567) (lf 125359358771296)))) (node (node (node (lf 1597603) (lf 1396149972701069334) (lf 68725987057749) (lf 3195163)) (node (lf 10403111059) (lf 97926681079912863791333380) (lf 1585320401457348688) (lf 3441023)) (node (lf 12684861589) (lf 14832738507) (lf 68726792429645) (lf 1245201)) (node (lf 96768366002340) (lf 121510599237781) (lf 208915598770268) (lf 109963645616186))) (node (node (lf 110512261243017) (lf 846779546229620890) (lf 123709890928797) (lf 3342661)) (node (lf 6641530511650192507012) (lf 118210990497987) (lf 6778806307) (lf 14228168788)) (node (lf 14966579351) (lf 7449731143) (lf 139104127590573) (lf 15033171985)) (node (lf 7315234859) (lf 122610110881943) (lf 1720444884026638398) (lf 15705112648))) (node (node (lf 918828892453732484) (lf 1135011022027194524) (lf 69825498701903) (lf 3391835)) (node (lf 7969714099905612644488) (lf 119310502125765) (lf 130307497435301) (lf 17046741118)) (node (lf 11208532131) (lf 14027448521) (lf 131407411994831) (lf 13423018056)) (node (lf 11879702699) (lf 123709622493337) (lf 17249050849) (lf 126458199326806))) (node (node (lf 1695919) (lf 1441185969645944864) (lf 140202833862863) (lf 3391859)) (node (lf 120409073868947) (lf 120410416439491) (lf 1071983720075411622) (lf 14630469639)) (node (lf 125906229469349) (lf 14295916691) (lf 140753461969072) (lf 1917096)) (node (lf 483379) (lf 12765570287405265141786) (lf 3244301) (lf 138553498501216))))) (node (node (node (node (node (lf 548871) (lf 139653278580836) (lf 548871) (lf 548871)) (lf 12550840499) (lf 122610245001371) (lf 3211535)) (node (lf 1187977) (lf 13624713411) (lf 140202699612367) (lf 3187075)) (node (lf 4093878299) (lf 1053955576194228418) (lf 130307900137643) (lf 15301927012)) (node (lf 8412526040113757855876) (lf 14698569875) (lf 203416228479026) (lf 13423247432))) (node (node (lf 1122437) (lf 105016045559963) (lf 123709890978005) (lf 3309867)) (node (lf 1220629) (lf 125908377182403) (lf 123710025212121) (lf 1089553)) (node (lf 2080595991) (lf 14832738501) (lf 15906726093) (lf 1474705)) (node (lf 1342097980676988962) (lf 990910679573217428) (lf 141304224653501) (lf 125356808634426))) (node (node (lf 368657) (lf 8389107757) (lf 9298167940976811344076) (lf 3260753)) (node (lf 10256777031044682629126) (lf 127007486173379) (lf 15772475619) (lf 15033475168)) (node (lf 6509830173) (lf 16040730831) (lf 1648378493358686254) (lf 1916945)) (node (lf 12684992683) (lf 999917328870719638) (lf 140754603065534) (lf 119860995244116))) (node (node (lf 385055) (lf 8523341871) (lf 69825364451359) (lf 3375457)) (node (lf 10404224882845128286226) (lf 936859236700815496) (lf 129757741613220) (lf 1245319)) (node (lf 12013887651) (lf 1728595) (lf 140203773452463) (lf 15302066276)) (node (lf 12819226795) (lf 123709622395033) (lf 3195139) (lf 123159932829786)))) (node (node (node (node (lf 1335429) (lf 139653412798566) (lf 1335429) (lf 1335429)) (lf 12550824083) (lf 990912328639266970) (lf 3326223)) (node (lf 1812111379) (lf 14161633475) (lf 9371954918371161194702) (lf 3416479)) (node (lf 10805813403) (lf 5436448837) (lf 129207851638955) (lf 1917063)) (node (lf 127004935774371) (lf 1531274456545771540) (lf 15168323762) (lf 15033860192))) (node (node (lf 188423) (lf 105015911276715) (lf 121510733455565) (lf 3391803)) (node (lf 99516339626131) (lf 125908377247941) (lf 8302034753247350751392) (lf 1474565)) (node (lf 10805829783) (lf 5436465227) (lf 139104127639725) (lf 13422960712)) (node (lf 129205167038635) (lf 1540282755446358086) (lf 140754468700348) (lf 138550948364346))) (node (node (lf 1417361) (lf 139100906021045) (lf 9298154428528259072156) (lf 3424597)) (node (lf 118208171532435) (lf 8486430125394151096454) (lf 15772442787) (lf 15436128358)) (node (lf 1008894837821505680) (lf 14966972615) (lf 16040943791) (lf 16912449553)) (node (lf 12684992677) (lf 123709622509769) (lf 141304359002361) (lf 15705210964))) (node (node (lf 1433745) (lf 8523341855) (lf 123710025195735) (lf 3514795)) (node (lf 120407194837147) (lf 1663051) (lf 131407143526567) (lf 12483354682)) (node (lf 99517145063587) (lf 5704933395) (lf 16040960177) (lf 16912679036)) (node (lf 16040583343) (lf 9150593986187843240088) (lf 3350935) (lf 16644784218)))) (node (node (node (node (lf 1597575) (lf 16913465468) (lf 1597575) (lf 1597575)) (lf 99517749035156) (lf 68725987057755) (lf 3277077)) (node (lf 10134659219) (lf 55531042021443) (lf 9371954918370892693662) (lf 3359103)) (node (lf 10805813397) (lf 7315628109) (lf 1062978719843958954) (lf 16912539772)) (node (lf 1035923583015338118) (lf 119311307530389) (lf 2040024) (lf 2031796))) (node (node (lf 1237127) (lf 855787295844221098) (lf 139103053766813) (lf 3522881)) (node (lf 117108525703317) (lf 1630279) (lf 1859683) (lf 13422362629)) (node (lf 12819095707) (lf 5302214727) (lf 16980484301) (lf 14362484822)) (node (lf 129205167022243) (lf 12617996332616565440534) (lf 210015244632126) (lf 119860189937736))) (node (node (lf 1417373) (lf 139100905971869) (lf 69825498701915) (lf 3424599)) (node (lf 963857191810515078) (lf 1646665) (lf 7315693637) (lf 2031749)) (node (lf 2886000675) (lf 1712209) (lf 17114718415) (lf 1376408)) (node (lf 1433647) (lf 119311441666201) (lf 17249067233) (lf 119861129461846))) (node (node (lf 1695879) (lf 139650796044462) (lf 123710025162959) (lf 3285391)) (node (lf 102815008776339) (lf 120410282221763) (lf 1071983720075411622) (lf 14228185172)) (node (lf 125906229436579) (lf 14430150867) (lf 140753462198448) (lf 14362673238)) (node (lf 11879686313) (lf 12765570287955625000986) (lf 3383707) (lf 126458870415456)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 53332555767837) (lf 3244315)) (node (lf 12013723795) (lf 117111478853827) (lf 1585320401457348640) (lf 3506559)) (node (lf 14832345237) (lf 15906480331) (lf 68726792429613) (lf 1245329)) (node (lf 92919873962120) (lf 119311307415701) (lf 208915598770236) (lf 116560715481146))) (node (node (lf 6198790635083801870468) (lf 855786745484361882) (lf 139103322218701) (lf 3162443)) (node (lf 7822122132367603810436) (lf 127007083520195) (lf 15504023779) (lf 14362001413)) (node (lf 14966841503) (lf 7449862223) (lf 9298226494919463764140) (lf 15033573472)) (node (lf 4094009381) (lf 999917878962176198) (lf 141304358887647) (lf 16644636744))) (node (node (lf 253969) (lf 1564735) (lf 69825498701855) (lf 3440987)) (node (lf 972861642219094152) (lf 119311039013063) (lf 129757741859012) (lf 139271)) (node (lf 11476967587) (lf 15101206735) (lf 131407411994799) (lf 14228324436)) (node (lf 11879702695) (lf 136903762026697) (lf 17249018081) (lf 15705227350))) (node (node (lf 927837191354318982) (lf 1597507) (lf 140202833862815) (lf 3424627)) (node (lf 837756402579759250) (lf 129206509461699) (lf 6913040457) (lf 14630838362)) (node (lf 125906229502117) (lf 14698602707) (lf 140753327751344) (lf 2031784)) (node (lf 417827) (lf 122610379350219) (lf 3260685) (lf 139653010145376))))) (node (node (node (node (node (lf 548883) (lf 15705358438) (lf 548883) (lf 548883)) (lf 12148170915) (lf 999920078253867210) (lf 3244303)) (node (lf 1319057) (lf 15235326147) (lf 140202699612319) (lf 3219847)) (node (lf 4093911069) (lf 1679437) (lf 131407411962059) (lf 15435874311)) (node (lf 6912532515) (lf 8043744303020015894674) (lf 1859795) (lf 14228553812))) (node (node (lf 1220741) (lf 103916399648939) (lf 123709890977997) (lf 3309873)) (node (lf 1243008891726479364) (lf 117111747322053) (lf 141302345490653) (lf 1187973)) (node (lf 4228112411) (lf 15906480325) (lf 15906726061) (lf 12482723857)) (node (lf 1342104577880981547) (lf 972894631594852500) (lf 141304224522429) (lf 126456320278586))) (node (node (lf 630801) (lf 8389107741) (lf 8265136760400524181660) (lf 3342673)) (node (lf 87421443301523) (lf 127008023044291) (lf 15504007363) (lf 15301640197)) (node (lf 88521357631641) (lf 13893198023) (lf 16040943847) (lf 1917073)) (node (lf 15906218155) (lf 119311441764553) (lf 140754602934462) (lf 123159530176596))) (node (node (lf 647199) (lf 8523341855) (lf 69825364418639) (lf 3408225)) (node (lf 10404368998033204142098) (lf 972888033719779464) (lf 1892455) (lf 1376263)) (node (lf 15235113123) (lf 5839167571) (lf 9372022478413690945710) (lf 15436284006)) (node (lf 16040452267) (lf 136904298930329) (lf 3219847) (lf 125358956118106)))) (node (node (node (node (lf 1597573) (lf 2031850) (lf 1597573) (lf 1597573)) (lf 103915996881045) (lf 999919527894007962) (lf 3178773)) (node (lf 3422724115) (lf 15235375299) (lf 8265145767599913156766) (lf 3441021)) (node (lf 10537361557) (lf 7315529805) (lf 1071986469458690250) (lf 2031623)) (node (lf 127005338443943) (lf 1531270608053633044) (lf 17181909208) (lf 15302295652))) (node (node (lf 319495) (lf 105015911276699) (lf 139103053766869) (lf 3440955)) (node (lf 117108525670547) (lf 7822338331541218279556) (lf 9445746397716005126304) (lf 1474693)) (node (lf 12819112095) (lf 5436465223) (lf 16980484325) (lf 14227767313)) (node (lf 102816082649251) (lf 1540282755446358038) (lf 139104060407996) (lf 139650460008506))) (node (node (lf 1679505) (lf 139100906021037) (lf 9298167940976408625308) (lf 3490133)) (node (lf 711652314142883974) (lf 8486466154191170060422) (lf 8634112179769926238370) (lf 1916933)) (node (lf 1008894837821472912) (lf 16040714439) (lf 17114718439) (lf 16912621692)) (node (lf 15906218149) (lf 136904298930391) (lf 17249067261) (lf 16644735060))) (node (node (lf 1695889) (lf 140200551866543) (lf 123710025195727) (lf 3391845)) (node (lf 102814874558611) (lf 1486230763086635074) (lf 131407143297191) (lf 13422362631)) (node (lf 125905424130211) (lf 6107619411) (lf 17248919761) (lf 17046896766)) (node (lf 1369121227842879504) (lf 9150593986187843141784) (lf 3449251) (lf 138553095848026)))) (node (node (node (node (lf 1335443) (lf 17047683198) (lf 1335443) (lf 1335443)) (lf 846776247694688404) (lf 68725718605909) (lf 3227927)) (node (lf 10403094675) (lf 55531042054213) (lf 9371950412022486253726) (lf 3383707)) (node (lf 12684894365) (lf 14027432139) (lf 1071985919098699946) (lf 17046683655)) (node (lf 97318121824393) (lf 121510330785941) (lf 17181909208) (lf 16912908412))) (node (node (lf 1368199) (lf 855787295844221082) (lf 123709890928845) (lf 3547567)) (node (lf 117110136316053) (lf 56630687899719) (lf 6913040483) (lf 13422862408)) (node (lf 14966579355) (lf 6375989323) (lf 16980484269) (lf 14630469649)) (node (lf 837765199746654370) (lf 119311441748167) (lf 210015244501054) (lf 123158724870216))) (node (node (lf 1679517) (lf 851282596235411612) (lf 69825498701911) (lf 3490135)) (node (lf 119307280507017) (lf 44535120453701) (lf 13134568224772871192612) (lf 16912523388)) (node (lf 6644129827) (lf 12396576851988690042896) (lf 17114718383) (lf 1474712)) (node (lf 7449468971) (lf 136903762043033) (lf 17249050873) (lf 123159664394326))) (node (node (lf 1433759) (lf 139650796044446) (lf 140202833862871) (lf 3342703)) (node (lf 120407194820755) (lf 129206375243971) (lf 127008761233574) (lf 14362001415)) (node (lf 99517413531813) (lf 14698586323) (lf 130857723101360) (lf 14631108698)) (node (lf 797232803100295312) (lf 12765570287955624935450) (lf 3178765) (lf 15705309280)))) (node (node (node (lf 1089541) (lf 11584834534455804051498) (lf 68725987057741) (lf 3277083)) (node (lf 14161207443) (lf 125907571876035) (lf 12986944728738600452128) (lf 3539327)) (node (lf 14832607389) (lf 14027432133) (lf 1639370194458083372) (lf 1376273)) (node (lf 96768366002312) (lf 121510330671253) (lf 208915598639164) (lf 117660227125306))) (node (node (lf 7379382255801213173892) (lf 1548349) (lf 139103322218653) (lf 3342667)) (node (lf 1237015) (lf 118211393167559) (lf 15772459235) (lf 14362386518)) (node (lf 8191210140627843104918) (lf 14027448523) (lf 1957999) (lf 15302008932)) (node (lf 7315365933) (lf 999917878962176150) (lf 141304358887615) (lf 138551887888456))) (node (node (lf 385041) (lf 516155) (lf 52232909938767) (lf 3490139)) (node (lf 972865490711134344) (lf 119311039013061) (lf 129757741858980) (lf 1105937)) (node (lf 12013838499) (lf 14027432137) (lf 140203773485263) (lf 14362542166)) (node (lf 12819243183) (lf 119311307448473) (lf 1157564759124410592) (lf 16644751446))) (node (node (lf 270353) (lf 4765294659) (lf 122610245099727) (lf 3506547)) (node (lf 981871590655615122) (lf 129207314800843) (lf 131407546245323) (lf 15033171975)) (node (lf 6641602578041397330052) (lf 14430134467) (lf 811091) (lf 16912810108)) (node (lf 417811) (lf 122610379350171) (lf 3293453) (lf 15705342052))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c4ab844e927314fc46f4107820e1272275c44706fa1134036804d0d4e1b84037804f058e13ac2c688390142103c18285230a8e14440b281b689d713ac49c46358032026c31a494b889a153c4a585c292cb143411e4963898a1d1a050c06b0096028407e4447888e1d2a4b0c08b010a1b8403782e905d60a74169444792c2111c2c7492f81160224036806f127224bc2be49618bae11340458447010e012c027844b0962257e2ee874a92bb166c4aa868e92b7036c38e4959831a13ca4abc5dd0961255634186550759254e15a83ac92a30a1426e493584121632303c3750779111e223874b07ce1c721c3c01700360e1a24bc60700d1111e39c804b009e111c225873d089a1d2c1ee83c90e5a1cd41b78453092e25442eb808b01121d0c15b83ad0cae19b434e8935094a15e249ac9350ea5254649b85470e8d125e2e684970b8519ae336866a9297252c2df844d10d21d2a4a7c01901f618d24a5c44d0e8e250e2a485ca9283021c04283e1129d113622689410ba21d2a4a0c44d094f125c04580890af5125e2a48746889b129c226806f00d612542128496894f129c4a189410e9e1d4c2288411011602244a544a792862504228841100de01ac253849307fe1d3c2fac75300da01ac13c88d70d2a17d4344859f047e090439288a90e51253e05b80e0929b21042cf494b8afa15ec28c853f1293166c42085b2928f12742cf868b0ccd21be266886e928b02c410b49438096013c23b84811256112a226c44d128324f43a3493f8a1208f249ec523011602242be85d70e9524ee13185b89273022c044857b0b4615da49bc08b0112175c2bd49358a7e16ca499c3d30b2918a6341862892631a742f8838a925f148c2b3492d898a143a252c5230e8d1136252804f0096113c236844c894b01bc035892d094a1252496c04f009624ac2278471089924ae3a589298b9a164241fc2b5107d249e00b8019099d2496329868d0cf5248e1b382b710970a5c1d6884b07152476045808500de1b8402786a705a60acc172491b92361d1a433c6e10d4e131c43344a5894a24743a54921847e167a48ec91d123f129c2c748cf919e245248ec06f00d6013c0258495089e17342c746518ca217d4332849c8b27164c3a5491b811602242a485230af124661b3838a922f0e1407e491586ce0e3231ac305081d17ce2f9863492270c14206491188ae16ca487c3710bc124362eb85908bcb1a1c2f2490b828a17e62fc80688bef14f42bb45e38bee01222f0c5e30bc1242615b83ac912f0df444b463d8d0a18f2483c28506320aca482c3770811240e2d685ab088622ba480c4b71012151c40748ff8d1217d434a882a91fb027406748fb86460c7c26e48f98aa60644279486590ca0c0a473c2c911cd23de19282ae91eb0c9415948f38aa615ea478c04d009e022c29e857c91df12f4270483d886a20f2476c2c109e123ae14f84e08317062c0ce48e9897a206a473c55109e1239628c84dc91c7153c27948e1839a016a46fc2630b691aa636986a90b2123762cd8841910a1a22354c6d30d5216541eb88410d79236e2a4886891b3115c46bc2630b6d235622b88b711a721fc1d648d18d061952467c84b0759230634b86509083230435482630b2a0f841f386b90d86226c42088b6919b0f5c2ca48cb897e1632464c0b1118f03ec051466382f60cce25f852109bd0cc619883328c1b198c2f6c0690bda1832462c5890a21230e14182cc9183174436c48bf849a16ba45ec0fb047922ee298805a8a8315042d948b985561372457c535115d17be2f7864c916f115c2db45638912158c2e148b5858613c2459c1e900f9210642086949163105424e4333866616ca337c68d0cdd22be29b805a8c331a1430c48ad827a09e2455c5b7067a16d2454c205046d181603480e70c0a186e343861a914f0f742ca48a5875a0cec2d948a3849a08da450c20f09c5226e01180211135227e0bd84de913b0ab402d489b86ce0e3a44cc2410b3d225e23f82ff081d225629d805a9127153c2e2468b8d1a1a2a448c3c90b2921f6011802110f9223e1e4858e911b1744445c3d30b1d222624183c48c9f0ddc32748878602103a327c425081117c62f8864e8c971a3432548858d2e1a52441c4810789220620a859e8c5717d4315487f8caa1a0c34d445f86de117c15c83ac90fb0da41c7487b879e21e62ee858e90ef047c225831b06521452432c31b10c921d61ba83c9077d21ce27084df064e14cc02d487189c2137c19382ae90d70d3c435486f836a145a436c5470a2d21ae0f6807c90d317442e1486789920072432c31d0b51218e2c58229081121862aa885490bf02941c6485d8526137242dc09d0b192166138848b0b95215e1bd858c90ab173c2e148538b9e1712428c237027a1022427c0fb0811213614b838a9097210432848498652143a423c5cf0b552116291850e908713142c648418bea192241fc5f50ca20eb241ec43300b520ee128882e9073082c106801c906f144428b81d1063a016a41ac5490a2120ce2e785a88bf318142f3c0490bce17e22f0c5e1001120c626583010a2920be296852b00b520b617f8485080d20ae13485b490530b0c1de4827852e1eda412c1870312002403485e50d0e1812411c60500d117be2f7868e90430a1c142850e903f063427b481d82da085240dc17b09c1) (ReplayFast.packedGroup 6 0x148c2d444a1810601fc25046fd8e72005400880130c65106620c829907151be625b86588deb1e2c22987888c23208c30880a68de31bc437a87e508c21f5a37ac45508ae1f52378c7fd0fc6114c3f846ed8352144a375c7f9082a1fb2372c48909160052370c1b511751b7e15684e28db7064427d46d7836a265428846d5932a143a368c07b06921b3628b8687036d1b2609d80d28d8b0d3416946c180ee1252248c4cd040e1632246c49100f2123235fc07500e2125235dc3790996163235bc4c709e1010604280408d671aac22583a08d570e9c08e83a08d4f082442b468d889a10b434646a583821442351c029004e086234bc039006e13ea0bfc15d02fd1a361fe843100b61a1e28781c70a2d05fe0e1817e803b1afc00e46858d761a5a341c6d70d191a0636286868cff1b54342467d8db61a0a33dc6d10d0119e635b867e8ceb1abc33e466d8d5619ea330c6cd0cf1197e36486748cb71acc33646338d82198203ec6a70cbd00ce352865a804b0094019401f803e18ca020c025008100f6012803c807f009401f4015802a01f2009c01300f90046008807c803b1be400e46978dea0072346c71500391a1e380801c8d0b1c4400e46838e320072340c70d003919fe378801c8cfb1bac00e467b8dca007233cc709003919d6382801c8cdb1bb400e46618dfa007232fc6e10039196e36f801c80e701cc00e407180e2007201cc039003900de01b801c806700cc00e46338d46007203ac075003900d601a801c809318cc02440098c660022034c66100d117f633a85fc8bd719d42f546458cea19122f4c6810bd1185e34086168c271a0430946118d0e1842311c6850c451826341860882b31a0c0ac46598d1a19ea32bc68d0cb518b6346862c8c031a5c30046378d2e1962318c6370c611886336865e8c1719b432b45858cfe1612304c67d0b09180633c858482b318840ac40698c1601a22fec60900d1012630080488bf717ec02445eb8bfa0122004c5eb001117a62f48008805f00bc412494f807225aa47cc385129d23c604488f091470814451486d899223e2062c02d018907be262886c810302040f7429b80460a6a40fc4c9103d0d5e0418356814f008405348f78116256a461c039118500ae01588f691eb00ac47a42d380720b4a165c03905950b3e01c82ce85a300e416842cd80720b32020c03300810d8e04583628177009c05d40bd804e02f20fbc08903ed053e043814e807b00cc01e4151810e054201fc033007d21ae01c886a819f00d406740d3806a034a068c03501a1064e01b819281ab00d406a42af80560aba0c2c02903090536043814c832b00dc0ca42b380560aca158c02b0561060e0148182830300a40c0417f805205fa31ac3190c69241e01589069347047c22789a180b2096a1a2c575068a15f24cfc4c509f5267601d82e8933700ec0704999855213924cbc137046d2656292852700b5264e41785aa932306b411a46038c0601a24c7c1c7037109b6136898d88ba16da2ffc0490cc217fa4c5c46106de0eb24c4c4150f89261e2cf89858d16194a2f2c5e5001123164628234930706cc11a46398c861a1c31c459787d2165a4c0c03b01b1058e0b18161046925fe29f897d856a13c24bdc4150b3525e61f4859492ef15642e54975835a08e24b9c1b5046925c624085ca92df0dbc3e248bb847a08d408888368a6714cc45d496d83f609a41104277827204f443a427584ee01dc13a41078d1e19a421081070b3d25ae1658341069e15da21fc4430882016a21ec43d087e016a4b1c2150422046c05e496184821ea2438c871005613824adc32306c519ee33d8584929717442c848b3806e22ca49ec55704de1712497c1f30aae15ea426c369109924961ba83c90749246e388807c851b1024205828d060920e625b88068cab13f43dd46038d0a180a31ac285060917d6013811b115d0f3e2c289250759012e02585d71236012c2eb85f5125d012e02583cf07c21c721e7c3cf0ea6159e2e8858e879f111c1e785f50096109439e88390e860eac4b0872d056e022c0448087010a01b403785b108ae18d42bb853f0ace244425f869b09ba1a0c1cf8655076602fc4ad483987561cfc3a184fd10711a5634b869511b120e64b0872c809717d4226808b010e012c027844f0bba12c41f1872d0e8613f439f808b011215f431ac5210e8d17d63a3893d0c6a1cf43a384c5088e0f3c226804b0d4e1b8402784110e9e113c1bb858d12c620e4050894b0ea6115c2fa49698a8e13c24b1c4c50602103c050823310d918d631a872d12af0f8c2ca464d8d0619341c54635879e11343a38447075601b402686e100de0b542a3863491fb17bc1c548678d06193231ac4c509e20b2c00d83830602145c20781b70b2708cc2c644eb8ab2170a1e7c4470e6a1d2c2c983d706fa13ac2c686e1089a0f3c1e2806b11f913ae3a3844d088e1cd41be874b079e0f1427587430b260f4c39684bf09fa1cfa275c06f009e219c2628634879f1cd43a5859307a61b8403783cf0516258c16643cf879e111c39a837d089a1a9c370858d09d6103c050823310721d1c291883089d71cd41e7874b0b260f4c370806f051213ac16645938e960f3c2eb8592879f255c3a587350096013c1e483cf089d255e39289570e9625064a0871c92cf14342074957889a1d2c04580870096)) (q (ReplayFast.packedGroup 6 0x1b4035804d00de013c025853f0e9615ec2bb85d70a3214f43a78725033e129c0ca8a250e3a1bf42c68385070601f238ec41511ba1132253c089010a06840ad819e889b115446b40a185120b32025c74b04c616d4044808500da1a6c02587250342067c0b68195089a1cd44a084a70e61012e043873d00da01ac037845108ae115439a86fd13620df402580a0894f23441b38a3d075911362ca83d70e39111e4688a00810f257c0434423840a1632043c0870e6211341ec874a81bf091c211859e810f1d2c253875304c6021c38e83e7010a129c3a9804b011612b422880df017e16dc34d869911a2215c32b868b010e012c045871d07ce12b422884a7088e1d3c036806b00de11b413c86fd082e281444c89d1047e1c9439480e31151129e2ea84a6948f0fcc2cd82ed0a32143a522c6a3053524de1c1858c914b230444288a4909f0e14427491d91ae1d1e34d869910ce1a2c472838a814313b4204858d040a02823a1c2410b39111e2ed8446894b0c042034447894a16a421484468e5b03ec11d44ed89da1d2a323c64706ad17de321835689db1d1c2ca85f707ba1cb427e84ed0e8517de2688595011602140278a4509da1d0c27e872d07a62472276c4d10112021426285f709da067c39045f781160224026804f126e17da48ec91d05160b92522c2870565290e07d840c94830a1c15847478e8e12fc39f4a3f850e287a42dc09f10b528f63a382b512d1239614988e50b3528ee05b83a493cb0ba44f282ea947306d428a4a31842a084408d8a30946f08141088a358492092c02d4a33840e130c10a821109be138408d83271463074402d403d87d600f41724a2f8c421a722fec37507920e8225cc329023e016a19cc20513d5049e32b83f313a216dc19c8127011a040c0ec85fd092e208c30f85e9097203941008658945b093c2d54a2b8b5a16a412888ae945320bc12a85ac944f063c2794a25841213141038697040a1b3414484f09447009c0fe85e893db0ddc4f6890493d30dec1bc866c883b1c740098015002219b21b8c145083a127213fc27f06e1002e00589e893b3002c4ec44b1801612c24c9c00b1325238600588e0913b002c44e45e58016179238cc00b0e311b5e00586d68dc3002c3704073801601ca35fc00b0d7d1b5600586d48d1b002c3464071801601c201ac00b006901d60058074806f002c01b4039801600e234bc00b0d2d10fe005843e8a67002c299443d801610f24cac00b1329258e00589629207002c48148af801622ba41ec00b107921ce005887280b7002c02d4837801620da417c00b105d20ee005883a9443047c0898238943f0c9c1584a1d88c216ca50dc319060528660e181b6942f044c07f4a1588ae126a27ac4c50a8e13d2509c4c50aba27e22b5c5590b8912be2b584ae94230adc507c36f08a60eb2506c2cd078917e61b78461075d099e13385f8941711842db4a0986de114c1d74a0788362462357c40706a2143a014c55f090a172a013c1ff06da1962005c6af0016009c0148214940b105c2cf4a0386d2105c1c64a018d36236236ec3cb0db927fe0f6827893fb06cc137823c93f70a542f4498d86ee0ea2135c921046d0146135898c801f0f541df400d88e2171a005c00f001a002c028867e93f306cc28846a38d161a8c2cd49f78a8e22d2351c64b0cb2134c1c54053827a04dc11c40518d5e0814351859100a601442eb825893eb13dc2a9819293e70f9c2ca412d88c2235a070c0e101ba04b40a649f18c021a224f7c141093927b61a4840c8b43147412285a093d702dc10949e984a6095402d48e18b5616a426f811f11c1279e079840c93cb0a0c16949e384be1eba4f0c237038a08f24c7c8a9047607944c749df8e7a004c008868092d313144b449dd8266033a4edc4c7099219ea44ec3a5074e047c44e46cd8b121b324ecc013002a00d22a0c4630a81275e2a384f293ab0f041a688c293a70ab426e49d186d20fd2338c5ff0ce12256344863707e518c631886928be317c42c2460d86ce1dca235c60d08d520a61448347059517662ec858e89670f8c2c744b18a722252226c4b1010e022c22684b28963021c04584b0876300c401683b08c8f01243234677897a22d21e6c3cd1051090e21082430b3d151633b8544939f0a1418c82b0939b130c0b984de834b0da41c5410b828a042c24e415782ae06924e5c37506ee1bc21b8c371075919c6338851e93930d9c1d649bd937a101a4e3c52109b905fe0bf8514938b024411049c3899a16324e0c65707f526fe09b80a2937b04dc20649bb85da143a4dcc10f012e02ea4dbc10f075126d629485ae93670c5c1b149b18e4a004400a80130ce9262620d898892ab1a6c15b89548dbb0dd41d3430982320382004c2ef0c7e012436e8008824b0c2424d4091824a024407349af802619fa4d6c3c907c21d7a452c4671149234e23388d30a8122ee22d88ba8bcb16b42d5853b107912e625d84b90bc926ae22b8740935312fc3fb49a786d60db42f249a582c206da4b5c529097e137a4adc3670fc523ee071840891770cc424d48578e821cd2412c4cd035614423a0c367075d1ce61b386088e33005400880368c0b040c0eb86048d3f0884318869e8c9b0a5c32647158e821c1c2fc461d91f60d8a309c6130c391c461a782ca8e1b12f427847098d361c160fd86088e03) (ReplayFast.packedGroup 6 0x6a428840f781ee01c2586c565031e13ea585c1c5042d06c626681b10a212c1e07680f7160e016a582c407160a1032584c54712592c1e412807095eb1f743fb8af5116d2c1609b8ad49607273c1588325080d2c0613087ac95eb09843d44287850e0a141c1851515b22084118840f027a2bd257fc1ad0a2918d609e863495e716242668af295df081457746d180362bc4368813d00292bc61c18af095fb1634248820900e12bc600c830115e12bee215805a95f31f441b387e095ef047408f821695eb0d4400a4af3814601c256fc01500262b7a31ac079026a18d4207496192c2167a578c40f022604d407e4aef946a085a576c0110692290e1c28a42928b08244a24aeb88361f323a7c3c5077a0f5c3a74ae986320a141574ae780f609ca572c485080e2b8e1c1838500e92b8600a8adf802219ea56ac09715a92b761c1838500e5096602b805904b105a60d7816895b709bc138801295b307b40f2851095af04f409a840a95ab043c07e4ad38f3e0d9c3ce4ac395861f22568c41b07152b3e40c87e108ae1fea562cac50fb12b363fa84570fb52b2e264858c907320e43ff4ac98fc61ff450387d2958f1f7c22b87f8958b115c3f94ac388361fca128c25100b50b7e16f831f055d2b0602d82f90da92afe10285110a4a265452bca3514ad2af6099809b01a912961c184a4954f004c5534abb84a614dc2d54ab986ee27b431a840c956f24641c583690fa9289e0b68a26956b162410a43cb87961b7405b83a5064a10fc0058ab382ee0862558c3cb14751b7605b86dc955f03241e24aad897a13ca547c5cf151d23f614b88fc8c6318c411048538aae214a52ac3c714a92aae1638038955307ac27b4aa78022005433e4aa586a204f40f68012954700540088013003923ee44c8221082223ea550c68b12f52a7e1ed843707492a760ba82149537153454cc1f30aed0f3e1b383ce952f105c1fc4a95924a17f408d832700b52a46548840895270ddc4828a91880e03cc17c805a8c0f0f243034991849e2642547c9030a6a16ac2d4844100152a362d685a90a6b14d4005471189e61c4427b41b18362004a36fc5650b890e5e1cb825304aa1b7a1cbc58b042e2a341cb84b10b5d2a362c580b9042d2a2e1288a89849e016a36fc58700b612c436f4a878c5a25b2542c54b0a9a00421e6c58707992a0e055873089731fe420987ec8097012c25c4a37809628da01ec04b007928ae0258a2a9467012c519400b8096002a258c04b0961264e025899291c3012c470489d809622722f2c04b0bc91b5e02586d68dc3012c37046d580961b52009c04b002500460258010802b012c00a46e580961b9221fc04b087d14ce0258532887b012c21e4995809626522fac04b0be9240e0258902915f012c457483d809620f2439c04b10e500fe025803e90d7012c435405b8096016a41bc04b106d20be025882e9077012c41d4a17847608d409a8a16805f0dac1b6802e9503012c0358011002a004c01c84f894ff153c47184f1058201b253ec5230a2529ee0258431085a016a53cc58b06f20dec10a816d006929c605b8a7094ef012c00585ab039e085a4d7c04b002a26ba48dc04b090a121c48d4a758b0e0c9c19483a89463012c0bd889f09c20c9c5184a738bba222a51ac04b146929c64f5821514df0734536c11f04b1042e24d810b0c8d29ae025882f0a2129a61de83c507aa033a257c569095d265e04a80ce887704f44cb4437809610dc21d805a836f145428781e7036d196e02580130022005432d4a678a1e144c26681e5036d29960258433086a002c4c94a29809628a42d44a63823a084a4dfc5890b0e04ec4df4a61868e0a241814a5f80360bf40dc4a5d841a082c33a4a5b8aca172a52cc4170b35295e079823a94ab0afc1de4a538aaa170a066c0cd00e129464338918949f04e40514a4d8836115c49183670d361a6434e886711a21a2c3358919122a0eb42cd859f142a0a6408482b90a3a191a4d9c33f1365292e13481fb043529260638070947f28642cd4a3d838207da51cc82b10821d0a513c18d0339288e3a18a199082235a4eec1fb0f05276e18d830493b3114c24d49d393e2166a4d2c40f080e044c07e499f80aa113a4c4c04b002227624afc9890f8e105c3f2495d920e103c2038113064a113a4a0c11b04b524ae1f182e285cf012c009801500221a0a159c2e705d20c7c159490b83be067a38ac29305cd07ae0f5806b809601aa224c04b021e016a222c44500ae11222c0c58114451b2e365871491e314c44e946d186a21b42459c553144d1b6e26486da9107133451c41bb8ab2267a0abc1bb02ad215e0f189a481430d1c05044d989b228fa3a9c15d14311d3e04d89dc8e9713144ed47218096004c00880150cc11c66476806f8096004400a80130d2d01b602588b280d7004c38c404b80de01b403589b100961c8239fc20b0b191cd60a1890a8113115420a849a810b0b2c27b404b80961cfc04480850e691cf605b82148e6b05ec0d0408b841a1632025c04b0ea61d2c2e8808b009624ac3a9418182ba0602398c3df07491ca60da85108e4b0df444144ed87be02dc4cd408b80961d4c268808b011215ec2a488f08177006405d44a7929a16d2043c41b0b3501f61f08594809f115c1b3841b12b901360ad818080971c8426880870e7a13b40458089010a))) (q (q (ReplayFast.packedGroup 6 0x90413088ff067a1a3c34485430c5607ec235c2210c1204a41b3846a8cab1044566859507ae1d9a1e7c595079e0f4c5ec83cf07a619545f6878e8cab0f3c1e9865514db2f844024655879e0f5c3b283cf07a6195427e87be8cab267c53683cf07a609a45f9837d0822090444c868f0d12219c3158bf70442038c32a8491081e028418083c5012a00d4104821297ef07e42c1885f90be084a5f9c3cf07a61f2427e87b08be32fdc5f985f10e090f3e2ca841117ee0f3c5f94bf98f122fbc3cb43cf88220f3a5fbcbf50f392f8e49187be97b32f8c3d243cf959a1c141e783e90be11c1638288188be31db459284570ebd0f3e5fa8acd03f60f3c402895b0f8212dc14b85f0879f2b345b18803096e0f3a5b1cb6309fa2f625fac7d10fa62fbc3e14bf38d621c9c5f9879e959b1e9c405880d159a2c925f9c7af0f5a1e945f8ca4d11b11c16402895b113212dc3824bef88ae2c925ebcbd70f492fb627e878497d717945d2800a8be317c41c54be986ce23525f3c5d7157620f454645358a6a16b2543c0e3150d2f96008865e97c713f43cd4be189fa1f025efc37d0812101c050874e97bb02841e24bdb852e1f020adc15b006d2f665628b2496c72d8c5c88b2491ab0adc46a4bd78f3e1e743cd87a3163a2f5a306c60d0ee92f5e22b8922819f00640674ba58a722e92382c7050d1d18c60fd82410e86097c31847398e721f7a0b9c53b02e6138a450c8a10b5d0bee03c801905f603f42074bd5839a044402d4bd396f60be42874bd18f1e12dc3c844018b0e20f4200868695cf01e45734a69857629a25e7c2ff0d0d212617c88489207015c1948902979b09c40388b7d870a2df25abc4bf16ad2c463e58b1117152b5618d840e945b15242908a2c931b24144c6813515a928b625f8ad90a221d4c2714537907a14dc5164b4b85fe2d545a5882c973b0bfc5ce4bcb83ca29f41fe87009793173c5db4b55932a2d5a1ffc3ff16a92f1e5758810978b1e9c3cf879b15a624225e1c07900f6155413985c897831a2c5dfc811177b2bac4b04bbb84de1b840394bb986ee102456a83a8976f15242e146af89960c0435749678b0e03ec4b3872c96bb01545ae4b898f7e2d945c44bb58902170a5d9c7e1164e22643cf4bb184e22b6c00a80110d092ebe0648034975b22643d14731816a1cc25d5c1e302c206525d4c0fb00e92e9e1bb83df07412e9621985a88e630ddc3984ba385f22a2a5d0c82f0b5d2e7e1f280b30296266a532ca6514512e763438a929737012c5484117822a045c1094b998eb222643b64a3b87be28ea5c3c525170d2e5e4ca81b09573082c11d491783ca08da481c407122e102a2fac42f12061c042d488af0bea044455c898c93bf00544ef4927932a1534376408b924e022a5caca430d092e4e12781ad15fe162411d4b918f66115c3db44a3810601fc2514b8f883e146c2cd46438a4e190a5a2c24902ee2d120d8c4cd16ae004c2a681b0971b132c1808686971722643d34b8991321e6a5c3c2f911052e1617c811d00b5293e342841b0d0128361068a0d149e00425c1ca6300b52e06079840e94af081452b805a8c8709240fa81ad02ee074a24fc3710936179c1978643093d2dfe1be80fb041a283444b823d090606cc00846e1899a082c3704b7d841a2832133c26504cd127e41183570286127a549ca7b15252d6e265830116b52dd629282f906be0a9c216832a84a32dd44c8825096f7002c2d74b798c820d5a5bbca35040a2dd611b823501e62dba5b9c51d048a16725b8c45b08ba208c2f38421048e167a5b7c1ad00b52db641e8a9096d70be4195418183860602133c0df04cd26d65b5817d107a26d25b5c1cd0a5212fc0ba800b05f206da5aec37701722d725b4c263102d2d9e53d890496cb1efc5b1c7b108361eda576caed109d2d862428a528e5b08343964b5f917e05f441e48dd91ba16d25aeca7b07512d4e10280fb16a6213a5adc2bb05212d6604a83a695f70e0c204840701e60bd402d4a0d81f6213c4f08237081e29ec506811f0636113a4d7c011135d27e62a689f8941b109c57d4989802a26245064b5785fe152c2874b5593c229ea4cfc059133d2d4e207831b146a2d46454823b03ca06e25a7c383002a03e42074b4d88ae1f0a5a5c113081d2d2613489e2968f205c47f87aa968b081410843c3807200d41e14b43838a14525a0c7fb167f2c943d143cf8f5a1efc40587e10ff61f4415b845703f60f3a59ec47f09060052575caeb0fed2cee20d8b24951316bc1508a8896730d9c484457986860d442bc46af870626f435781e700292cde2e8893c92cb08cc28a45938b261452202c589080a25924b9c20b12e52cd608d80a2845708ac28a4b2d84162cb2599c0f904792cc612785ae965f132439f4169841613240b4819100252cb60da823c82d305a40094b2b8a922b02360c07b0d812ca658887ca964f2c4c3f04b119622202a006c5d3001925563fc87bd102e1f7c5638955116d2c9650c889891ff23fc44c4b238b3e2c861208782963f0f6c51d409b813600d2444c37d11112c763d687a308361e7258dc2610f4d2b1e56388169633221457a881292b7256c3e946af85fe1aba587cb0f00b52c5e3e587c312121ec258ac4a10e752c4e3eb841b0f851b6e03786db0d2d025604a80349623106c3fa41e78a1e079c28a4b0f8ac2) (ReplayFast.packedGroup 6 0xdce106843b13c2250405143718e461ab43c887890f0e1e343c7879717e21e6218ac4cb126d0c1604881cd966e17445b081cd090e26c2019c2ff17022d5200fc2e700221c8448780150026277c551865f003e00cc5f8427f80ee03e4204840f0636268c4cf844f047604742ec8243060a006c0dc4243860206d403841cd8ba22cdc2e388db15b609c457041578836192c34588e5140d024604887ab02ae1e543ef8817158e20243e7836704c2255446b86990f9e0d9c40481fb0efa1dac01d87050df220020abc0910f2a20243ef8157096e200440781cd101212dc40084b50ff21eac3e78815083622643478867140e0a4c40d877c82af02443ca8157102a173c55d883d040314d4419415781221f3c3d587f90836226434781fb0e71055625f89c6812302443c88be7129617c2048c24302aa05bc228894b02ae2f9c04884b7040212d413f889f0ef21a7c3bf427f8a3214844088a2310250806401880516761fca0abc78702ae05e45e8415582de11440aa87cb0fb61e9c1b382010caa2032100c7cb0fea1e9c0b784510fb61e44100880b0b9a2994403415582aa090e3c1879f0f3a1e8c39386b102de11445f387ad163a1d6412187af11ae29345ea87a48487121424385d114aa196a0aac24302a9080e325868b0cb224845fb420188360d9c44c868f0d22219c46886090cd6226c5038915076209fc101820106e2178430780a6848705bc228894b04862f9c3cc878911ae0d9c305424388a2090c4bc85b9062a1f843fd881917d21efa18ac49f03f61612121cb1b0ed9055e3cc878d0f2e106c5fc41558f0e252c5f3809181221f243e684bf0a42227c3b940918fa209043e9816f08a21f0c46b86990c5a1a2c34d86b90f8e1cbc1f88b730b3a2fd412183150bfe178c3128619048218a43e982610de61ae43e383cf03f6055c048821f06e6055452548539796214a305c69b13ba18222c2c3670b0a196430586991672235c3e04a558aae28340ef859711ef15ec47b8574921f004400a890e941b17442ab85c4933b004400a80130cf1243e009868491a712fc2908ad882f3175c0bc858e8b330fa42b3449f8b322c9c59287e284d30f941b0899c82af09a40ab41278062127a085c369024d0086010810a8bb714b45c9456b899629522b1c369152d13ee025890e894315645da84c50ad6158c2e1848b094110f62ed8abb087a2a32250c06d09f601bc0f2851715b20c74530449f8942127a093c021024d042e250810a8bb303ec506442987b2176215cc2b911a506de21481b6950708145a84a7780b229da4c7c205131d297e2428b4a94bb173c5e146d189961b4252ac58715e50f2e1ba83ca93b3104c4ec473188621cc2493c055124d28ce2b08bba94370e0c5ad492b95e21292487c1d1152923c61bd8a8291c30dd452a477b86c224aa36bc4cd0dad16e610e8b4882e7130c0b9452f840e2a72272c07b14bd116625e88f08787081452e4345850a286a025c1d10095030e0618740867b11640a1c143093909ee13285430b710206040827a85bf14845ab41cd897e14a44da84de82df24340b741798bae179429781790b52130441e81cd0396139416f857c836f10cc21a883d115e16ac0e5857d068a0d8a0bccba50a5e23820afc58f0b86171c5b08557158502761be83bf097e14842c684df013a057c1e1416f867a05e42ca83d7126605bc0db803f0e0a1dea0b7c179067a16541eb893302de1da247fc59507ae1d721b9c373121d05fe0ba8a3282df05bc0bf470582f628cc0cec1a1033a07cc0ca4179959a05e20bfc4bf0a42137426f8ae902fd05e60bc880b0fa21fec3f083670e0a206458088d50f7e21764bc876c8e0b05e446d881082f305e458b85f082f305e44a58b63067a06dc38287a30f3e1ebc22b8af510fe2f12382c33d16c605e44a581b711fe1a7c3fb41b7897e148426e84df15d205f40ba81b68d3f106c382885d11321a7c290889f0ee91c1625f870490bb106c44c868f0d3e219c290885d140d05e65b1894b02f20cf23b8c26311a905e63b88aeb02df12fc29084dd09be2ba40bc816f036d23fe3e387c30fa61ec412f88d506ca23fa5c5c1e70ea614525b1c33d12962d8c5c587a3163a1ebc5eac79f08ae2b4c46b8747097e1ea25c5c97912962c6c5b1470588361c125b1c9790eb92d0622b8a1895d71a7c5758b2291ff1f1c3e18bf5082223fa58dc7630ebe1dbc0c4c41b17dd055e31481fb12da182410f809102ae06245254b19856a0d541714b1791b6201a19ec33d159b17742c8433d92960cf2561c37d07a6262409a813917ba103a19ec33d0ec6165419e87f30fea0fa4384c4fd0f6d17c65948acc867b0cf42f8880b101a2ca458d8b8b0d12221445b87090fb517c619e87090be127160878213042a09645ea47098b2a0f4c5ef45f18be21eb43e8880310321f8456784b706ce195638488d68be30fc42f88b1d164e2b0c20d8421083e1f4c22b82411446147432a859491ff102407183ce8cab1ae439785e30c321f4c593845711ae1a64316869b11a2098432a83e90eb919565938b65162e0adc2c189c5076517c62ca86550be11c164b0869f96321a2232ac3e90caa1c143d7465596c62f5a1e7c41b0fa6097c0fd88d904821a7a087c097021e02f219ec41107e219541e787fb0dfe1cec3f987c70f461ff45a08bad096e)) (q (ReplayFast.packedGroup 6 0x1a4045ca6d101901a6034802b003a0df409382050b2a23342c680c70116258c0bb816d021e133c02b828f051602f4109823f102205642288a1902d72f1c2cf415986fa1d3c20740c7807e0df4102858d09220c540ce815902d6114423f8483077605e40438685018e243a0bcc2050cc21c84063c0fb014606cc063408791ae1a6434e868b0cd6021c38487f2810f106c043849b0a320d5454d841c82d7081418a837d092216340cc83b100e601c44c441598d062dfc07d8199112e120c03682e703e6067a093c01d018b23343ab40818416270a034c5d7036d01962ca870507a600fa015c01d12660074466803f0e0a00743c9837d097e05542908ae913f2164c207840d167a00aa027c1b9047100f620789db081100be0e78184804f074412d401f839a2bfa00ec091003e007459b85d116c217fc551401d803e1f7400f87e302f202445f38b270fc2007413187db0fb212dc3e187d70dee1ccc35e8205043a009c0438a3f0d1e1a2422e845b0c5222142da8543092e185c01e82630b060db401780c5043500f64338609071607fc0fe89fa804f12dc28d851d007a1a6c34c88670d16009c2cf80df047e17ec2f182130422188c052816b009e0e4430482950b01013e30b862904c6160c1b585e9030e086c0ac81a700ca031201ec2630b6a22ac13688d70a862dc441180690d26179c31385f3028a091c040401d803e02440bc8be7097e0b7c0aa8521018619f40d784df154600f433a801c807b0a8c1438b76803f007c3e6801f012200f459b85d116c217fc56f403d807a05e45f3801f100e1fdc1b38839024e204420d82030d32204c02784e91221049e3fb87ff06ce20e440888130a36147420d84570d9e1d141018923149a194c333827b024e0eb2063c20f0475007e01e809102f208145f380c3003e14dc24f85d111b6152418a8b610b8a114424385f100220b9c3908a4f124619e42cc860a8187081426681b50cfa2afc2a5801301f208ec5c38a34803f05e45f3803d01220814379801f03321b040488179040a00f45f386f30186007c0638a85033203ec13c801115da278411b8343009607dc2bb40c78332114407d8587040a048c063843b027a26fc11f8a35080a02941838a4308221dc419d8773056e1d9a0ccc0fb0b0e259c340840e81871bcc2c3817917ce00f404882050c86007c07d80c30d8206cc20782f914ad030e0488179040a00f45f386f3003e03ec2ca84cb0b0e0b84542827900222bb45bb8b7d046e104447a804b060e0d6422886c5047e15dc3b88199033a2ad42f2803f014a0b5448a833b0c92230406141998b0e12d4107819901460b9405f83670e82194c101880b17c6200a170c09102f2081401e8be70de6007c07d85950c86161c03c8123018e19d437c83eb0422067451b80a505aa0d7c170823f060e149417c8b6b081e1044228875d067718943b9891500620cec32588670cce1a3c3b78b150ece150c301864106ae28542cf87fa8de705e404882050de60e142c6477386ce233a3b8c7c70fa61f444a688d88c4b24543248867110a1a3c2cf86248ceb03ec1c2820500f2031c37c820f0e5a10ec33a46f981f60e1405186c90bb1031e05480c701451bce0488179040a2f9c01e801e8cfb15340d98abe803f0c541d8867d00e601c400f46ad9092016a340c2f9146919d607d8385040a2a445be840f04460be45c145e58152035c051403d929600f21b8c487179906be02a817d10e5043e51a805b01e62a0a01ec68102f2179404881af02fe043c02c83710b0e13042ca83eb0cea0aa41af817b007a1b145a9803886e314c426e86ad06e21bca087c205146a28dc109817d021e2a0a1b8c53106e11a062f286810f991bce18c82a3064a2e52340c5e50d02204a356c31905460c94521867c8d0302440bc85390a6205fc2f281af06e212d44bc87f706ce1a044058b2911b2080c34c468186ce098c46c88d50d322d9410187be86e30d9c26e831905460c94521868306e21a0233aca370a6226622f2c09102f206bc10284bf05be055429089f909be05d40be85e516ee28d402d828704f210ec0388385015a17622f2c2a905f20a8c1928a430d0a1a0433e86790cc20d9c3b84539840a28d451b821302fa02cc02d4371949e1d1c46c41af840a2fac12685e5060a06bc2d18b5f042106be12688bf096214e429d80f314ae228c4c781af04f204f403c828c860b12fc2948b5f09bd05e60bc8788839b100c11c417986e202441828179039a14fc4d487f70a420b7c26f89f90a1e14444ef81c301f2090c5608385041a09fc21d813b1669073604881cd0ce91a7e2e885c48ceb1e1c1b886750f32106c1b384570f2612fc48e467586e205e43cb4305860a1e3232dc9e103710c1604881cd060a1a6c4888798836f06dc515462590322b3c49d460f8cd62852182c8d110ce1e1c1b3837101220c143c6879902f226ac3cb80bf0836244448a8747014a161c2c484c10986231c33a460b966e17445b0841d0bff121c13885c68bcb17342f28ba51515127e59b85d116c2127c48784870b8d16e613885b88a6f14dc10680fb13f916e607c8b2d0b7117c61378adb04e200545f245b980ee121c5e6858586022d3a29bc561036628cc26585358602145a24fc26f17610dc60488371079f175c29b8a2a86e30c141b843b185fe152c18a886f00e9) (q (ReplayFast.packedGroup 6 0x28b41cc809c82d303f41b584a1098a0ddc52f85d5090225dc086892b0ab22c0c0b4843114f610b44ca83630a22061e0e0857682d326344bb416392ee13141bb882d081204d40e6410d8ab213142408163173a216454040fd86ee0dac07e842508e2193c41684a512ee04d4165806d037503f61b58559098a0bec1bb80fd12ee24ac52f82e081fb0dac2ac84c505f6252c24383710d1a22cc0c3804106ee006426381690d6e2c142068283074603f455e83ef021a03621b9c5cf0be90bee17d836a86e31214243806e86d7252c407435986c615da17dc3771086156426280810a6e08341458697051a16120c3c485090e061a178c20515de09240e1823a85c30b2c27842c58a9e21a2146c485090e0052145c377090a157c17f8b9d081e132c5d4427395ce09cc036890a84a3273c128851284ff0f843aa4251939e136428b41eb87c2163a0c3c2cb03f905a60e7828903f902162ae8516809f103c203811305f5003600e802f02d201e4243827101f217fc4bb800d0b9a2df4027801b0992082c5658237047a0df41468161049607ac4bc8084809f03e4138848700ee01e41b8819f07060814204828d133e013a0b4c02f003a174459b8b610a9e2a020a6c1bb0cf5045e08b814c82c709bc52d402f803a00bc0b484c7099213140b180f9027a07720b1c163003a05a426284c90b1200bc3a580fb04fe01ec2a986c1030e13e40368250830f0ee42ca4163803a00bc0b185dd08de061c1458011034e076c479428b803a1d2c0b4427f84f2067a128c1e3034d077603b8071041a067a0c8c86d002506064a685b282d7060411d4169805e114400e83cf02ba05a400d820b10da004c239848301f204f421d823d165a064411f81610a7e13dc15a81dd06ca204c2d986990d1605ac14341dd8846268c15b891282d30074017815d079e1144128842304fe151c4b48037158203cc0b481dd04560c044de850f082214643cc88d70d321a2c2cd879682d307340b48a8084ff007412884230f25077609d813d06e5067e32d823c82d315740d98517034e0c0401c4163895212ac2c7415d869a0d44278402f959a00ba01bc1ad0a4e1442017c01d079e00bc2c384c9098a1d2c07d884f006e103c4cf807b05e20b8201bc0fb02d2213a017c01d006e058c436828b005e00740b1886d0416006c1e7803704ba073407c827f06fa0b141b582cb03ba057451a8249033e0d7c0fb835909de15da1acc23f09e614fc1ac415d841608ec0ae821083bb005c0b681dc86d7082c278881f09ee14fc0b0823b047e0d6640985b50d321a2c0b5877e858b00bc3c9428d93460a3415bc057134100be0b1820b079e007401b825d0186151c0da86d7056e13cc28880f3031a1464290823b005e08fc1be87990f2e06743c684570f11058e00e825102c615440e784f1081e0b145d44163879e00dc00e81cd027203e40b1825d084609fc31a840f081207e4106841100e20a2427888890a7e1e1c1ac88130b6a1f743c7869906ce1a8c408435989ba0cee2b4859082c70f3c0b18ae30065058e00e816303990b8622781b9023e1cb215bc2ff0ab621ba151c07b051701e413c416995aa23e2017c20b003a108c13f801302d200bc509427f884609fa128c383070a08aa0b1c0f9005601c41c28162839b07f4036886b09e5058e00e84230812103c4d1831b0602113c115811d041a049c2ec4037803a0f3c5be816306fa08944738b2f006d058e1e78b7d003a1d2c128807900f615440e6871909e20b1403a815b04161b840c6816102c608f4079823f056a06644a78533004e16341b28813050e05ac347868910ce2214147828b014a0852147c7c311b21f1a145c7ff071a0e3c14b8b64850f2b3c3fd87e1088e0eb2128c3cf16fa007401b801b041621b40c880130a8e03e44f08237047a05740b084f70596094402b811f051909460ee825a83d703440a8813e83bb25e44b14037879e2df400e81eb04560e0c128803705122d3c207855301e613cc22781dd06520c842bb4251880e102407c81fd04370a2401c41eb96fa057c10d8547132a01bc34b80f315ba221a01bc3cf133e007427b84f1006e154c0f58383037203e421189a3047108ae01b803909ed05be00a801302dd089626384c902dd086e5be815f14260054009803915521b6a0c8c4f3032205845998a80803f10cc545883d086a20bc0d6801e83ff07fc2c582510a560be42d7822b081507fe2c68b6d10c614b42d741fd89ee07ac27841cf86960d1c27841cd89e60d3c27b418793fe061c13c41b7824e1cb41058072834f083445e419f946a0894025831d081506762db88410b3906660fb81c1039608d20c1c1cf0305061e0ef857a830b148425f89f8803b2b3400e417989c2073c26e415f805603e45be8b2d00e100ae03b80790b09007600e802b090217440af416f807200d41e2402b803a00ac045c8cd0ea9021e20d8b98805705e45f3801d005605bc241847f08a2165446683d3007e1c1404588d7010e2f0434c40878eba00fc38288d70d321a2c5c48185010e2c420c2c80b09fa200a0bcc01d005605bc228890d119a1e643b6876311ae1a64345806916450566261873e824f245c11d410f86fa25741df8a1b175d02f62be857303c207da015c0bd00561d52063c4fd100902f6466801c80570074499802a80d3106c3ae402b8056) (ReplayFast.packedGroup 6 0x27a06ac5910bba026408b810d07d617442eb8019097a23a426e809f0082146429985310ad202cc29c8aad032601dc36080d501b205040a681fd0de20b1424e86670cca1a2c44288d710321d0c3d741a1836225ba08bc29f057a23a404f410d8b2217742e88099097a06bc22c82a506f2016c26e86ab16ba06842b483c907c21bc438682b511ae1a6c468875f075a0dbc3b040998132164204fc4bd013d026625e822b041228c404c809f93ea1c3204cc5dd0bae12f411586a7041216341c283110ba2027c04c836514620ad416d836b12f2045c086436b83fa1bc425e875d0ede247414342db897a08ac1048311146201e403b82cb032612f4279856909ba0b6c2ca41e98e1a15440f44311897a08ac1c08934859b16442b4889e858b0a0c4748778856727844a0823684e709cc4cb4291824e09e2145c3c906ea275443a427380f204ec461860683ff12e43e741fd92be1fbc3fd84130fa107c615a871483db04ec0e441df8b12162c14841c9891e003c24a41b186d20d9c3ea418b803605b40bf818b0026035415f82b2834f006406a41a180fa1dba0b7c3bf019605ba087c8d710822c8a06bc5bd0b7e04fa048c97d0759013e3e98bdb100900a608787ce801f013c014801d001e11c4162406f8a4e1a942ba4029801e11c44078029176d01ae0be84de80531754007c06b001e013c162801c803f0a24165400f812201ac0d3880f01ae007c01489af001e1c9409c854912e100a61be804f00f200a42af82ff112e20b40d080f1133e113c4818a66801f035c4d7806f101e007c048837d00d615241b889430da20b34007876a80df203c3fc804f0f9e069c40a841b003e1eac048837d01ae01ac1f889770ab2131416482c304ba01bc091889904820dc40fd868f0d12267c433862b1656088410f810103461444290810f072602340738613014d069e0d8880e807b03e401e400f8196003a0b7c01102dd0246027880f003e02442ac84c5034e0bfc0ef41a7901e007c035804f012225dc4958559098a1eac3ef87cf0ff2035c4d78139025e069c40a841b113213c434782cb0ed6219c48a80a50391069e2628977135e04d4097892b0ab2069c17c879515fa002c2008bd3105e0484059876a83bf2f3c28b885709e505860b08192836301ac5e441a795ae1004207401f901e035c035804f003e0ec42af82ff10de2b8c572840f133e03cc07d805b036219fa00fc1a7135e00ac138801f051506c62658848834f157c0d885c2803f03e4596801f00e214240d3401f803e07fa0d8c2ff10de2b8c5728b6d0b4606b4289410f8f7a0a5c40040fd8f8e209c3f940d7809e035c00e856500d621a206bc04f03be1f3c3fc8815083601ac0f881fd04de1eac44c86890c5609040f687df0b8609741be807703f60884071876b0812035c49583b911a623d440488010efa13f43de83d50076043c175856f0361035e1be840f04de01dc07e8725077a035c139877c85bb006453442d98d1618b412088fa83e3013c1d581f1012214dc407428d82aa1ea20fec5570b9507c603583b9101d077e035855710a907264c0877c829b0e0c14489a480d7013c242848703920a340358011002600e40ef814d003907a625e81fc83bf246c0e4c1df03922834027801d098a121c24281cc83bf013c24081df039214dc04841df809e12040e4853708a207a43fc87df0f9e1eac40a8367083622640ef868883d315842e7885283bf23043ef84c5075a0ad4586877c839312140278557101e007450685d103d2077c2c784f911ee0b7447941878fea1f1c3db8b390fad013e16c8a7b06d615242188995104a2e34188804f16ea0ddc0e4818700e22c1c10480b1014604e42e5418786d6252c02781f105b2152453d8431132a26bc1ad82ff030d0c36262871885b30ddc1b583110a920dc40f8882d009e0b6451d841c85b30ddc1b5882d03e20c442a48371136107c6188894b009e0dac5ba854906e60ddc03b8537061a10c453d899507462e3449381f103621624201857700e60b643ca80b1014629c406942d9878e0ef41df82d916b10c36188836b094a01dc186804e877301dc03d8977098a0732188c36b07720c4453d83fd124d0ee64a5891a8747265458743598ae2076c28843118622121c1b5804f053a0c3618688f10e622e5c039431192960dac1888a7b07fa249c48d431192961dac5d3804e861b252c3b5428b84e2172a0e4c94b0f29068603c82ff134903f61a3828900790276188830d0935013e027836b0a9202741d1404f86d615240d0804f097e148416f861d0a22137c2bb81db0ea5013e4a5836b013a152402781c90f29013e4a5836b013a15240d0828b086229ec216899501fa013c3ca40fd81fa26ba145c36b013a0d640d0c09d06d6252c5498537051606841d8c5b9135d0e8e2ea85c283930ddc03c8371086229ec2168995104a0d8c2bb81c103960724418894500e1013e412837700f60bfc02780750a261b3405883918ea62c2a1b8c4a5080e102417c80ed132a2c1a1acc377094a2c0c5dc42fb897e05e2145c55f05fe21bc14542e189fa1fca0d0c42f0a5a2cc204ec94b06d612142388549013a246c40487bd09fa1df440081f3097e148430e8576830f061c289416983ea05dc0d0416389fa1ffa086c04101b103f60f88358813b03f4240836b12ee0434495816902c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1db2064c3d50076032c064818b007100d606580c9032200d207ec4f10b0e2abc11240d9821616ca06ac04b023e132c19282851686016a047c379054a0ea402584e2800f1a2c3258369140a166c1c581bf02120c4c2f580490c2a18ec33980d5014e001c0478a4481ab192c1b4838b06260a5c28f4069800e02342b189d1066e0bba027c055089501060208acd013216544a5890d00d2013c06a80d901fa1bc4466876f08aa1d8207ec94b01fa086c40980fd0436243440880d501fa2334086875884370df4188410d921a035404c8acd008216544a58069009e036422d845d01fa23341e9875d07e2226413082410d1e1a243488867110a18ac33584a30dc61d943ad829707160e4c415858306da0884302821e81fb026456680410b2a252c4868069009e035406c80fd169a1f4a07ec94b01aa2434566804f159e0264020859500d2036407e8979058a2b1422e845b08ae2e4439986f717661e7c16d82970d1e1a2413082410b060db443388850c5620ac110821f0726040c0eb861081fb1d7c04c8acd008216544a5890d00d2013c06a810d01b31ff43fd87c7175a1e8c34786890482219c442862b04360fc406c87d7123203f4133c9790ec5036643382610f8e1cec37f83d301b215fc2c1882b1156087c0eb846a84371f1c37887e507a60da406c40d5809e01a44a58595159a0034378826701aa086a0c4c81908aa1fba06ac81308aa1faa027c069009e035447f87c281ab013c486894b00822b3406a81890ffa1f5c59f821b959a165413387f68313252c02781890fc623343b74189959a2434034804f01aa0624433868f04362ecc4668086843701042ca890d009e0354433868f0b3e08fc1028213043623343b4826792d213141db842284371d7c05980a90fba1d2c10d4189813201044868069009e03540c487d904ce003455b82970f6625e43af4267964a1e7a0c4c09900821654486804f01aa23341e981890726235c05286990d16167c11f8213040a081c1048961155625a20c4c765052e1d6a06ac27f0fc1013e04c890d00d201041478979009e1f4406a89190c9223040c489c8809f0a3c4bc83ab013201a44a58041159a099c3e9804f03420b1448c800d0c92219c3f886370d1e0fcc2cd82ed0a322c24409426781322b34020894b00d20a3c4bc8267168202640208069051e25e416c896112d20ad459283ab0f4a1e6c3ce8ad310950b66020809900d2167c11f8acd12960a3c4bc8267040a084c05280b301521d2c10d82d90f99086e4b485470dae086c36a42d9922a1a54324426787561b0c37f873b0fe61ff43e3836b01fa2c9448c87a30c92219c00688850c6e229434787e50b6e0fcc2cd85a10616099a147c099121a01a44a58041159a1d943b687630ede280451f88d910ce1d7434c8a0706ce134c1014069959a01f43b1807d0b2a252c03489ad021b115c3b7406980fa24344a5876d0ede010403e88a7007e01a451388d70d321a2c2cf823f11321d6410282130ed202c435d866c80d301f43aa4041959a01044a58595121a043446683c907a607f401f837d001a289c14782d900d22ef4188c969058e0c42034c689110a235c03487fc85b307f4006837d0822114420489c50e9e0824555428f921a043413fc8cd0ed90436020890d0b2a252c566810d12f20f840fe828f04fe0a1e40c8af903120a1a147c58707060e14115818d0e2109fe2ca810d07c22b3448681fd001a252c13f87fd051e0c445e3428f963a07f4208828f144611442528bc6851f146435787f684ff252c4868595021a0f8456681fd001a2c7408b8b270822106c3e9828f0482115c34c819d0d1614641b88bbc821b2b34020890d0ec609fc08682d9001a07f216cc8a7168a00fc51384110eda10543b08afb109e19b2086c27f159a01044a5890d0ec6045c08688a705b200fc51342d9921a252c3b7875f0eda1d644f488d9082a07ec34c82d90ec109fe3648acd0082252c3b1876f159a252c2468451121a10443b6841b0eba229c1bb803f144e09fc3ac8a230a321da41b8c6af062109fe2468377040a163426388c90d7d01062ca827f0081022e20a808b0fe108063fe87fb0117098c0ce4041959a0104208800f0ba208040fe404181160102188c969098a124449a803883130ad44b48810821b01a43b640d98f8e03f41c54041959a02640c4800d0de20c440fe80410fae1ff43b187c712f2235c07e8a510d3501060c4800d01320c4456681fd029a1bc402087d90f861d7c3f1897911ae1ecc326869a808302640c4800d159a1bc4188814d0082026440c87d30ede25e40278a071026192441f8968808323643aa869d0cd61a6c4688867159a07f404c814d12f201041d783ad093a02fc15a814112d2036405287eb021a1f32188c2050bae28ac12685ab115e2bdc0b5c11302d50626486860d062225e43ae83710ede1d643af81890ed90dc6566877886d71f5c1b387c686232b3404c890d06221ff440c87d308360b12188c2db0ef2045c22b88b70d361a64468868b075a0ad44b48bbe85b71f843ec8b130f861ecc47e8bb2859b115c45b887f13910b1602787af159217bc44c41b188c227220d0c95b001e05320c9c5190b3905360d081b10f85045e13189e2821b280c1c780d58f7e0a5c401409982fe026408682c70132043414180d50b29043625e870d059a) (ReplayFast.packedGroup 6 0x1ec3a9825488330f0c2c6440b854a0ee2202c379074a0e8405a882f1511100648688190fa61f8c3a886d9101a00743f88a11079a194a0a1c0b70285033e1ba83c90c0e0f0409d80ce872f02ac1d2434b840a0eec0da883704850956288851506960c0a10cc41708c206020bec5470a2105ce0b98127081210341a4801282e703e44284143811e05f444e83a704260a94104408f842a08642c4808f0411019e033843f04a605ca033c397028612c405c82550752136c15280668287101420088a10986050a202c397075210061568b7a82e7110c21f84b102fa05cc10b858904120a942714173887e05f422184b1073e138c0b9814287df170c2e2826f03150ac60db838e819f265c06782b1074d0fae08d823887c7174c2c843cf8dbe0f3a1c7c38f0b8d058e407876902c625e43dd43cd882e001a0b1c163100e203c020879286af175449e81b70b850cb61e688b485ab11d423c8012858f120c23f8012806b0b1c1648034853707f44914133836e172200cc0190266005a00cc09b0266006214cc49b093a0c3c39a428d856a283a010c02100821e0a140c49100e1021e1f080ba80431e0c010894b0f5d008614087a3010e1e7400e87a108aa113434d886700410a064f98758810f1e9c453879b0b2222443cf85d10bba1ebc08b87a311aa1d641b780870f41050e2608070820f114c3288a10810f01f400e406986c224ba033c209042d00861b4841307160a4c010879b052e0a343d2402189320da448687ad05aa1e8c20a86b10e4e01043d380210c92192c43386370cce1a3c08383f30936167c2cd830b065a06fc3234021921a1eb41b487a3082a0e2c16a802100ce1a2434886370cd60fcc24d809d05020cb414d863906ad019e3d687a312f2021a010c90d0f5a0da43d184150716280c1c482d50d621c9c20c82950286037c2d085e30c3218f403386570cce1a6404380210b3215043d7406786d20fd41f9806901ca019c17741438f3a105c1b4868f0d121a4443388d10c6e19ac501838b05260a5c14c879b07c60fd41f9808d02060fac3d181430936039419683570c8a187a1f5ca730ef6254c3cf43e387d61e8c53983e30f3e159c23087ae87d7115422987af111a1e7a1cbc39702ea02c2003c64b000e280a1e7c1b70b8d03a607480a2876f17342e2437f816216321acc37f079d0c362ac830c83c307841ac42dd86fe0b720eec0f503b90dee1bb83b6840f081c40e41d98a8e076207fc559125902c61bc80fe80e302c403840ef81de01c2074c0e900e103d607a8070815702ac03840a9815201c207dc0fb00e103fe1bd8070812f025c0384019803203fa00bc01701fd050e209814287a7098c40c43cf8dca0ef2068c85b01a10f1e3b389090eb50eee35386bb00e103c6078807087730f0c46543b7816a10c41d242df80ee0b7a1d8c3b1049e20ec21f85a8876316b42218992839b04f40e640e1816e03821d7c07d0ead0eb61ad82e887470b1c35b438f84e2004a1c2c4770b850e0e2448a528703157c2b0801280cb2334032407580ea1f12051c0a300e10dce27e87b486131e2437a8457001e1e62106c0b306110826103820900e102b6056807080d714ec03541b788f611f40094165836e049c0b2820d00e10dc61a6813b00250dae00d84c90e2108061ec887882b7006c00b815b09bd06562a5854d0025060e44a859a811714844ca85230a9a14042a585470ada13fc2a48013026a022c100836b04ea090c0ca818303361dfa1b5c275066f081411d4201840215a42a48591102d08062a485470a46265429084ff0a9a152c009808b025e04f409a85690a0214fc28c825d04ea08ec2c5840f0b22237420884af0dd5022e097813d0ad214fc28c804b15ae12bc11f825d04020dac1b8825d011607f419b4371849609d21b5c8190fde1fec401880b08aa16ec25b869906d619640fd87ad04961e5a1b5c36f06d21f8444787d0840308fc12e88150b3a1a2444285b5102d022e12e82770de20804084808b066f129c3cc431d8a22145c18e830286230e041bf807085cf0c941d342df847608d409a827885b709c41378012815f02bc03842d9894a213c03842c58706221a121c1b51571061625f82df0a42061401b850f0a22004c5608243070a213c5b6811d0bb10abe20a889512f50a3e5a388148457131418e8a61045501d622a87c680e70e141c1807180e201d40398012845713fc27842258a8e13142928577062e143a076c0ed0819086e2a98551002507a626289d683b3131436a410d816e0f6c08641c7941621fc2fc40c9857603220c8c6370d1105fe01d817b146205fc38288ef04120a7c115418b8916122400940bd8b6607642db40398e361d242cb872a805f0c9c1d040158bae0052012c3a1074a0c9c2244015849a16b40128015001e10bc0174025849a16ac2d68329040a005c531899300b6263c04b8a76802b09342d585ad0652081450b81c71705004e4d78011802226744bc841c8023004403e841c8023004c00a80110d0a009432f82970b22175c2ee85d105ce277c5538a4f007218cc00e8041136100e61b489310899009616a802502aa2b7a012c013002a0044342803903d2007437e89b1004a1c1448682e7082e0da414982af063e0c9c1c580590c9202f444285dd0ba2277c2268aa6821b10e41d2410b874e0c94492410980fa)) (q (ReplayFast.packedGroup 6 0x1de2003c389003a257c14586c3119a061c003865283c70104155418780c2061a0c4c11502a104264868049809201043cb404983c6255c084827f0fc200744a587fb031207f440c804907a622da024c1e302121f4402483e90ed9036632988d10c961a6c48c838d052a0362024c69b00921a72143c0f5046d078e3b685950f7e04243e881e31006252c1f383d70fc22b3c143880b003a0a6a143c59507ce0f5c084894b050d098e198835716f1078e0f189f30ed9078e3b6894b1032098c3cb894b0ff609fc3f0885d0f7e20640a18af901322354405416183c60582170c5d1112503de260895080c301842c885d10de1018607b804100c103de03082e1003a01f41bb82fb08a2229c224803f14f61c1417a8491094a2d9c58180f717710bee00682f5007a1144549819500b22e3423c806085c31de4170877485eb1fdc3ee82e188ae114c063800f05150aae3db82e10fe903a61bb842f174203cc4f3844f01d1066e5d5819a81070aac04188b885bf161c1d2420d86be0baa070c03b041a0382160c2c10759012643388d1009107762fe81dd12490a2e14587e900821e2a145c28b0fce0dcc4bc876085171ddc3c5817b06661faa13bc1df078505261c3849081b7052452480da84e7195c32941dd84e60a2a0e8c205036a0dfa0a1c3e1028506e605883a8809f0164027419f80e20e920a1c0b7028614bc0584179816e0f7c01d8a3b14f203720b3c58b08e9023e05b817b011d05660c6836a81db02d409040778982130c0544053946a049a01ec03d00ee058a01ec03d06ee00ac18084cb137a29ec0d68aff03a2014a01ec0f901da2414217843b07862d9c00781590bbe00f40d682df0396012c1bb840f0b1a141c2ba415981f203b4482842f16ce003c1e189e1007a06b416f8249047e10ec09c841106ee031c13b8081014602ac3b6859f0d1222143c488d90f1903b601e83c306ee04f409d83ff01da26f201ec377078601e401e813d01f208f40ee81670b1901de1bb82fb00ee0562076c0f9046e278417c8b2d01da016a03bc0770a4220c435781ad14f501de15284c100360bec07c8077033e08140bc8b67003601dc1bb8a7b037226f41d4805305ea2a2c4a0415982b20ee40ee42fb81f204f45b38377073e0bec07c813d16ce04e41bb8635054a14841e189cd01450e7e07c813d120a2d9c1bb839f05f701e40bc82fb098200f223ec07301f6103223cc0c3146a06b407d833688e300c430041738ff21f7c5638453001e1fb2074c37702e5012633580e8808f012402343ab875603c21e6c263038d00e601c8670853300e41e64001800200e414c40078072001a06cc00100720362223c03900022dc221cc03914990ece00089a6875700042f0435d800200e44114357807200043014309800200e42f641f1807217aa024c0390091069e01c85e681e300e42f1406589fa1d92031c88306360952018c1fb0f5500b640b87ab1012200425b86548033145c1a4831c80130f541de400580320f02000c70f00021c1c02086e8800717142e18ad90315000638780030e06000437b84fd12661bba001c6e700021bdc27380650dd1000600087170e1e17442c8870e80031c3c01880f10df60dbc0168461076a194c32b868b00c6001400180010d42069c37f890d0e2610541f983f503e225ec2cf851d0a36041400441f181e21bec1b7802d006211841da81a70dfe243438986530cae1a2c3508106834f00c407886fb06de00b423083b511a21a6c1d5847101e21c2c29f85dd034e1c0c27e84b30ddd069e2ee84bf0a4205542b9835d068a143a083c039082a25ec2cf83f307ea06fc18581050ce103c638784e701e2080400e40f1801e1c5c37f8447001e1c5c37f8457005a00c41d940a5816e13b4182803b029208240d380dc8107161c26184c1087101fe03980f101450186184878c80bf06d40d680f501d60bdc02d405d89fa2022023c63f05dd0116270828310e1010e020875680731d2438d803913e61cea01cc0a50e661d2423c871b08fa007439b80390ea2118439783570e9a105c02e805f008a018402180470d961c7c03f808313b2041c334872b10ce23441f4803b140e07c44e440398e3611f439783570e9a1d2423c801d0e6e105c02e805f008a018402180470d960294399807f07c61cec08385d1007111f603e8748814b1d24448847d0e7611e43a4872f003a1cdc20984a30cd2199c48688670d161d345018899140a0294393823f0e460814109447d90f61d2223cc74900821c8a1abc90d0e910ac62ea8357127a1554158421182f608442c488eb041111de077805a860b0c1423ac73d02da02c2182c0b70e7a05dc54f429f853a0e820bec52102f901ae4b5830500d614a426e8b8b053e0c64574843f16f50c1618289b488e31bec50e86f688d713144fb4459818e205a200c1ad0475031e5668595018e0f843b740c7818e0fa43b740c78f321f043fe80c707ae010420040c78f8200fc3c087990082203438280c6889f0c041e141cd897e20d20aec15d039905f6262817c889301f401f816888870f0c11d40ed80e6047c08d80ed0602028a21dc42501f211cc482443981560e9a12ac01b099a095220ec07301f610345d181728553210452c407b8ea601ec1a240e992320a4c24d8b191391033606680e8853f12fc4b58529171613741a282a9053e) (q (ReplayFast.packedGroup 6 0x1e405080ab85020aca050c0b10216028a045c019002a1b841bf84c50a1a02c435d803d036606b4077809701ea016c00980e9014210dc1928321074e0f7404540a1802a1b841bf84c501621aec04b8019035a03bc02d80e9036603d4009850d007a0b7c1d483d907ba0c7c045c2cf06a61a7c246403d836606b401e8a9314f6004c1a489ed08fa08cc18a4019802a1b8400c804f0b1214d41e1404f8d7603ec11e4019802a1b8400c804f00c71aec04b823c809f013c00c80150dc202c42c482050786145c14283a107c202ec4dc83ea809f006400a8a2100c6265437088c50a2228d454585890996025c1594019809e0064031c3290636144a00cc015009e288400c404f802a1b8405883a507520f7420582508033016c01b801500b61b840588589097e264400c80278402112a00cc2df07520f741284015802a08c411786bb003202c407d809701de04d40b289950a26009c181834506360ea2013c2a3069221a200cc015046202041bb822f0d76133409a8165063a006446d82a2802b028400a8027036a090c0278255121a0ada027c027048620ec28c823f01020dd40da84cd0036028412e804f00c62b6c2af801911b5018e0248061033a031a027c027014206d4266801b07c60a8c045831c809706d40258062804f243401386bb045a132c027851701161452027c0270162005405082f7050a013c10086b2809f0f843ab40278162005405083c30832009c286823b121a013c15b83030692236a013c0ab0ba202ac138826f002604bc058841907860fbc2e18343004e08ec0d6850303a2088c05181eb01a5088e1cd858e83a302c414b80d3014602bc02d832b073a163a013c0ab032609c409783c3016200541118513004e012c057829701a6028a0c9c5cd076102ae09780b108320f0c151804f0bb610fc0558013027215ac057882f1742088c28940ab83ca049c41d8512809f005405082010eae0f0c05880ab052e028c027813904b60a42097c0b108320f0c00a80a104ba14fc2848165047609c411f80c7121a012410081b90f1a1054253410b816203a406983e105ce0a5a074c3c90215005605081b9002a012410286bb04ba03a42c3836501620dd40e88243047e28d4125834b0a7e2a940b28079025e09c406385b50d321a2c32b819300c6220c0ba82ed06320c5c0e4806107e6105402082d305560f7417141c987b212b20c9c193009103a610286bb0102108c14080a3027203a40b281c90446084a0e4c3370a2629d451a4165870227fa074c50d066e28d418d8319075102861bb8081007a003c12e82a304f227fc0508905081a0c0420c8297098a080401e81c9114e0772050c00f018e0ddc04080e9009210442128a7b171a10640b284c5047e012c2cf86ed0d120ff444285b700c20f241de88a70141096e08f825a8087009c021429781620f841cb428b8d362344504875e84ff1a3c46885f90ebd099e4bd878c8423132c28180ef0475021e1d080870751083e01087aa83a707d40e941a7834e17da101c50f136615ca0dec4cd0e51029e325866f07160e4c2bf836d014e18540f881bd037e135a0f1c3b10b4623140d6843e821f15242e7810f0b89073e2a384c514c213c209bc973165a04dc088801683730a2c3f64175946a0ab42718175041e06e20c3c0b1053e061a0d8c3090a89067e2ba84ab0aed05fe1b0857280bf06cc0d6805f00260bcc272847682f3146c0d340e187be03840bc407782f601dc0bf418781620e841d282a7015e016a0adc0b1033d055e01e86af078603ec11e89ed0366004a074c3b1085e03a41e1841c828b08241dd40e9885e03a42d286ae81070f7c04141178af22972087c27104de004c2aa852310c20d2428982230b55041e42687bc8207266c4c083d5017e28243ef40c58b36167c06f81bf062600e203bc0771569026606182d880a305144a34043836a25cc15b8254803f073c00f4007959a001a011c93d0706062c1c7400792960e2400380230516003400e80c70836010408780c500c1008e00380c700a21a64345845506d2195c02184d10132008c083409980a21a6c433800706d22b42028c099000d010e02180070712061c145801d02060144020878e82070074020878480a3001c20d80c70086061c145815b0d2219ac344862b0d1e219c1c4800d022e00840ab82971176237c028838b0726160c1b682410442087c08181d701ce186c1ae41878132055e20d86990d16056c0ab828a82b70e242cf801d001a010459041578836031c34c868b0b3e166c0df86570d36219c1b4845507e60fd4185810502b621343c2804102ad056e363803882af106c063869b10ce213435a87b908721d6c46687b28087001c02180c7071200741458455013f235c34d869910ce21f414c40438086001c06383890836061c25e8041013e01843c4810f06ce055c00687470ca60a2c2d9897f0361027e25e888b058619dc04f84f70ad2056a0c3c1e30586061a0f1c00700c2031c1c4841b00821e243c7810f06ce003414580d903620ad40c3c96902c5026622680c680870e244bc80990086007204cc9790eae001c063828b12f20264020836908361d9c2268699040612dc3b24099800e031c1c489790132061c1454099803a02643ab418792f2113434c868b140a08fc1088756800f099c3c681e30132078c003803f0e0a) (ReplayFast.packedGroup 6 0x104012c3af003300340038108801b1f34002c00d0212001c002859507ce1d7200bc51905da060a00ac4c50366284c1158084801b252c4868049000e00143e386b9001a06e40fe821d018e01d438e88d70d361a64468868b0cae167c11f8245048e1e1c1028015029a05243e183f507e6038c185875d046e049c07882790c3218f410981230152039413e80c105de0cd41da4015921a0124003800511fd00462c48210800b005400c853f00220d941bb81b9016225cc596811101c6009c0028193105e031c4e5888311be0bb44e08698800b005400880b106ee009400a8011016225cc5968111132a005400880b112e60924013800500c20ddc0dc8b2d0222005c03c80e300960de42c583650b0e220c0ba82ed07f61974468859507ba0f841ca82cb040e085402684f7078e1d7a013c015002202c4596837712e6044400b812b009604dc1ec8429095a009451a8323062e220a012cb2d12e60444021401180320204008802501ea0652012c011002a1aec2658233004a14541428027144226da013c0110d7608cc26580250a2a0a1417b82ed010200f410280e30402021c0dc8005003214fc208844b0326031c37883f7145e16ca012c9950032004407581948023006419d80150032018c35d80810022013c01383a7075200941ec83e1005d009601283b0804f0a84013805a805f0f7401e81b9000a018426580d10d76006429f801508220e6422582f704ee0ad41a782d10ab2031c01781410b661a6c34e88d10cd6262c24e87d6809f020400a801900c600f40dc80110d7608140fc84cb04fa001405d83e10402013c0308055011206b4285805b060e0a8413b83a109ba10442a482b50a7e031c1b780490b661a6c34c8949030223443048657037e1e3c1da83f509761aa406081050755022626582390a2a21dc14283a0807b00f44184055800a1aec1028788809f0ec420280258b4e25d421f4011802a006403184cb01020014008811b023a02d408a823902ae03440d9850b009e0e7443c8024809f005400c80630d76001413b86ab069e0f641ee82d1002615640854011802a00640318011050a142c51083a8802300642a48005002a006403184cb0b2a0f8406883d90102145401e81b90d76089c0f3853f018e123437880110b5e048402481410b6602bc34e40118732046413b813f069e0042012c025005f123409f8194804b0e0406b858e800b006400a837501020094002802f01de018a017c37507921aac02a805709960a7415282850506033c0f383c1077a0dec05a8a9f06b2032c1a88492800b00941ba808100320054002805b01d200bc0278063878624fc20c404f86ea001402d80e90d76081446680ba805f025c35d84cb05ee2592002c02506ea02041e48015035a00141d0892500c6009e2c483c3050a2bfa002c01506ea0f240128005049e06b402c802713c216241e18aff10620a24225891f0779009e00a837507920094002824f035a01640408229009e009a002c1ad046a08e42c483c315fe20c41448004804b0dd41e48019002a140427d8239132a015451080248033005437080b1003206b40458589078602241e480a1005e016c355829d054a0a0c46680ce805f0ca401740a18a1e208417b86ab00b5022600c808b04660f0c2c480150dc200f40d981ad01620224287882105ee0bf402d80110d560f641f080d10d3e123409f8119022a0ea2044c019011608cc11383c30b120054370803d036602c4044801101a60a0c0508429076e078c417848d075202ac08a80d1027d028604583c301a60a0c00c81b3011200441198589002a1b8401e80b101420ea41d083d907ba0f8416880d1031203b2050c08b0786034c14180190366022400882330b120054370803d035a02c421b83290142016c1ee83e102320b4406880ed827e0b8424640d3803206cc04480110a0a14640458233044e0f0c1028589002a1b8401e81ad0162077c150805b121a012406984370732046403e80d10b1e04fc2e8848c81a7034c0a380ec81a706e406880d30b1e21e41d285d1022a042e246813e81a70f641ce8061024205041338691015f19ac458876281570f8420240898156146404583c3003206b400a86e101620224141834d0752172c208843f086e031c0248061147d022600c85050116081400a86e1007a0424100869f018e06e428c848d06a6099c1aa856f0d22163c33583e101121d8a055c90d0032141404583c3040a0054370803d009214642c481b90daa047408a80af01561e22057c1df073a163c43c85d10ade12341a940ab856a0d341a085cb0392031c4c5898504cd02861d086b306520c6c287408b802a1b8400c81ad01621aec1bf88cb011608dc05080ab02b60e840c38a41056e0054370837f098a028435d8297003206b4055818703ba0b3c05883a5012a02bc46583a114820c7c045850d007a06cc21483b7091a05441a9813f002102ae48680150dc21aec04580b101a602ac05140d387b20f2403080150dc2006401e81b90d76028414b80bf01a604ec2e580c7079a1f5c14588d6814300540458237047e1b8405886bb003200f40dc81b3035a104408f843f086e016c02480a10022042c05180e9017e29240f685cb018e09fc2cf410b8032005437081ad087e022c05886bb0155028600a86e1003206b421f808b046e047c02d80b10d76)))) (q (q (ReplayFast.packedGroup 6 0x167a007c00508361b4c3ca824516ee09742db82cd0d361a74433866b140e027424d82d7065e069a004c003013e1162001c0050b62003c0dc80030086013400a8009002207f40d080330da61fe440a880110121f7c0b987cf0036248c01e80230526005c48c401b800a16c40d0800f03fa06e436987f9102a200440487df02e61f3c011803d12461ef400b8ab7052a006c334866711a21a2c32b845f0b42011c024401b800a1b4c24d83550ed60a6401d8653051a0b9200bc6490c96219c46086670d1e117c24d85a1034d004600a80090022013402180030a92013c00284cb0a1e0bf4176801b001e06e440a880110121f7c02480170dd612dc1b7865d0c4200bc16d86090d2207e4135404f8082003c0dc8043009a0054004804b0066001410488150fbe1bac3b580050ff203844f587bd047e261c508403d848e0142011c51b15420abc3338124801300143ca8005001e010c02688150dd6000c4008033002a15240dc80090f562264120868f0d12219c31580230f7a21343e7803104be087c3b581a304a21b72011c005102a1bac01180e10ed5008e00287ab11321a2440484b70f9e0da42384009800a00cc008804d0086152400781bd10b2190c188802308a2172c16d803d0f7a0afc470835b05ba00241e2844506a6053c04a809b05e6016c51a8120807b00140018801002a0172011c0050a9200440de8311040a008c0078043009a205437580151012000c400803d0b960b6c003800909fa1ef2004c2bf001100f600781b90316013c0d989fd047e144c071859f05da06441fb4033800a1df200ac549001e017c0198859002900ce0088549098a03fc00f80050022017c5098549037a03fc262804d0086003c47688e309e20c3415e82db068a29841e180330b96089415b8317007a0dc40988197077608341f680a91301007e00f84f080bf004407f8549098a144400781e910ae01640e74017800a003c40a87ab0dd601240c888988023003c2938011002e08ac0f4885703dd005e0088519009a010c001800f0372005c00288151002202437587df006212dc1b789d2802f00140088519009a010c0018549001e06e4003881510021eac4048017048212dc344862b006211c412f877d06d2010410f87cf0dba03840d18250802f1d0c4bd87a2802b131400a4011800a26542928519009a010c001800f03721fe440a880112f61a3c4688011002e12d425b880900be00142a4804302e602443ef405f800a000c4008549132a14940078011002e12dc40484b510b2005600a88e7002500461b280550082081424880110b1901560028a350f29005e002804d102a003c0dc80030a32010c3fc897b0d1218dc34788670dd6200429289950a92274c0fc8017004615bc3ca8a35009e172c16d8055036a140c28283bb06a61f3c15f810680ab08ec07183f905da21bc0088516809f062c2e08982802f0014026881500061464021800f0dd6274c0dc87f912f61a2431b817307ea038c2a4801703f21a44335868f11a2219c40089950a4a1dac3ca80b3146a08dc0088271009e202453f83bb0f7a21343e7404f800a1f7c3fc876b02e624243de877d13de040a026c523108e173c380804d0a46043c2a4800f023e095c0e581c5022e29ac265886514f9013629185cf021e152455d85ab1452002c2e2831b14cd005e43780170379010e0028549000617540218893009604cc01f80690ef9012e002880880870ac400280430a9217545738809001e1314275813d036e01b40f281bb010a0a2418e4043800a15242ea83850006139c021803f06c21df43b5803b07ca2792021c5490baa11ec2e1403f800a00fc3de4041800a1e5201fc4fd1001000e00185490a42010425f850f001e0ac429084bf09be01ec0aa4003800a1dac00286d3097e1524290850f05da0104268800f000600fc0ff87cf0086013402588150092197431088670d22031455b404d8a92148425f850f001e0132021c00f0086013618b833f01ee0c0a021c3d50aee076c0e081f700760ba417582bf0689000e25f85490a42143c4d9804b000600143de82ed001e06e43ef817306de010c404890904e60122025c5210a92173c2b94049800a003c0dc87df06de05cc40a86eb07e5010e00f870c8007001425f85490a42143c4d9800f0006173c40a86eb0086062c0f08576808712fc2a485210a1e172c02188d3041e09c40de801306220bf41a38baf0789010e00285490b96215440a824103f6097400781b90f7a167c347868910ce18ac10f81a300822004128884d0f9e1b743ca40418a42073201fc521010500f60cc857680670f0c143402f8a22017c287402789962e34356402580e604f409c840f170a028a010c073058e225c01984cb01f50076002880e80331b7419289eb0e7a0f2c51a8a6e800f1dac002c90d0092001c002878700fa00143ab400d801e06e2002c005001a243402480070eb900364538041000a00fc00687050eb601943b3400d8eaa001603e8979003224a40028021001e06e4020800d159a01240fe80070f961ec444c868f11a2284446687c2803323340028021018e2b34020890d0092018446b86990d1601f400e81fd113100364868acd0ec60124003807d0f8d001600c800d000a13f403e88a70eb500160138005100d00360848025001a00143ff81430ed10036003800c804f) (ReplayFast.packedGroup 6 0x1741ef8a3b074e0224045829d00b62bbc0b8809100a1014e030809900f6018c02940818082013c0da8243099a28d429280c280ef01045cf809b132a01da009c041074602d410480a90026020c1094013814a15ec2b981f500260202052c0af06c50276228809c80f301e406340498092013408986d480e702940be885700e5004e02089950a8e131445988e7016a0e8c5128013062202b4066401f8a8e131400f40718082151c02e8071132a149c05c80890752287c128828310ae13d2038c0410156151c262850f0a2202ec4148209017e13d4038818f0722215a055c04100be151c262849107460512052c041097a06ba03bc04106c20f9403b803b02d20bac1938080813701041b083e5007609a451382c1057a026c05480da8137086c54c801280f701ec0528012812f17542a783cf02ba170a01bc2a9127500d601a8036812b002400e408d8112016a043c0890116016a042c547098a080a005c00b0135002600580088107002c12c402580160092010c00b00410206005853c80ff14740bc407d81161494062406f83e6067a035c5470a2201bc2ba81db03ed01a626285470a220d840bf857703c228f202bc46b0039013e0418995018100de03a805f077d00ae02f806900d6025c04080128017000c020801d0016198c019400b8016007429180cf00ae010401b802708b200440078455082611341b486550d32195c25a802b13760fca01bc00b019e015c01384590022083c2098369089a0934102869b10ce217a005c01d001600dc027804080e7151c556400b8016010201bc01d0a46025400e852301822a2c1218061006e01cc45681b301662b62039ca8b047206b404285ae806f148c0608a8b011a01240d680650885002e01c800f08b2007429180cf006e01cc025820f096e00cc005807f00c616bc11f807d0b6e195434c8365016101f6228800500be01f2005c52300162dec043805b03ea05dc0cd81d2812b01fc03180c511060182046c07d012e0216043805a80e7148c060824d117e0cdc043807f16dd00de00e8523019e151c2628073108a02ec28880630412002c5bd8087011a021405580370356070c0d48275042e004c0548095031204fa03ec07f00f9033e21e804080f7020403d80968197017c03a83bc818f01ec00940ab905e02aa02bc057008103160318099018303040408194817f063427c40a38752273c04c406786ea2ac202bc00700ce02dc01983cb00ae059c06280c7087e0ea44e78017041e02fc12f8a8f08b2028c0e38abd013102fe05f80a3151e1162063c2531565028e00380c50066059c08683cb016e001446b86990c5a083c0518ab3087e16bc291801c814708fc005896d0882038c1d482a1041208540b680a2818b093419c406b80d60132061c0630a29030604180bb0dae024205ec4fd003502ee03284cb0a1d02d62648958815f0b2405740b38b12132c048823a81632a1c04c40a787a2029a057c34301f901ce262855b00e502ae055850e806f143c01b80ab80c6016a053c2d502dd000e001801c803f007c0ac868700c201b402640a580d601e4026407d80c60132039c06b0a1d01b6036807300b5005644288a5002901a603e80690025028620b83690d16195c523409f86d227c4502409d829601cc256405988c2016201ec421007900be0de802e80af015c070409b87e2112a04cc40d0371025e20481b8812303ec0dc408d87fa06e2045c42d0371022621881b8810f10d40dc4085880606e2041c0f30371020607c81b880ff10cc0dc407d890606e203dc473037101e623781b880eb11b40dc4073885606e2036c427037101ae17f81b880d311fc0dc4065860206e2031c2f90371018603981b880bf0df40dc405d86ee06e2011c41f004501661b780d880af0f94052405180b20bc2027c4bf00d5013620381b88093103c0dc4005800a05ca023c00508e100c60028030805b00140164029800a00a2021c0050e7100e60028b68805700144804027800a1fe2012c0050bbd00860028814803700143de4017800a1f7a008c0050f9d003e00288008013001400487f9102a1f3c20d800308b2003c228845503720df4008853f032a0a3c07c840f08120be4285899f14ae1e52008c00500061fe440a87cf0012003c22c845503720df422e845b08a2106c36980110d1e1a24433862b002e1eac14782610482010401080e3081e102400d82f9133e054c02d8101004a0d740eb8031043d009630d83b301ce02341c64021800a1eac018822080370df420782c508120be4104899f00b602b403f8baf000d005e1be8021004a0b6400d8017133e096c16283c3046d009626681bd0dae06d4105803701e62e6c11d401785b2006c4cf825b058a0f0c00b402186fa081404c80c3133e006c20782f916ee28d400b401b81e6009c07d4017912e049c16280250025004600287f90006116422a81b908a2002440a87cf08361b4c44c859f0f2a083c12282050132030c0c2899f10022e3c22381d50042004c0af80f900560092007c00308b2235c00287cf083600f436986990d3a1a2c335859b0b3e126c122830f007213540534009800a1fe440a87cf0836000c22c86d30fbe05cc1b3803d164a083c00481b9002209140078057060e0be407881d910120ae400a869b0d3210e4433868b018a281a00ac26d017a0d5a008c41b1432)) (q (ReplayFast.packedGroup 5 0x5400c8039003a00cc010800d002e116400084e700a6083c0188241003614643188743144628e4094868908ce06c431581d7043d006e0008547003e01bc03c40198026000403b8061003a0084000807707ca0d84006845900a601a41078995013a288a00ac01300020f4401a80ca8027001404a400f803a000402f8075098a151c0248065015a1632005c057000100160028007011e00ca004c05d00e50016003800300660014036801c800b008422c800101660094004807b0112006401c823f000a067428c80850039002601080b3004e0004107824100121a643458163110201c2004c459041e09840128027000222dc00b8939002500060018001003a02dc0194001806600843548001001e002c00b8459005611840088417003a0024025892300360d84016821d096e005410c8a1d006e08fc12282470d361a6428c851b03e2010c32b8a9b0c3e27440718093010603940918278802b0084007800b002e116401580010022105c025805909d2262a000c00b005600b4025800f006601ec22c80010162001a000c0210d52005c230836f004e008c20a82b9007a0004132854304f6129c46a869d048a069c307400180420dbc15c841508c2008c0008aa10ca6199c34c8a11067a098c50a400180421aa428e800101e20054332402b805a00ac00e8053001100ae01680070102016c028804f0039002e0038033001600b4025803f003a01ec05883d106c209a401d809b05d6029415d8995120e019c06e400b805a01ec015801d00120204020808b00320c9402a800b02d60242015c02d012a00ac00e401980320102016c033000e0084354807d0022116410782610482012c00784b7009a005c1b38031008e00b4021868908d2119c317869b0e86037c10f88df00fe075c1ae404d804201f4008806b041e0904025800f096e0f44018809f00be01d405e836104d200ec1758283120e23d4026407d803a01ac003806d810202bc05883db01322a7c05683a701aa02d2035c01d009600240198007001e02cc05e405d897a02dc2908053004a01aa029c05300da01ec027840100a500ae1ba807b00fa013c02a8127015600ac0d6808c80a30144043805d0145019e44180a88083019c02040198032010205bc6630081023e0478040816b2acc02040b381c20102058c305008102be0b38040815302a402040ad84120102055c33700810296064804080a30144020409b973e010204ccb1f00810246577804081171b74020408986720102041c8a90081020605b804080f70814020406d84920102031c17b0081014e0368041040a014a030c51900d2058a029c04f0102014a02dc041016e) (q (ReplayFast.packedGroup 3 0x425e800500221164003801706ce002420b84611239002600e80010012000a003c02108b2000400184bd000a00440058039000e0da420b87470b6a14fc556870d008a018c0b0817d0039001e00780128007000c01086a9001a00140088459000e005c09682990d31001e010803908b2004c0028011001a105c0008007147e166c46e84510d1e14fc19688670029001e01080010072116400980050022003420b84e70a320074262854708d60064014846308ca06943248867110a1a3c2da88990b3e06c4107823f03aa06f4017831101060a8c05380068033008400888d701421a6200ac029034900360038013001a) (ReplayFast.packedGroup 0 0x8003097a004c04b80210006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h52 h53 h58 h59 h61 h64 h91 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4150 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 Z1234 57),Z2307,Z3380⟩,⟨(R u7 (R u6 Z318 6) 7),(R u1 Z1647 1),Z2420,Z3854⟩,⟨Z633,Z1895,Z2730,Z3964⟩,⟨Z894,(R u121 Z2106 121),(R u57 Z2927 57),(R Z4047 u20 20)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1451 u61 61),Z2345,Z3481⟩,⟨(R u65 Z411 65),Z1724,(R (R Z2460 u44 44) u64 64),Z3895⟩,⟨Z682,(R u70 Z1946 70),(R u120 Z2780 120),(R Z3982 u20 20)⟩,⟨(R (R Z1003 u92 92) u116 116),(R Z2164 u122 122),(R (R Z3184 u58 58) u64 64),Z4081⟩⟩,⟨⟨Z190,(R u32 Z1485 32),Z2372,Z3689⟩,⟨(R u27 Z490 27),Z1778,(R u121 Z2522 121),Z3922⟩,⟨Z739,(R u71 Z1991 71),Z2823,Z4003⟩,⟨(R u70 Z1086 70),(R Z2220 u123 123),Z3247,Z4112⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1538 32),Z2394,Z3756⟩,⟨(R Z579 u92 92),Z1840,(R (R Z2591 u116 116) u122 122),Z3942⟩,⟨(R u65 Z830 65),(R u120 Z2054 120),Z2847,(R Z4023 u12 12)⟩,⟨(R u71 Z1146 71),Z2265,Z3317,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4155 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 Z1252 121),(R Z2325 u125 125),Z3386⟩,⟨(R u71 (R u70 Z344 70) 71),(R u65 Z1679 65),Z2425,Z3873⟩,⟨(R u6 Z650 6),(R u6 Z1909 6),Z2739,Z3968⟩,⟨(R u27 Z916 27),Z2117,(R u121 Z2943 121),(R Z4053 u26 26)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1460,Z2358,Z3575⟩,⟨Z450,Z1731,Z2466,(R Z3903 u12 12)⟩,⟨(R u7 Z701 7),(R u70 Z1951 70),Z2784,Z3988⟩,⟨Z1034,(R Z2168 u122 122),(R (R Z3205 u122 122) u125 125),(R Z4085 u53 53)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1512,Z2378,Z3707⟩,⟨Z504,Z1789,(R u121 Z2529 121),Z3926⟩,⟨Z772,(R u71 Z1999 71),(R u120 Z2834 120),(R Z4009 u60 60)⟩,⟨(R u70 Z1095 70),Z2252,(R Z3261 u125 125),Z4116⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u27 Z1547 27),Z2401,Z3760⟩,⟨Z607,(R Z1850 u116 116),(R u52 Z2600 52),(R Z3947 u26 26)⟩,⟨Z840,(R u57 Z2070 57),(R u120 Z2887 120),(R (R Z4027 u12 12) u53 53)⟩,⟨(R u71 Z1153 71),Z2269,Z3321,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4160 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1317 u92 92) u122 122),Z2329,Z3413⟩,⟨(R u1 Z379 1),Z1687,Z2431,Z3878⟩,⟨(R u70 Z667 70),(R u6 Z1923 6),(R Z2748 u125 125),(R Z3974 u60 60)⟩,⟨Z937,(R Z2142 u58 58),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),(R Z4057 u26 26)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1468,Z2362,Z3596⟩,⟨Z457,Z1742,Z2486,Z3911⟩,⟨(R u71 Z721 71),(R u7 Z1967 7),(R u120 Z2791 120),Z3994⟩,⟨Z1043,(R (R Z2194 u44 44) u59 59),Z3211,Z4102⟩⟩,⟨⟨(R u70 Z274 70),Z1517,Z2382,Z3716⟩,⟨(R Z524 u91 91),Z1797,Z2541,(R Z3930 u53 53)⟩,⟨(R Z791 u96 96),(R u71 Z2004 71),(R u120 Z2838 120),Z4013⟩,⟨(R u70 Z1103 70),Z2256,(R u120 Z3295 120),Z4121⟩⟩,⟨⟨(R u71 Z308 71),Z1576,Z2411,Z3816⟩,⟨Z613,Z1880,(R (R Z2641 u116 116) u123 123),Z3956⟩,⟨Z876,(R u57 Z2078 57),(R u120 Z2900 120),(R (R Z4032 u20 20) u26 26)⟩,⟨(R u120 Z1193 120),Z2276,Z3337,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1321 u92 92) u122 122),Z2340,Z3441⟩,⟨(R u65 Z403 65),Z1710,Z2435,Z3882⟩,⟨(R u70 Z674 70),(R u70 Z1938 70),Z2753,Z3978⟩,⟨Z989,Z2154,Z3158,(R Z4062 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1478 u125 125),Z2367,Z3633⟩,⟨Z466,Z1763,(R u57 Z2496 57),Z3917⟩,⟨(R u71 Z729 71),(R u7 Z1974 7),Z2796,Z3998⟩,⟨(R Z1053 u69 69),Z2201,(R (R Z3236 u59 59) u64 64),Z4107⟩⟩,⟨⟨(R u70 Z279 70),(R Z1531 u96 96),Z2389,Z3733⟩,⟨(R Z574 u92 92),Z1826,Z2573,Z3937⟩,⟨Z814,(R u120 Z2040 120),Z2843,(R Z4018 u12 12)⟩,⟨(R u7 Z1130 7),Z2261,Z3302,Z4125⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1585 u91 91) u96 96),Z2415,Z3833⟩,⟨Z622,Z1886,(R (R Z2645 u116 116) u123 123),Z3960⟩,⟨Z884,(R u121 Z2098 121),(R u120 Z2909 120),(R Z4040 u20 20)⟩,⟨Z1216,(R Z2301 u61 61),Z3373,(R Z4144 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4151,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u57 Z1235 57),Z2311,Z3382⟩,⟨(R u7 (R u6 Z319 6) 7),(R u65 Z1670 65),Z2421,Z3861⟩,⟨(R u6 Z638 6),(R Z1900 u69 69),Z2733,Z3965⟩,⟨Z896,(R u121 Z2107 121),(R u57 Z2928 57),(R Z4049 u26 26)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1456,Z2348,Z3517⟩,⟨Z417,Z1725,(R (R Z2461 u44 44) u64 64),Z3896⟩,⟨Z686,(R u70 Z1947 70),(R u120 Z2781 120),(R Z3983 u26 26)⟩,⟨Z1004,Z2165,Z3198,Z4082⟩⟩,⟨⟨(R u6 Z255 6),Z1491,Z2374,Z3690⟩,⟨(R u27 Z493 27),Z1780,(R u121 Z2523 121),Z3923⟩,⟨(R u32 Z749 32),(R u71 Z1993 71),Z2824,Z4004⟩,⟨(R u70 Z1089 70),(R Z2221 u123 123),(R (R Z3258 u123 123) u125 125),Z4113⟩⟩,⟨⟨(R u7 Z294 7),(R u32 (R u27 Z1541 27) 32),Z2396,Z3757⟩,⟨Z580,(R Z1846 u116 116),(R Z2592 u122 122),(R Z3943 u12 12)⟩,⟨(R u65 Z832 65),Z2059,Z2849,(R Z4024 u12 12)⟩,⟨(R u71 Z1148 71),Z2266,Z3318,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1260 121),(R Z2326 u125 125),Z3388⟩,⟨(R u71 (R u70 Z345 70) 71),(R u65 Z1682 65),Z2427,Z3874⟩,⟨(R u6 Z651 6),(R u6 Z1915 6),Z2742,(R Z3969 u53 53)⟩,⟨Z925,(R (R Z2138 u44 44) u58 58),(R u121 Z2944 121),(R Z4054 u26 26)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1462,Z2359,Z3589⟩,⟨Z451,Z1733,Z2469,(R Z3904 u12 12)⟩,⟨(R u71 Z714 71),Z1952,Z2787,Z3991⟩,⟨Z1037,Z2170,(R (R Z3206 u122 122) u125 125),(R Z4087 u60 60)⟩⟩,⟨⟨(R u70 Z271 70),Z1513,Z2379,Z3708⟩,⟨Z507,Z1794,(R u121 Z2531 121),Z3927⟩,⟨Z778,(R u71 Z2000 71),(R u120 Z2835 120),(R Z4010 u60 60)⟩,⟨(R u70 Z1097 70),Z2253,(R (R Z3263 u123 123) u125 125),Z4117⟩⟩,⟨⟨(R u71 Z301 71),Z1550,Z2404,Z3762⟩,⟨Z609,(R Z1851 u116 116),Z2632,(R Z3948 u26 26)⟩,⟨Z845,(R u57 Z2072 57),(R u120 Z2888 120),(R (R Z4029 u12 12) u60 60)⟩,⟨(R u71 Z1155 71),Z2271,Z3327,(R Z4135 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4161 u53 53),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1318 u92 92) u122 122),Z2330,Z3415⟩,⟨(R u1 Z385 1),Z1693,Z2432,Z3879⟩,⟨(R u70 Z668 70),(R u6 Z1924 6),(R Z2750 u125 125),Z3975⟩,⟨(R Z945 u91 91),(R (R Z2143 u44 44) u58 58),(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R Z4058 u26 26) u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1471,Z2363,Z3613⟩,⟨Z459,Z1744,Z2487,Z3912⟩,⟨(R u71 Z723 71),(R u7 Z1968 7),(R u120 Z2792 120),Z3995⟩,⟨Z1045,(R (R Z2195 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4103⟩⟩,⟨⟨(R u70 Z275 70),Z1525,Z2383,Z3718⟩,⟨(R Z525 u91 91),Z1798,Z2547,(R Z3933 u60 60)⟩,⟨Z792,Z2005,(R u120 Z2839 120),Z4014⟩,⟨Z1105,Z2257,Z3296,Z4122⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1581 u91 91) u96 96),Z2412,Z3817⟩,⟨Z616,Z1881,(R (R Z2642 u116 116) u123 123),Z3957⟩,⟨Z878,(R u57 Z2080 57),(R u120 (R Z2906 u116 116) 120),(R Z4037 u20 20)⟩,⟨(R u120 Z1196 120),(R Z2297 u61 61),Z3339,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u27 Z1348 27) u59 59),Z2341,Z3443⟩,⟨(R u65 Z405 65),Z1716,(R (R Z2456 u44 44) u64 64),Z3883⟩,⟨(R u70 Z676 70),(R u70 Z1940 70),Z2770,(R Z3979 u12 12)⟩,⟨(R (R Z999 u92 92) u116 116),Z2156,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4078⟩⟩,⟨⟨Z187,(R Z1479 u125 125),Z2368,Z3641⟩,⟨Z468,Z1774,(R u57 Z2497 57),Z3918⟩,⟨(R u71 Z730 71),(R u7 Z1977 7),Z2797,Z3999⟩,⟨(R u6 Z1067 6),Z2203,(R (R Z3237 u59 59) u61 61),(R Z4108 u53 53)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1533 u96 96),Z2390,Z3735⟩,⟨Z575,Z1827,Z2586,Z3938⟩,⟨(R u65 Z821 65),(R u120 Z2043 120),Z2844,(R Z4020 u12 12)⟩,⟨(R u71 Z1139 71),Z2262,(R u120 Z3304 120),Z4126⟩⟩,⟨⟨(R u71 Z313 71),(R (R u32 Z1611 32) u64 64),Z2416,Z3835⟩,⟨Z625,Z1889,(R Z2646 u123 123),Z3961⟩,⟨Z886,(R u121 Z2100 121),(R u120 (R Z2910 u116 116) 120),(R (R Z4043 u20 20) u53 53)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z2302 u61 61),Z3375,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4152,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u121 Z1249 121),Z2317,Z3384⟩,⟨(R u71 (R u70 Z342 70) 71),(R u65 Z1673 65),Z2422,Z3866⟩,⟨(R u6 Z641 6),(R Z1901 u69 69),Z2736,Z3966⟩,⟨Z897,(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4051 u26 26)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1457,Z2356,Z3524⟩,⟨Z421,Z1727,Z2462,Z3901⟩,⟨(R u7 Z697 7),(R u70 Z1949 70),(R u120 Z2782 120),(R Z3984 u26 26)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z2166 u122 122),Z3199,Z4083⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1496 32),Z2376,Z3692⟩,⟨(R Z496 u12 12),Z1784,(R u121 Z2525 121),Z3924⟩,⟨(R u32 Z755 32),(R u71 Z1994 71),(R (R Z2829 u53 53) u56 56),(R Z4005 u53 53)⟩,⟨(R u70 Z1091 70),(R Z2222 u123 123),(R (R Z3259 u123 123) u125 125),Z4114⟩⟩,⟨⟨(R u7 Z295 7),(R u32 Z1543 32),Z2398,Z3758⟩,⟨(R Z601 u5 5),(R Z1848 u116 116),(R (R Z2593 u116 116) u122 122),(R Z3944 u12 12)⟩,⟨(R u65 Z835 65),Z2064,Z2850,(R Z4025 u12 12)⟩,⟨(R u71 Z1150 71),Z2267,Z3319,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4157,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1261 121),(R Z2327 u125 125),Z3390⟩,⟨(R u1 Z373 1),(R u65 Z1684 65),Z2429,Z3875⟩,⟨(R u70 Z661 70),(R u6 Z1918 6),Z2745,(R Z3970 u53 53)⟩,⟨Z928,(R (R Z2140 u44 44) u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4055 u26 26)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1465,Z2360,Z3591⟩,⟨Z453,Z1736,Z2483,(R Z3907 u26 26)⟩,⟨(R u71 Z717 71),(R u7 Z1962 7),Z2788,Z3992⟩,⟨Z1039,(R (R Z2191 u44 44) u59 59),(R (R Z3207 u122 122) u125 125),Z4088⟩⟩,⟨⟨(R u70 Z272 70),Z1514,Z2380,Z3710⟩,⟨Z513,Z1795,(R u121 Z2532 121),Z3928⟩,⟨(R Z789 u96 96),(R u71 Z2002 71),(R u120 Z2836 120),Z4011⟩,⟨(R u70 Z1100 70),Z2254,Z3291,(R Z4118 u53 53)⟩⟩,⟨⟨(R u71 Z302 71),(R u27 Z1553 27),Z2409,Z3763⟩,⟨Z610,Z1852,Z2633,Z3952⟩,⟨Z873,(R u57 Z2074 57),(R u120 Z2889 120),(R Z4030 u12 12)⟩,⟨(R u71 Z1156 71),Z2272,Z3328,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4165 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1319 u92 92) u122 122),Z2332,Z3417⟩,⟨(R u65 Z396 65),Z1701,Z2433,Z3880⟩,⟨(R u70 Z670 70),(R u6 Z1925 6),(R Z2751 u125 125),Z3976⟩,⟨(R Z950 u91 91),Z2147,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),(R (R Z4060 u26 26) u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1476 u125 125),Z2365,Z3619⟩,⟨Z460,Z1746,Z2488,Z3915⟩,⟨(R u71 Z726 71),(R u7 Z1971 7),(R u120 Z2793 120),Z3996⟩,⟨Z1048,(R Z2196 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4104⟩⟩,⟨⟨(R u70 Z277 70),Z1526,Z2385,Z3719⟩,⟨(R Z526 u91 91),Z1799,(R u52 Z2553 52),(R Z3934 u60 60)⟩,⟨(R u1 Z804 1),Z2011,(R u120 Z2840 120),(R (R Z4015 u12 12) u20 20)⟩,⟨Z1110,Z2258,(R u120 Z3298 120),Z4123⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1582 u91 91) u96 96),Z2413,Z3823⟩,⟨Z618,Z1883,(R Z2643 u116 116),Z3958⟩,⟨Z880,(R u121 Z2093 121),(R u120 (R Z2907 u116 116) 120),(R Z4038 u20 20)⟩,⟨(R u120 Z1202 120),(R Z2299 u61 61),Z3341,Z4141⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1428,Z2342,Z3445⟩,⟨(R u65 Z408 65),Z1721,(R (R Z2458 u44 44) u64 64),Z3885⟩,⟨(R u70 Z677 70),(R u70 Z1941 70),Z2771,(R Z3980 u12 12)⟩,⟨(R (R Z1001 u92 92) u116 116),Z2158,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4079⟩⟩,⟨⟨Z188,(R Z1480 u125 125),Z2369,Z3661⟩,⟨Z469,Z1775,(R u121 Z2516 121),Z3919⟩,⟨(R u71 Z732 71),(R u7 Z1978 7),Z2804,Z4000⟩,⟨(R u6 Z1074 6),(R Z2217 u123 123),Z3245,(R Z4110 u60 60)⟩⟩,⟨⟨(R u7 Z285 7),Z1534,Z2392,Z3737⟩,⟨(R Z577 u92 92),Z1830,(R (R Z2588 u116 116) u122 122),Z3939⟩,⟨(R u65 Z824 65),(R u120 Z2045 120),Z2845,(R Z4021 u12 12)⟩,⟨(R u71 Z1142 71),Z2263,(R u120 Z3307 120),(R Z4127 u53 53)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1640,Z2418,Z3837⟩,⟨(R Z627 u69 69),Z1890,(R u52 Z2650 52),Z3962⟩,⟨Z889,(R u121 Z2102 121),(R u120 (R Z2911 u116 116) 120),(R (R Z4045 u20 20) u60 60)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2304,Z3376,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4153 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 Z1251 121),(R Z2323 u125 125),Z3385⟩,⟨(R u71 (R u70 Z343 70) 71),(R u65 Z1676 65),Z2424,Z3868⟩,⟨(R u6 Z647 6),Z1905,Z2738,Z3967⟩,⟨(R u27 Z913 27),Z2112,(R u121 Z2942 121),(R Z4052 u26 26)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1459,Z2357,Z3550⟩,⟨(R (R Z442 u12 12) u26 26),Z1730,Z2464,Z3902⟩,⟨(R u7 Z700 7),(R u70 Z1950 70),(R u120 Z2783 120),Z3987⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z2167 u122 122),Z3200,Z4084⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1497 32),Z2377,Z3696⟩,⟨Z501,Z1786,(R u121 Z2528 121),Z3925⟩,⟨Z766,(R u71 Z1997 71),(R u120 Z2833 120),(R Z4006 u53 53)⟩,⟨(R u70 Z1093 70),Z2251,(R (R Z3260 u123 123) u125 125),Z4115⟩⟩,⟨⟨(R u7 Z296 7),(R u32 Z1544 32),Z2399,Z3759⟩,⟨(R Z602 u5 5),(R Z1849 u116 116),Z2594,(R Z3945 u20 20)⟩,⟨(R u65 Z837 65),(R u57 Z2067 57),Z2858,(R Z4026 u12 12)⟩,⟨(R u71 Z1152 71),Z2268,Z3320,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4159 u53 53) u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1312,(R Z2328 u125 125),Z3412⟩,⟨(R u1 Z376 1),(R u65 Z1685 65),Z2430,Z3876⟩,⟨(R u70 Z664 70),(R u6 Z1921 6),(R Z2747 u125 125),(R Z3973 u60 60)⟩,⟨Z931,(R (R Z2141 u44 44) u58 58),(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z4056 u26 26)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1466,Z2361,Z3593⟩,⟨Z454,Z1741,Z2485,(R Z3908 u26 26)⟩,⟨(R u71 Z720 71),(R u7 Z1965 7),(R u120 Z2790 120),Z3993⟩,⟨Z1041,(R (R Z2193 u44 44) u59 59),(R (R Z3209 u122 122) u125 125),Z4089⟩⟩,⟨⟨(R u70 Z273 70),Z1516,Z2381,Z3713⟩,⟨(R Z521 u91 91),Z1796,Z2537,(R Z3929 u53 53)⟩,⟨(R Z790 u96 96),(R u71 Z2003 71),(R u120 Z2837 120),Z4012⟩,⟨(R u70 Z1102 70),Z2255,(R u120 Z3292 120),(R Z4120 u60 60)⟩⟩,⟨⟨(R u71 Z303 71),Z1575,Z2410,Z3776⟩,⟨Z612,(R (R Z1875 u5 5) u53 53),Z2639,Z3955⟩,⟨Z875,(R u57 Z2076 57),(R u120 Z2899 120),(R Z4031 u12 12)⟩,⟨(R (R Z1186 u20 20) u56 56),Z2274,Z3333,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1320 u122 122),Z2335,Z3425⟩,⟨(R u65 Z399 65),Z1707,Z2434,Z3881⟩,⟨(R u70 Z673 70),(R u70 Z1935 70),(R Z2752 u125 125),Z3977⟩,⟨Z983,Z2150,(R (R (R Z3103 u92 92) u116 116) u123 123),(R Z4061 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1477 u125 125),Z2366,Z3620⟩,⟨Z463,Z1754,(R u57 Z2490 57),Z3916⟩,⟨(R u71 Z727 71),(R u7 Z1973 7),(R u120 Z2794 120),Z3997⟩,⟨(R Z1051 u69 69),Z2198,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4105⟩⟩,⟨⟨(R u70 Z278 70),(R Z1528 u96 96),Z2388,Z3722⟩,⟨Z562,Z1800,(R Z2566 u58 58),Z3936⟩,⟨(R u1 Z811 1),(R Z2034 u56 56),(R u120 Z2841 120),(R (R Z4016 u12 12) u26 26)⟩,⟨(R u7 Z1126 7),Z2259,(R u120 Z3301 120),Z4124⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1583 u91 91) u96 96),Z2414,Z3825⟩,⟨Z619,Z1884,(R (R Z2644 u116 116) u123 123),Z3959⟩,⟨Z882,(R u121 Z2096 121),(R u120 (R Z2908 u116 116) 120),(R Z4039 u20 20)⟩,⟨(R Z1210 u96 96),(R Z2300 u61 61),Z3372,(R Z4142 u53 53)⟩⟩⟩,⟨⟨⟨Z35,(R Z1450 u61 61),Z2343,Z3446⟩,⟨(R u65 Z409 65),Z1722,(R Z2459 u64 64),Z3886⟩,⟨(R u70 Z679 70),(R u70 Z1944 70),(R (R Z2776 u53 53) u56 56),(R Z3981 u20 20)⟩,⟨(R (R Z1002 u92 92) u116 116),Z2161,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4080⟩⟩,⟨⟨Z189,Z1481,Z2371,Z3670⟩,⟨Z474,Z1777,(R u121 Z2519 121),Z3920⟩,⟨Z735,(R u71 Z1988 71),Z2806,Z4002⟩,⟨(R u6 Z1077 6),(R Z2219 u123 123),Z3246,Z4111⟩⟩,⟨⟨(R u7 Z286 7),(R u32 (R u27 Z1535 27) 32),Z2393,Z3739⟩,⟨(R Z578 u92 92),Z1836,(R (R Z2589 u116 116) u122 122),Z3941⟩,⟨(R u65 Z826 65),(R u120 Z2049 120),Z2846,(R Z4022 u12 12)⟩,⟨(R u71 Z1144 71),Z2264,(R Z3313 u96 96),(R Z4129 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u1 Z1644 1),Z2419,Z3840⟩,⟨(R Z628 u69 69),Z1892,Z2729,Z3963⟩,⟨Z892,(R u121 Z2104 121),(R u57 Z2926 57),(R Z4046 u20 20)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2306,Z3378,(R Z4148 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
