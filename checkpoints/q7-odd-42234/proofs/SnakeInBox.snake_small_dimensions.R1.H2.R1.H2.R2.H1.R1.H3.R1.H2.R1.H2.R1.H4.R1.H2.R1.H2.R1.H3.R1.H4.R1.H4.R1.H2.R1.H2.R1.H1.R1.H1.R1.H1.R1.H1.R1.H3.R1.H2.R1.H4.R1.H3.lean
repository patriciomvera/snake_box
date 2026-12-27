import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (lf 216195324652584968) (lf 292768064666468384) (lf 136904835915977)) (node (node (lf 1433745) (lf 16912449541) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 119310502125705) (lf 13503521126143398363182)) (node (node (lf 7969822190145161560200) (lf 16912621692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954029718) (lf 14027448521) (lf 8523849851)) (node (node (lf 10805813401) (lf 13422510152) (lf 10805813401) (lf 10805813401)) (lf 68723839311917) (lf 139652943691934) (lf 3293443))) (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (lf 1342097980676988962) (lf 7121298999747529801888) (lf 9150634525732254580904)) (node (node (lf 1450129) (lf 12886007872) (lf 1450129) (lf 1450129)) (lf 91880723694654925561987088) (lf 5167996997) (lf 140203773485231)) (node (node (lf 6241394717) (lf 139648178307096) (lf 6241394717) (lf 6241394717)) (lf 12416622745) (lf 52232641372183) (lf 140754468831452)) (node (node (lf 29139809902627) (lf 15301640282) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 1153043565163184288) (lf 3326223))) (node (node (node (lf 6198790635083801870468) (lf 1089543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 11953832472922519257092) (lf 68726792429613)) (node (node (lf 810733705035423876) (lf 16644104312) (lf 810733705035423876) (lf 810733705035423876)) (lf 3557187603) (lf 15906513101) (lf 141303419363565)) (node (node (lf 2214846491) (lf 109963242962996) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 52233044189259) (lf 140754603065534)) (node (node (lf 99517413531813) (lf 138553901154406) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 486444291670442020) (lf 3178789))) (node (node (node (lf 1286277) (lf 13422362629) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 127007486189767) (lf 139104396091565)) (node (node (lf 252219172996694024) (lf 13422960712) (lf 252219172996694024) (lf 252219172996694024)) (lf 103916265447589) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 12819095707) (lf 15704997946) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 1810589) (lf 141304224751809)) (node (lf 127004935774371) (lf 140200686117039) (lf 131407277777095) (lf 3162419)))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (lf 101716168335525) (lf 106115691421857) (lf 132506789388489)) (node (node (lf 1695879) (lf 139271) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 8560262138234951729288) (lf 140203907735787)) (node (node (lf 50031738740763) (lf 98966247473176) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542169) (lf 16174948557) (lf 8523833403)) (node (node (lf 1335331) (lf 131954818023496) (lf 1335331) (lf 1335331)) (lf 95507501207548606221221916) (lf 14967054545) (lf 3227913))) (node (node (node (lf 188423) (lf 3195245) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 9445602264933327044768) (lf 130857723322570)) (node (node (lf 3422724115) (lf 1106006) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 6241787981) (lf 9372026984762365821102)) (node (node (lf 10805813403) (lf 109962437656616) (lf 10805813403) (lf 10805813403)) (lf 16711688377) (lf 51682885550102) (lf 1153060608667254972)) (node (node (lf 55528357437477) (lf 16643981402) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 6778806339) (lf 3162391))) (node (node (node (lf 368657) (lf 1089553) (lf 368657) (lf 368657)) (lf 7315234853) (lf 15369576645) (lf 139104396091627)) (node (node (lf 10256524826167014998022) (lf 17046757502) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1482805) (lf 8707854109071898132676) (lf 132507192074449)) (node (node (lf 2080595991) (lf 126455917625396) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 423388948615217178) (lf 141304359002361)) (node (node (lf 6641602578041397330052) (lf 16913350780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 129757943210180) (lf 3162407))) (node (node (node (lf 1679517) (lf 737285) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 44535120453701) (lf 9298240007368016167084)) (node (node (lf 101715094462613) (lf 1187930) (lf 101715094462613) (lf 101715094462613)) (lf 103366442524836) (lf 14966972619) (lf 1007715)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 35738222026805) (lf 16980353181) (lf 17249018097)) (node (lf 11745419427) (lf 17114325179) (lf 130857454854342) (lf 3178813)))) (node (node (node (node (lf 10872733828) (lf 3342673) (lf 10872733828) (lf 10872733828)) (lf 128105521160357) (lf 141300197744817) (lf 128108474212521)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 1486230763086635074) (lf 132507192058063)) (node (node (lf 102815008792731) (lf 10201251864) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 1777861) (lf 68727732019261)) (node (node (lf 6644080675) (lf 737366) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 14966988961) (lf 3260685))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 6644342851) (lf 130857655943338)) (node (node (lf 29138736029715) (lf 15301927012) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 7315628109) (lf 62129856946257)) (node (node (lf 10805813397) (lf 126455112319016) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 1777817) (lf 69827176546366)) (node (node (lf 88255274378863047984037892) (lf 15705342052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 13060754226330580041762) (lf 3162395))) (node (node (node (lf 630789) (lf 11274616837) (lf 630789) (lf 630789)) (lf 12684992683) (lf 47833655337027) (lf 130307900350669)) (node (node (lf 1253401) (lf 11275477032) (lf 1253401) (lf 1253401)) (lf 33538930286629) (lf 7449747535) (lf 141303419347177)) (node (node (lf 6375596055) (lf 138550545711156) (lf 6375596055) (lf 6375596055)) (lf 4501284810151336230938) (lf 1810525) (lf 141304358969585)) (node (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (lf 11732696719070832476190) (lf 1062977070777794724) (lf 3162411))) (node (node (node (lf 385041) (lf 15435874309) (lf 385041) (lf 385041)) (lf 7449468971) (lf 43985364631620) (lf 1957999)) (node (node (lf 88520954912905) (lf 15436226662) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 16040845519) (lf 2039929)) (node (node (lf 35736342732825) (lf 125357211287616) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504365) (lf 52232909938719) (lf 9482770506747171700928)) (node (lf 8486285992611741450374) (lf 17114325151) (lf 130857387475110) (lf 3211583)))) (node (node (node (node (lf 303109) (lf 3277149) (lf 303109) (lf 303109)) (lf 8560118005452542083208) (lf 106115557105825) (lf 136904835670185)) (node (node (lf 401425) (lf 12080701492) (lf 401425) (lf 401425)) (lf 35737416605737) (lf 13826097355) (lf 140203773485287)) (node (node (lf 4093878299) (lf 15704719384) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 1613973) (lf 68727664771132)) (node (node (lf 11476967587) (lf 16107044950) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 17248788641) (lf 3211535))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 1613893) (lf 62129722662957)) (node (node (lf 99516339658901) (lf 1917063) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 14832738507) (lf 62129789829200)) (node (node (lf 14832345237) (lf 138549740404776) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 16711885001) (lf 141304358887615)) (node (node (lf 125905424130211) (lf 139653278580836) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 59930162274341) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 12482723845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 56630687899719) (lf 139104396091621)) (node (node (lf 31338296188951) (lf 12483436602) (lf 31338296188951) (lf 31338296188951)) (lf 270246767524986900) (lf 7449731143) (lf 141303419314385)) (node (node (lf 10805829783) (lf 12482953274) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 1567320846287716380) (lf 141304358904001)) (node (lf 10846892702916925472774) (lf 140200686117051) (lf 60480052543558) (lf 3309867))) (node (node (node (lf 647199) (lf 16107044869) (lf 647199) (lf 647199)) (lf 4058562945784431853606) (lf 128106595147973) (lf 69826572574799)) (node (node (lf 7969714099905612644488) (lf 16107315312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954029718) (lf 12396576851988690042896) (lf 140754200232120)) (node (node (lf 10805829789) (lf 136352327729216) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 69825364418591) (lf 3219847)) (node (lf 26940786663433) (lf 35738356162593) (lf 128108608659625) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (lf 252224121671548936) (lf 292768064398032928) (lf 136904835915945)) (node (node (lf 1695889) (lf 16912523388) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 128107132035269) (lf 13503584177088541343790)) (node (node (lf 1269787) (lf 17046683665) (lf 1269787) (lf 1269787)) (lf 12752044182) (lf 132505178595529) (lf 8389615707)) (node (node (lf 12953329821) (lf 125357748158536) (lf 12953329821) (lf 12953329821)) (lf 68723839311901) (lf 14967087321) (lf 3326211))) (node (node (node (lf 1613957) (lf 3195235) (lf 1613957) (lf 1613957)) (lf 1342104577746755618) (lf 9445602264933595545776) (lf 9150666052579047833768)) (node (node (lf 1712273) (lf 13422362631) (lf 1712273) (lf 1712273)) (lf 91882494582086001678942224) (lf 6241755211) (lf 140203773452495)) (node (node (lf 4093878293) (lf 98967321215016) (lf 4093878293) (lf 4093878293)) (lf 16711622837) (lf 6308945990) (lf 140754468831420)) (node (node (lf 55528088969251) (lf 15435874394) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 1153043564894748832) (lf 3195157))) (node (node (node (lf 7379382255801213173892) (lf 1106053) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094042157) (lf 11953940561512599404548) (lf 13429734148748914294828)) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 14832738501) (lf 132507192107217)) (node (node (lf 2214846487) (lf 12080300084) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 52233044189211) (lf 140754602934462)) (node (node (lf 125905692598437) (lf 139653412798566) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 59380406452260) (lf 3195173))) (node (node (node (lf 1417349) (lf 13422862408) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 113263121064070) (lf 139104127590605)) (node (node (lf 252219172996677640) (lf 704529) (lf 252219172996677640) (lf 252219172996677640)) (lf 103916265447573) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 14966579355) (lf 131953878499386) (lf 14966579355) (lf 14966579355)) (lf 103366643761306) (lf 16980353229) (lf 17249050865)) (node (lf 11745435815) (lf 140200686117023) (lf 131407277777063) (lf 3277107)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289447) (lf 141300197744829) (lf 132506789388457)) (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 8560262142083443769480) (lf 132507192090831)) (node (node (lf 50031738707987) (lf 102264782405656) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023605) (lf 16174948553) (lf 8255135803)) (node (node (lf 2617548835) (lf 136352864600136) (lf 2617548835) (lf 2617548835)) (lf 95509714830349899919622172) (lf 17248805081) (lf 3178765))) (node (node (node (lf 319495) (lf 3309933) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 9445602263833815416992) (lf 130857723322538)) (node (node (lf 1812127763) (lf 737287) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 7315529805) (lf 9372026984762097385646)) (node (node (lf 10537361557) (lf 11274993704) (lf 10537361557) (lf 10537361557)) (lf 12416524441) (lf 51682885550102) (lf 2089087)) (node (node (lf 55528894308389) (lf 16912449626) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 6778806307) (lf 3211543))) (node (node (node (lf 630801) (lf 1187973) (lf 630801) (lf 630801)) (lf 7315365933) (lf 15369609413) (lf 132507057873101)) (node (node (lf 10256777031044682629126) (lf 10200743953) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 31339638579237) (lf 1695823) (lf 132507192074417)) (node (node (lf 4228112411) (lf 15704948788) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 549490837760466970) (lf 141304359002353)) (node (node (lf 8412490009117514285188) (lf 17047568510) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732417495893935505438) (lf 129757943210148) (lf 3211559))) (node (node (node (lf 1679533) (lf 1089626) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 40136939708425) (lf 8855504637150434525356)) (node (node (lf 101715631349911) (lf 15301640209) (lf 101715631349911) (lf 101715631349911)) (lf 103366442524820) (lf 16040714443) (lf 1007667)) (node (node (lf 8191210140627843104918) (lf 109964048269376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026797) (lf 1826911) (lf 141303956250817)) (node (lf 127005338427555) (lf 140200551866543) (lf 130857454854310) (lf 3277117)))) (node (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 106115557171377) (lf 136905372803273)) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 1486237360290627659) (lf 132507192058031)) (node (node (lf 10604478619) (lf 10201284632) (lf 10604478619) (lf 10604478619)) (lf 35737953443865) (lf 1777813) (lf 68726792364093)) (node (node (lf 3422871587) (lf 15301640278) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 14832836817) (lf 3293453))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 5033746499) (lf 1941613)) (node (node (lf 29139004497941) (lf 15435874311) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 3984911095072614334532) (lf 62129856946225)) (node (node (lf 12684894365) (lf 15704850472) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 16711885001) (lf 69827176415294)) (node (node (lf 88255274414894044026257412) (lf 131956697071716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808194401697948) (lf 1876069) (lf 3195163))) (node (node (node (lf 368669) (lf 11275378728) (lf 368669) (lf 368669)) (lf 15906218155) (lf 56629748359235) (lf 130307900350637)) (node (node (lf 18143619768341) (lf 12080021521) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 6375989323) (lf 132507057856689)) (node (node (lf 6375858207) (lf 139650057355316) (lf 6375858207) (lf 6375858207)) (lf 4501284810151336165402) (lf 68725718605901) (lf 17249067257)) (node (node (lf 56627600613411) (lf 138555109113976) (lf 56627600613411) (lf 56627600613411)) (lf 12953575611) (lf 1892455) (lf 3195179))) (node (node (node (lf 647185) (lf 15436128358) (lf 647185) (lf 647185)) (lf 4228243495) (lf 40136872591368) (lf 69826572574823)) (node (node (lf 101715631349909) (lf 1916945) (lf 101715631349909) (lf 101715631349909)) (lf 12819308711) (lf 1712209) (lf 141303956185273)) (node (node (lf 10625473221738958618640) (lf 126456722931776) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504349) (lf 69825364451407) (lf 3162371)) (node (lf 1384489) (lf 9371810785588751483038) (lf 132506789404901) (lf 3277119)))) (node (node (node (node (lf 565253) (lf 3342685) (lf 565253) (lf 565253)) (lf 8560118009301034123400) (lf 141300197728417) (lf 9150666052579048063176)) (node (node (lf 663569) (lf 12482723847) (lf 663569) (lf 663569)) (lf 62125695672361) (lf 15705161931) (lf 131407411994831)) (node (node (lf 6241361947) (lf 131951596797976) (lf 6241361947) (lf 6241361947)) (lf 11511308769138242289688) (lf 14564237461) (lf 563017030879117372)) (node (node (lf 11476983971) (lf 16643981398) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 1153043565163249872) (lf 3244303))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703019) (lf 55530236715075) (lf 68727060930637)) (node (node (lf 10537345173) (lf 16107044871) (lf 10537345173) (lf 10537345173)) (lf 8855301943827497320592) (lf 15906480331) (lf 62129789829168)) (node (node (lf 14832607389) (lf 139649252048936) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 14564270233) (lf 141304358756543)) (node (node (lf 99517413499043) (lf 15705358438) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 59380406698052) (lf 3211553))) (node (node (node (lf 1286289) (lf 12483338298) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 56630687883331) (lf 132507057823949)) (node (node (lf 31337759301641) (lf 12885426193) (lf 31337759301641) (lf 31337759301641)) (lf 252230719546621972) (lf 7449862223) (lf 132506789224625)) (node (node (lf 12819112095) (lf 12482986042) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 1567320846287601692) (lf 17249067201)) (node (lf 10847144904496058220550) (lf 12953575599) (lf 60480052543526) (lf 3178801))) (node (node (node (lf 647215) (lf 16107217008) (lf 647215) (lf 647215)) (lf 11879702699) (lf 110514274869385) (lf 69826572574767)) (node (node (lf 7969822190145161576596) (lf 16643981329) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12752191654) (lf 12396716465226540220432) (lf 136904768684216)) (node (node (lf 106113677910169) (lf 138551351017536) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 12913148743045081579550) (lf 3227907)) (node (lf 26940786647049) (lf 35738221944865) (lf 136905372803303) (lf 3195205))))) (node (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (lf 252227970163589128) (lf 292766964886405152) (lf 128108608430249)) (node (node (lf 1302663) (lf 17046683653) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 114912455598217) (lf 13503584176538181550126)) (node (node (lf 50031738724379) (lf 17046839422) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 16174948559) (lf 8389615675)) (node (node (lf 12953329817) (lf 126457259802696) (lf 12953329817) (lf 12953329817)) (lf 68723570810925) (lf 14967087313) (lf 3350935))) (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (lf 102815948431523) (lf 9445602264933595545760) (lf 9150666052578913616040)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 91882494649641645491191824) (lf 7315497035) (lf 140203773452463)) (node (node (lf 6241361941) (lf 102265856147496) (lf 6241361941) (lf 6241361941)) (lf 12953526441) (lf 6308945942) (lf 140754468700348)) (node (node (lf 55528894275619) (lf 1917018) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 1153042465383121056) (lf 3227925))) (node (node (node (lf 7379454313395251101828) (lf 139269) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 13758963909) (lf 13429788193594314162220)) (node (node (lf 47830433718291) (lf 16912539772) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 15906480325) (lf 132507192107185)) (node (node (lf 4228128799) (lf 12080332852) (lf 4228128799) (lf 4228128799)) (lf 9150449853405299277976) (lf 51133398212635) (lf 1153061708313116862)) (node (node (lf 125906229469349) (lf 16108044400) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 130307766132933) (lf 3227941))) (node (node (node (lf 1679493) (lf 704517) (lf 1679493) (lf 1679493)) (lf 3288719403) (lf 126457663250566) (lf 139104127590573)) (node (node (lf 88520954929301) (lf 1187926) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 12819095703) (lf 136351925076026) (lf 12819095703) (lf 12819095703)) (lf 104466155389082) (lf 16980353181) (lf 141304224686273)) (node (lf 127005338443943) (lf 12819325103) (lf 128108608413863) (lf 3309875)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (lf 128105521160359) (lf 106115691389105) (lf 136904835899593)) (node (node (lf 1695903) (lf 1105937) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 8560262142083443753096) (lf 132507192090799)) (node (node (lf 10404224882845128286226) (lf 105563317338136) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 2885984291) (lf 138551887888456) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 14967054497) (lf 3195149))) (node (node (node (lf 581639) (lf 3342701) (lf 581639) (lf 581639)) (lf 129204361715875) (lf 4765294659) (lf 1071986469458493610)) (node (node (lf 3422740499) (lf 1106010) (lf 3422740499) (lf 3422740499)) (lf 132504104607919) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 12684861595) (lf 11275026472) (lf 12684861595) (lf 12684861595)) (lf 16711622825) (lf 1777865) (lf 69826438225983)) (node (node (lf 55528894341157) (lf 17046683738) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 6913024067) (lf 3227927))) (node (node (node (lf 237573) (lf 10200743941) (lf 237573) (lf 237573)) (lf 11879686315) (lf 1026932878649892996) (lf 132507057873069)) (node (node (lf 10671562903) (lf 10201735192) (lf 10671562903) (lf 10671562903)) (lf 33538661834789) (lf 5436465223) (lf 141303419363537)) (node (node (lf 6375596059) (lf 131953475846196) (lf 6375596059) (lf 6375596059)) (lf 2287666513556575436826) (lf 549489738181591066) (lf 17249067261)) (node (node (lf 8412526040113556504708) (lf 136355548954736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11732696719620923932702) (lf 127558718357668) (lf 3227943))) (node (node (node (lf 918828892453732484) (lf 15301640197) (lf 918828892453732484) (lf 918828892453732484)) (lf 3154468903) (lf 44535120453641) (lf 9298240007368015970476)) (node (node (lf 119307817394327) (lf 15302008932) (lf 119307817394327) (lf 119307817394327)) (lf 101167217803412) (lf 14966972615) (lf 811059)) (node (node (lf 1318945) (lf 12885606464) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 52232909938767) (lf 17249018049)) (node (lf 15503515811) (lf 140200551866527) (lf 127558852591782) (lf 3309885)))) (node (node (node (node (lf 73733) (lf 3195229) (lf 73733) (lf 73733)) (lf 8560118009301034123428) (lf 106115557171361) (lf 136905372803241)) (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 62125695688745) (lf 1486237360290619458) (lf 140203907735759)) (node (node (lf 1286173) (lf 125354526933016) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 1810629) (lf 68727664902236)) (node (node (lf 6644097059) (lf 15435874390) (lf 6644097059) (lf 6644097059)) (lf 139101174472891) (lf 14832836769) (lf 3326221))) (node (node (node (lf 1630343) (lf 3342703) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 6644359235) (lf 68727060930661)) (node (node (lf 10182728842672787832836) (lf 15436144742) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607913) (lf 14027432139) (lf 62129856716849)) (node (node (lf 14832378013) (lf 131952670539816) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 14564270233) (lf 69826371108926)) (node (node (lf 95119098552483) (lf 136354743648356) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 59930162520101) (lf 3244315))) (node (node (node (lf 630813) (lf 12080021509) (lf 630813) (lf 630813)) (lf 11879686309) (lf 47834058006599) (lf 139104127639757)) (node (node (lf 13745439023113) (lf 12080783412) (lf 13745439023113) (lf 13745439023113)) (lf 2213861519564692815892) (lf 7449731147) (lf 141303419347153)) (node (node (lf 3468267126628559306774) (lf 105565599039546) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4501275802401721630746) (lf 68725718605853) (lf 141304358969537)) (node (node (lf 56628003282983) (lf 139654620758136) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 56631493189671) (lf 3244331))) (node (node (node (lf 253959) (lf 1916933) (lf 253959) (lf 253959)) (lf 7449468967) (lf 43985364631560) (lf 62129856897103)) (node (node (lf 101715094446217) (lf 1917073) (lf 101715094446217) (lf 101715094446217)) (lf 12416508055) (lf 62127843434569) (lf 140754200363224)) (node (node (lf 10625612834976808796176) (lf 15705047104) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723570860085) (lf 69825364451359) (lf 3187075)) (node (lf 26940786663461) (lf 1581121) (lf 136904835916005) (lf 3309887)))) (node (node (node (node (lf 1122437) (lf 3277151) (lf 1122437) (lf 1122437)) (lf 8560118009301034107016) (lf 106115288670369) (lf 9150666052579048063144)) (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (lf 62126769446957) (lf 1679437) (lf 131407411994799)) (node (node (lf 2214830101) (lf 136349643374616) (lf 2214830101) (lf 2214830101)) (lf 12953526453) (lf 14832672917) (lf 141304224653501)) (node (node (lf 93469629776035) (lf 16912449622) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021037) (lf 999920078052524192) (lf 3260687))) (node (node (node (lf 79791760533807327459983364) (lf 57349) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 55530505150531) (lf 68727060930605)) (node (node (lf 12147957909) (lf 16107233392) (lf 12147957909) (lf 12147957909)) (lf 3959857203) (lf 14027432133) (lf 62129789599792)) (node (node (lf 8117414157133615939732) (lf 102266661453876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 16711884953) (lf 140203773386943)) (node (node (lf 125905692565667) (lf 131956831289446) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 59380406698020) (lf 3277089))) (node (node (node (lf 1417361) (lf 12885426181) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 56630687948871) (lf 132507057823917)) (node (node (lf 18143619751945) (lf 12886089792) (lf 18143619751945) (lf 18143619751945)) (lf 270245118056103956) (lf 4058707078566841499718) (lf 9445818464107210014928)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (lf 104466222637226) (lf 1810637) (lf 141304224751857)) (node (lf 10847144907794593103878) (lf 12953575583) (lf 56631426072614) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 16643981317) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 128107132035271) (lf 69826438291535)) (node (node (lf 7969822186296669536392) (lf 16644186232) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12752191638) (lf 114912858317001) (lf 1153058409375531192)) (node (node (lf 10805829785) (lf 139650862661696) (lf 10805829785) (lf 10805829785)) (lf 35738221977629) (lf 17114587343) (lf 3260675)) (node (lf 2066251531580122365960) (lf 292768064666533936) (lf 132506789404873) (lf 3227973))))) (node (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (lf 252227970163572744) (lf 106115691421873) (lf 136905372803301)) (node (node (lf 1433735) (lf 17046741118) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 7969930299079227113608) (lf 132507192090855)) (node (node (lf 50029859659795) (lf 92369177608216) (lf 50029859659795) (lf 50029859659795)) (lf 35737953542185) (lf 14027432137) (lf 8523833435)) (node (node (lf 7084274890716363292816) (lf 15705112648) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810909) (lf 17248805085) (lf 3178761))) (node (node (node (lf 73735) (lf 3178861) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 9445602264933595480224) (lf 131407546245291)) (node (node (lf 1812111379) (lf 704519) (lf 1812111379) (lf 1812111379)) (lf 91882494649641645356941328) (lf 5436448837) (lf 8855513644349823500462)) (node (node (lf 6241624093) (lf 105564391079976) (lf 6241624093) (lf 6241624093)) (lf 12953526425) (lf 5839044630) (lf 139104060407996)) (node (node (lf 29140078370853) (lf 16107044954) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 6913040483) (lf 3277077))) (node (node (node (lf 237585) (lf 1187845) (lf 237585) (lf 237585)) (lf 4094009381) (lf 125907840344261) (lf 132507057873125)) (node (node (lf 47830836387863) (lf 17046683655) (lf 47830836387863) (lf 47830836387863)) (lf 11289668610479358230546) (lf 15906611405) (lf 141303419363561)) (node (node (lf 6375612447) (lf 125356405981236) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 549490837760467018) (lf 140203706269886)) (node (node (lf 125906229502117) (lf 16644915320) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 130307766132901) (lf 3309861))) (node (node (node (lf 1417373) (lf 1089622) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 1646665) (lf 9298240007368016167116)) (node (node (lf 84122774184073) (lf 737297) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163456660) (lf 13893198023) (lf 9445818463007429755056)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 16980353229) (lf 17249050817)) (node (lf 15503532199) (lf 12819325087) (lf 131407143297191) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (lf 101716705222821) (lf 106115691323553) (lf 136904835899561)) (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 1663051) (lf 140203907735783)) (node (node (lf 10404368998033204142098) (lf 109961363914776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 1810649) (lf 68727732019293)) (node (node (lf 3422855203) (lf 139651399532616) (lf 3422855203) (lf 3422855203)) (lf 106115557187765) (lf 17248805073) (lf 3244301))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 5033730115) (lf 129758144315562)) (node (node (lf 1220629) (lf 15301640199) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 7315497029) (lf 1974385)) (node (node (lf 14832345243) (lf 125355600674856) (lf 14832345243) (lf 14832345243)) (lf 16711622809) (lf 2040025) (lf 69827176546398)) (node (node (lf 88253503491431971867082756) (lf 126459138850916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 6913024035) (lf 3277079))) (node (node (node (lf 368645) (lf 10201636888) (lf 368645) (lf 368645)) (lf 11611234469) (lf 1630279) (lf 139104127639781)) (node (node (lf 86871620378758) (lf 11274616849) (lf 86871620378758) (lf 86871620378758)) (lf 29140480991253) (lf 6376005711) (lf 132507191877809)) (node (node (lf 4228112407) (lf 136351522422836) (lf 4228112407) (lf 4228112407)) (lf 4501284810151336230954) (lf 549490837693218842) (lf 141304359002305)) (node (node (lf 8412526040113757855876) (lf 138554572243056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732696719620923834398) (lf 129757741613220) (lf 3309863))) (node (node (node (lf 253969) (lf 15301910628) (lf 253969) (lf 253969)) (lf 4228243499) (lf 44535120437257) (lf 9298240007367613317292)) (node (node (lf 119309428007063) (lf 15435874321) (lf 119309428007063) (lf 119309428007063)) (lf 103366241058964) (lf 16040714439) (lf 8188084274)) (node (node (lf 35736342749209) (lf 12885639232) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 69825364451415) (lf 17248952513)) (node (lf 15503581351) (lf 17114325167) (lf 1071984270166769830) (lf 3162431)))) (node (node (node (node (lf 172037) (lf 3244381) (lf 172037) (lf 172037)) (lf 8560081976655523119240) (lf 141300197728441) (lf 132506789159081)) (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 62126769446959) (lf 129206509478091) (lf 140203907735727)) (node (node (lf 1946378261) (lf 126454038577176) (lf 1946378261) (lf 1946378261)) (lf 66524816023577) (lf 1810581) (lf 68727664902204)) (node (node (lf 11208532131) (lf 1917014) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 14832771233) (lf 3162383))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 1053944579064430763) (lf 441393450110713923) (lf 62129722662989)) (node (node (lf 10182836931262867980292) (lf 1916935) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7084346957107568115856) (lf 13758980293) (lf 62129722499121)) (node (node (lf 12684861589) (lf 136350717116456) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 16711884953) (lf 141304358887647)) (node (node (lf 99517145063587) (lf 138553766936676) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 55531981545509) (lf 3277083))) (node (node (node (lf 630829) (lf 12080685108) (lf 630829) (lf 630829)) (lf 12685025453) (lf 56630151028807) (lf 139104127639725)) (node (node (lf 18143619768329) (lf 12482723857) (lf 18143619768329) (lf 18143619768329)) (lf 270246767524986916) (lf 6375989319) (lf 132507057660081)) (node (node (lf 10805829787) (lf 109963645616186) (lf 10805829787) (lf 10805829787)) (lf 4501284809600976371738) (lf 1567303803656044572) (lf 17249067249)) (node (node (lf 56628003266595) (lf 139654889193596) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405471) (lf 61029808136231) (lf 3260715))) (node (node (node (lf 385055) (lf 1917061) (lf 385055) (lf 385055)) (lf 7449600047) (lf 43985364615176) (lf 62129856897071)) (node (node (lf 6789122479188201341064) (lf 16107044881) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819161239) (lf 62127843418185) (lf 140754200363192)) (node (node (lf 106113677910173) (lf 131954281152576) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860077) (lf 69825364418639) (lf 3195139)) (node (lf 22542605918217) (lf 35738356260897) (lf 128108608659657) (lf 3350935)))) (node (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (lf 1400875) (lf 141300197695665) (lf 8855486620552901755048)) (node (node (lf 1319057) (lf 12885426183) (lf 1319057) (lf 1319057)) (lf 62126769446953) (lf 5436448843) (lf 140203773485263)) (node (node (lf 4093911069) (lf 138548666662936) (lf 4093911069) (lf 4093911069)) (lf 12416622761) (lf 120960776175764) (lf 141304224522429)) (node (node (lf 1351717) (lf 17046683734) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 1153043565163249824) (lf 3293455))) (node (node (node (lf 110512261243017) (lf 1105925) (lf 110512261243017) (lf 110512261243017)) (lf 7315234859) (lf 55530505183301) (lf 68726792429645)) (node (node (lf 12147990677) (lf 16643981319) (lf 12147990677) (lf 12147990677)) (lf 3557187619) (lf 14832771277) (lf 62129655382064)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 136903761928345) (lf 140754603065566)) (node (node (lf 125906229436579) (lf 136354877866086) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244511) (lf 55531914428452) (lf 3326241))) (node (node (node (lf 1679505) (lf 12885991488) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 98531217785703672605851654) (lf 139104396091597)) (node (node (lf 252215324504653832) (lf 13422362641) (lf 252215324504653832) (lf 252215324504653832)) (lf 270246767524872212) (lf 14027448523) (lf 9445818464107210014896)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (lf 104466222637210) (lf 2072797) (lf 17249050873)) (node (lf 11342766243) (lf 17114341567) (lf 60480052314150) (lf 3309873))) (node (node (node (lf 1302673) (lf 16644087928) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 114912455614601) (lf 69826438291503)) (node (node (lf 7969822190145161576584) (lf 16912449553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12349390998) (lf 14027448525) (lf 1153058409375531192)) (node (node (lf 12953329823) (lf 13422477384) (lf 12953329823) (lf 12953329823)) (lf 68723839311925) (lf 17114587295) (lf 3285391)) (node (lf 252227970163589156) (lf 292768064666533920) (lf 132506789404841) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x297455b885d0f32215418688510dee29ac30c86150c1e21c4430887910da2b0e22c8ac18ce62afe2d385d88f33030c50e81d10dee2af44288149003200543cc8200957b07440f386190c1e21c4430886d1577116455cc5a70bb9289e00d801514d6289a55bc30500360054184831310aa214450e81e70dee289e4388619144d29765578aa306120c4c42a885114ba287255ac5a70ce6176a559c3d305f92ac60f385ea955f1db442e4799809a2114000883d0e661cc42bb856f04d61e62556c29f040d2aae351873e95530c1417e4aa783ce292a552c28901212a8e00b801501c52a863af8880953f17ec37a4a9d86461be254dc4d10e5d0cd619a86f8953319840364a978ce61cc23d8c8390f612a5639984db0e61285e1b387248f3301f4087879903b720ec3d940d98292040c06180d910ca076c42e8a1715272a4c1ef83d3110a1c2442c4a93952622043818868952729bc42c870b10d11f5e02680010fad2a3631a8a12942f21740b6804d108a00040ba87b90eea1ec4086810f142e0f7c442856f07be22141dd8732942f285c54688809523148c26c872e951b217400c8a59142a2152531c6790e5d285e42e8019002e1d9c50b83a5063a109235bc2b50851076e0ed80d901861adc5318a8d11022a3e382870110b20fa44424a8d908e20fc545888507de0fc453eca7d01212a2e383886894c71bac00c8017149e0bf452bc31f14ad1ade0ed80d90186298c35b41fd83fa2142544c39b06bd2a1e00c801714f12a1633d8730950729fc540c20310a129fe3a9888514bb079c52e8870940f211c0098a0694eb0c8c530c52f0df11ade53081db01b2211c41f8019002e29d444283e907de0fc442c809114fa22041b782df0e2e0ff442a863305221adc43c87570d2a29ee28286e28d6f18cc00d801514f61adc31a885108ee21b443081c50c22172a53ec57d0e9a1cfc34f887494f7006400a829f03f92986061810301b2298453a888494f30dfc16f4a7786460bf253ac86514e71ccc2b7886894e30dbc38c4a6194c2211c41f87430e8215f42bf809105160c0a530c019002e1d5c3a688791102298442c82fd06be0d9c16f83fd10aa0a7c18f885094c300641b78a1507fa215414f8a6094df0e541af4a6d8cca01b2535c603067e1bda534c56b0e5d299e347874094cb159c3904a638776006400b801507f20fdc16f81fd10aa2986428831f05f9297e3b686f4942f285c42a4a5d8ed21cc4339887894b715ac3994a59863a0bf252bc85114ab006400a820294a7211441e87330e62136c52a4a51838a0ba251ec2b508551f2633885ea83b703640a480c30f92076c51e42f986d20d3a16ac56500d9076e42881d10032005c16a81db0dd6294a16ac85103a201340018001107a0eec13981d90f961de43d9810d06960d2416a8855063e0be20edc85103a201340018001107a294452b81db0f961de452587b310aa0af40864a5794a21bb4514804d108a000441e8a4b0606215415e8859021a0fa43d988850ef21cc43cc8a558cfe01f2529ca4b149d294651c8a4b10a9293e16d8854949b0e9c0364a3d8f9221440e880d90292030c0268001107a032c3d587790f66043451e8a4b863e0bfa524c3390df5291e31a886c8eff1dfc0874a4588ae1762521c5a70b7d29063a9875f110a1c044404a3f90b21c144404a078e4a0d8c3918565098e281a3e6c8370f9928d619486f6942f0af416d47d7821a1c2c08747c981b2006400a820710ca052402688450006000441e82670f9204343d987790f321f2c03e81dd144621a23e4c26703a205240618847107e01344228001107a1f24384870b110a043c3d9877906061e641f883ef00fa132c04847c984ce21943eb80d1107e211c00981f30082052402888450036006400a883d0f9201f43cb87750f72203451a83f907f60a7c1a7887909f61bb423b85bf10c221b4285852d14651f260a487c9142e0fe41fd834f0dda28a250bc149009a21140008a23021e1ec43ba87b902e91f2613381d1009a000c000883d10e207743e487cb0eea1de43dc87b3021e15b42918a17089e1364430872f110a28d414f88790bfa1a3c2f74a3d90aa28ee15e8a398032005c16d4a3786521be251ac04d108a05d2519c60908921232518c5f50de928be3278722945b14cc37a4a2b87be2212514c45d0a46136c2ec4a218ed61bda400c83710011f5e0a4826d009e01344228003000220f43eb810f10ca28845118a1f80fa287c3cc4a2790c2289622c8472944715b422e8522944309b40278003107a07743e58a1f8ef21f4c11042d58032005c16a4a178036005450b47d784da013c001877f8f6e1dfc3eb8220943b0c8c17f4a1b8bf628663b486f4942f11cc2668476942b0af41ba82d69427169c2de4a118ea6283e29e86f8940b0e8403644b989722812506c5cd0b96131432e806c941313bc5044a0b846218c2504c28d0121281e129806c940b12ec3904a038d2a1d2c39f4a0182220d7a4ffc19f0b9d27f61f4835e93f70fa43a349f983a20c0a4fbc39f13c927d6315863104be12ec03649f387d20d723c6c05902e61e344f8c83b0f7527be3cc89ed80b227ae3bc878c93d31dcc00549e7801601643b988390f15279632b865500d9278e1c7835e93c318d44efc37f0e2d2776005807d0eee20ec3cc49db8f3201f24ecc1e70bd9) (ReplayFast.packedGroup 6 0x11025bbc1e705f52dd60f6830296e701a4033866a96e311842f64b6f88b214a25b6c5790e652dae1ae8b6986c60f9c0894b6788c6138427786e096cb0f9c5044b638dd60b5a16ac56305a92d862668522882f105c20582fa96bf01a403583ae96bb05a41f94b5b87ba2d6606682fc96af25841b7897496ab19244994b538372172a552c03315492d4634b83eb0e812d3e30a832d0ded2d3615586970dc92d2e34b8b4987de1d025a3c6070ba12d161f887429687169c4dd479790721e5a417c839105d2d0615e82d6967f0fa41814b3d8ea21bd259dc63316730a7c35f4b378eaa1be259ac70115512cce05180a10c6623d434386e296630c942154b2f8e021c52596c6990e7d2cae0d582da960b0eec17d4aed8bea17aa287c5830146143c04f855f0b4624042a88aed120a1d6c58288dd14e22362576c8e50abe240447485510e062c5c2b78aec9653028c04f85a2964f1d7c37a4b2588de081a591c609158d2c860e28b1f8bf2173258ec3c10e612c6e22c8abe9633193c47a479b8f3601f258bc6330e292c5622c8526962717cc2e44b1180fa1e7441887af01912c3e2198490961b1a6447a4b078e9e29ca582c3e9160e1c7c1b38b0496170d9411888f4960b24042a888e90e061c6239ec3290851160e580807f111e1cf446e8b050b06033c5354583960a1cf446e809f013a02f4199858302012c1646a873d11ba2c042a8855f12022bec46c83d90142027c2c388e9084e1c0c5754afb8e0a2bea39ec55f12022c042a8808300be29c446c8b050e2a1c64319836711ea1cf4584c4990c511cf639e8b0795ca0d7a582c55f12021c0c4744a718e0a29c2581c3e90e812c06041807f0b012bfe31a871495fb02f40804afb86ea1c6257cc3bb0e812bde1dd86bb0ce21d0257ac1ab14252bce338872e95e319cc3974aef83560b5a576c7070a8e1cbc24786710c5223d2575c3670e312ba60d582de95cf0a7c1024ae580fe016c0894ae380fe223c0674ae18186149256fc3e9075d2b7614f86ba95b70d9c3934ad983da17c256bc1ed0bd92b5619182e895a70c742154ad1887e16ea567c7630e411dde41d877693df27bc03e4acd81660b62565c30b057a0da416b4ac9833e18cc509478b8f1601624f4c56b0b411dd63ba89e8958b0eec1b38426956f11642914aaf87be10a2554c37f0e31201603e86810f3e207c41943b3907220121d8c3b300ce0ec217ac19705ea0bb2551c76515422934532c65f14c92a8639287230ad22af254dc50915892a660f3821a949b0ea452641eb8d2607ac2f54a93864a0bea545ca8b151f158c3318720951729b45414a87830615942cf4a838e421c8c2b28a4c897312e424c4a81861a29f601c80e294e70f7c3a14a61867a061407f4a578a76168a52ac3a505d5293e23085e8948317f42f54a3f826a131c54c4a2b8abe27c6224851e907b074417f47b3865e283a000c0c30f6621f4000831906220c5c428885510ba29ac4428a8b14b228ac5258a5903ce0eec52b40018186006400b80010dd6293c5458885108e20fc51f8a8f07e20fbc53e88808b8301f41e5879d10621fca026c4f30b41000643280c70186000442e804d110a0f7c00c801505fa0c0c19281d1150107f64f88814809b217400b801501c6013452a8854809b217402688450032005441e8a59063a0eec17f87330e6207442bb81750f721dd43cb8a4100fa21c413581e703f9000600080c314c2221400c8017002a038c0b68a73147e215416d82df14761bb41b3837f10b222043a685c094e7211c41f83f107d20fbc42c80910afa29cc39f84e50b4215442af8a71110129fe22c85d894e70eec3a6873911020dbc38b83530c66087c315887494c3219400c8017002a038c53082df07ee29ca530c86510aa030c51f83bb14e5295651d885915660f4c192830310a2074452a4a5790e21cc4564867310da21e443a81c50c16191c2e54a53899e2a6a520ca53077628fe18182fd03a2295a51ec3310d6d289e1988a3c90430e3c17447a190421e1603e87850f411ece43287b3148228fc42a8a61060a0c241868a2710b9298651f88550dd628e251fca4114e9289e4288a270ded1ece06187b3060a28fc5304a5d86ea0d4251fca3f14ee287455783bb062629fc4284a3f90aa0c245574a07947621623d9c0c3147e14bc3d945c1908e006c00c8013140e1c8c392812f0c66131c03685c10cca21b23d9caa30f662a7442a8019002a1be41968851040e006400b83fb05bd28fe3b6875f10ba220454388550032005453b8a1d07760744541486190e22b2443647d787a610923d9ca3710b91eae19186fa8f330e6c39347798cb601b206cc67d0e5d00060618017002a040c06c879900022a4c42e877910c221f23bcc103152621745518309156e215453b8779110a0fa43a48a3e8ef31c04550400182921e643eb87b30ef21eac000883d01951e6606c80c310ca1e6443e8a5d07762aa45514ac9803600645214ac78892172252eca5d10ba2a8c188885514b20f7c5398884958b196c3734abd8cbe2a62535c3df14b1297600b801510c30c5c071479981b221940618799077629dc42a8a5d10ba0ca4180876d0dee2a8c186886094bb0c24551479990ca03640618aa3060a1e644428753156e21741ef8a770602215418686f710c32af44284799818603644328aa3060a)) (q (ReplayFast.packedGroup 6 0x316e2f985ca98b306ac5a04c578356170a534c67114d1315634385e898a7193c4e54c51861e30fe15e8c3e989f06642e74c4d92e217d44b94c4b87821cca624c1ab0b4e2bd406c85bf13b612bc4f6456990be23744ba87230e4a15a44f24c478c8a016441648b391de22cc4f74c4583aa074c4ee4c4384ba0722620c29f07f930fe1b88c3d834e0b5a61dc207040a062c0ee44b98c9e12e416a872098730a7c35e44b98cca1c8c128862b0c5e13ac25c4c378872067c2e64c35853e0c1c1fe4c2391ca219c6114c3389de118a618c9c512ee23e443d8a82985f21cc4788973150626ea616c0bb0a3d30a643788ed185130ae14a86bc98532a0c4d84c2787920f1c4f74c2590fe23f454189c698472a0c4cb4c219506269260fc6f906520cbc4864c1d81860bf260dc10b13cd30665418932868314dc1a04c178f4a1e3a60ac887120a272c541897c982714cc603c6010de92a0e60385690ace27945414c1191d2003c40f4c0f8b4e268c606c6991349302e15e86ee86830d0437c4bfb97f60432404c80909213026384870b1359301e390872507522792602c3c71621300e31987209007117c00588029803169c3774bff8dde169c4ca4bfd932e1a644ca4bfb83b6276a5fccbf9062a0c2c4914bf9924e0c3c49f48b986d222e25fbc7090e0e256a5fac4e309da122a5f9c23116f52fc605f83a305d52fbe0b1811297db0c6401c820697d719a40368be98896173a5f3c287051606725f2c231175e18aa5f1cbaf0c512f8604784e90c6222b41194bdf8bfa17a25eec70512c12f6e276846497b31c0c4d24bcd979a27125ebc021003e0bb25eac7050e0225a25e9c167019d2f462228486979f02740224bcd8c6a26c25e5c7030e0a256a5e1c2b904b22e3e126862a961300c4019830095df00d401985f0951718a4456866e94df173c454c199115123260d58a14918b0bb4175825b0395230629988bd8c021bea45cc2bd060e2bba45ac5331163183437d48ad8c52094c31848a9849e0722452c44b161122860d48a1291331d9c545401190f6004244bc8671131224e42f88969107220c449488f90fe223a446c887111920fe43b883e9077218c41d483990ae20e241bc84f106d20c64398830905321bc414482590a62092411c85b1045207e435881e90970f4c53740919096024240ac84b1029201e4248806805f00740174025908200923fbc0130fed22760108b8e908709ec5e14045803a0112020c01d0081010e00e8042807b025401e403b812a00ea01ec027007900ee013803a8123210c048400f801e0242008c8bd002122664548010912f22840084893918a0042447c8c1002122364648010907f22e4008483b914a004241cc899002120de4498010906322d4008482991620042412c8970021208e44e8010903f22b40084815911e0042403c88d0021021e0438010810b02140084035806a0042019c033002100be0178010804b009400847f7907e0042044c089002100c6018801080b31fdc02c400b8fee002a3dfc7f70f7d01f640f807c8f03207c3c0479190621e423c1c8310f051df6418877c8f3f20dc3cf477b906e1dea3e2c8370f891eb641b87ac8f4b20dc3d24789906e1e222d8c83b0b611fbe41d88288fcb20ec40a47e39076201a3e9c83b0fa51f0e41d87c28f4720ec3d1479d90721e723f0c8390fdd1f4641c87d08f5320e43d445b1904616c23cfc8250b610b1e3f182c68f3b1f8416347958fca0b1a03ec79f00f91e463ce807c80b31e5402c478f8f1e01623c1c79100b1002e3c1800a8f031e04005477d8efa002a3bdc77b001528fe04f8a3e96cf00d45b3477380321dca5b2c03516c92dc62fb8b7096b70c9c5ad4a878ece2a1a152c09905490a8e04c82a2854f02641534175812e05d20b9c09702e502d600b80b4816f005c05b42a181320a820d9c019036506be00c81ae836300640d840cb8052032a064c0290191076601581d883bb00ac0ee445f805a117a220c01b0881110e00d844289f3026c27c403d802a00f201dc015007513ee04d84fa97931c044ef4bc78e021cc25c7c24f171d2f0e0508bc288cb00d42324463806a118a022c02f00891436051850c8183007c06042b981420ae215bc0a1056d061e04f8186808300bc0204043805e010a504c0351411033e01880ce8577028415d41cf8042073a0f8c03303e11136011844c839b00840e641cb8042072a0e4c02103912f1630786fa8ee7169c2d685af001606c43b988390f812f0e12682ba978301ac1dc4bbf807e03fa5dec6490e452eee27884e30dc92ee636f84e50dcd2ede01f8100976b074422785ec976704a42124bb182c60d7a51fc723147e1c925d7c64b0c9a01b25d6c9e50e452eae09287188f2f1e5c03e4ba9892e18a25d3c57d0e892e9623a8477085a110a5d1c3870e312e86059838705b12e7e09282d88f27016440f8792973b15bc2914b9b827216725ccc6330b9d2e5e0c18426972b1c0438b47778eee002a4f5c2a100b227ac3ee47fd906e1ff25c9c36706b91fee41d87fa97230e543914b8f833207325c6c19b06b92e2e01f848c97131a643a34b878ce21d1a5c2c5070b392e0e118835c9703183c37b4b7f856a185c5bec76f0a161b92528c325071e29425bdc36506ba04b44fa47798c661afa334c65d0ef1199e333806b0cd12de62de85c30b52) (ReplayFast.packedGroup 6 0x2344541403d807a065468d8c91150d065601e8c7b0b6234440ca8c3111d2349c50b4d29804e00ac45781ab0405285e1878a1699d3026c6744d278ad6157c693809f01461682693cc6b132d349638483c7150929b63318a6c91d323a4610c56f10d523a62b788e91841347e63a81ab11d5345e0c28327084934564748c6b1349343e0a18174832b30940ca8c2298d7345c594c64f0042008c2e741958e120c3c39786730ce22ca40ca8a178abe285a594c34711ea23c469287ad889e148a0cac5b3032a00840118c6b0b9d117e22f8b288b07007c011855f0a3d117e04f80a30b0616920cac709061e1cbc33c86730ce21ccc1e383c9057a28e41fa8d17130e22dc47989bb13b61e5c3cd86ef0f721eb40ca845e8b63273c3c489990e121cbc3388989068e148c2278459137a34944e2403d98f600f468d85b1150f273c691897a8b63346c68a8d1b0e123484691872f0ce219cc4ba89730b6225c462c83670ad100f663d803d150e30c64cd856f13512a1e6868c31061e2a1c62c83671853157c3924a87985215ac2968a8710ce239444c4c318ad615bc6184c79805a00a42934c43894e309a618c52d0abe166c43588e90a0e293439247898f122662617c2070406099c15247898ade269a01ec46718f61c246188c2f118623fc4e9830f0e661cbc1dd83c9078e19c433986790f36276c4e087890f9a343c48f803d030a0c9c63c8c3a985f1c246218c2f123a061447e887f0e661cbc1dd8671138e0c9c2128429075227d413d8bc29a3b13e402c88109a3313cc2d24c2f8e120c3c6174d17945e0ea444c4c43861a1c24617c72f0ce219cc1fa855f185e310c50bcc29142e3162621c4490bee310a618c9cf07ea30c263dcc7b1a3e1dc4648cd1b1a4e324468c8d1d1a2e25b250fc14d143d324668d8709057a273445d88f712ee0f041b48c3f19222b2a693cd1b0e120d1c6908d230e5e19c4339897512e63494227852312d934962f885e903de07b4312864f0c5608cc128855f1991348e1e08d1c9a431c2462589769a3f1d9c688cd0d1a21344e2578c5c9a23273c384872f0ce219cc4ce89c10a46113c68885f0832b0c3c15e8039159a05d407080cb19a206843778195040531ee63d8d130ee2345468dc30f060e25e268acd151a32346c68e896c9a37346438487310ade345433886731a3532461a88c91069d34761b48c409a37346c4b788b91341346e4d285b1134534661e0896d0782345e2b7896e9a2b2734187897706d231644d982bd05b202bc515c52d1455344e3b38d0d933a15bc4d54c7b8e121ccc1e083c70792119c38482bd0e5e19c4689897b12f22fe44bb885d11b6227c339867912ea25cc65a879b0b621e243e6897118a206ac62c8373184e343431b803d0b7a31ec1014d138e121cbc33883c707920eec2338767118623fc4e989cf061e19cc33c89c1196a1e6c3c487cd1a1e247c01e8185064e30ec148842106ce31644db85f70bd634460f688829a1f0c3c44088ff11860af466e8d0d136e17dc2f4844f0a462672686c1ab0c6e0b6c2de80b118f9342e2fd86fa9a130de438c4d0786ee341631e87169a0709ac13a82049a03092438b4cff878e0f244024cfd906a1a0267dc55115b533e62d781d30bb516c632785f70b6218aa67bc4b7089933d63fd89ed03522de2679c5f7158d33c62288522879f01f43fa83ce99df0af4676c54306a122c629f88b0990f1e4c3ec8375057a321a648ca950e6206840a68271143d321e50a8c87192133ae00b801905b933a604c86bc99cf087c338867b04421f643c9862b11e533963c981ab19c720ac3214ce18bea1bea45ec53f1179337e19786fa99bb0c345668c3f13d9336e1e08c3586d230d266cca43136d324e15e83711925335e32385c8980b094431548018eee32d22d8c8a90b95032e01c8a8101c202c406544a38a96128c2a7445f87920f1c3cd8801196a148c292844f086a30142f4845f000a119c2d885b30c493356248854e99a700e42394cd1818a1ddc37784350a45333e2478628999b17a44d74ccb82560302663c2bd198d324664883549993193c3934cc786e62e7a662c4b113d9330e2278cc188ea237a65fc1a105b532f632785ce959b0af41b98acc9977087c3154cb98eca21ea65bc3770e2e08fc1a74c2b8cf630aa65ac3c9078e276a659ca5309b211d2658c641114132be46a800f107132b61a885430e6532ae13482049953053c0a280e0990f052c6434ca784de0882652c1db021d328e15e837515f61c5c2588c3f193e046c1a84ca1857a0dd457d8717096230fc5d08c9f8aae1e0c40c4c9d8962155c40d8c5100b1326e00788249933003c4474c17982e02d264bc18d047a088264ac2b30dcd324e0d382dc992306841104c8f802e005400080de8683227c1a08890991b11dc46f4c8b968230fc644c1a113cd321e15e8c3f05b21e0c05387b7021d1bf630986fc952315dc5484c8589b2148a641c57701b13206110835498ff2534339894898fb16ac2d4877698f716ac0ee4c79852210a263bc19b046530161e48c0498eb025404c820698e709ac13a81fe98e310c43774c6f8ce625ca636c60d0de931ae437864f10ed31a642f89e512e9319e0ae842698cb00e41024c438bd617342e481971885318e0ed87d304420d54053810e98c3191c62d4c5f8ca6173a62ec03908ed))) (q (q (ReplayFast.packedGroup 6 0x28ec4e98d33061e3144621cacd110223fc46183c1078e0f24296898d133a00e4621845908aa1e6c03e87cd0fbe0a9461d4c438e1211d42398a53188534de4d0856f132530964bc8763184901160c283270852095c1db813b026e1694080850b008934d628485a49a57061419381009967196456747af92e2345c48a45698ede19a40c1856881970f0425e80cb10fe23f44e98aa312f1032e25e87af01953126284859a8f5f0c3c1e087af18b2328c68647af86ce28ec68644a38ade2672065c3c1097a032c424809311fe2a8c46d40cb897a128c1878c5907820eec25e83471892328c4bd876f0196247c0c283270852095c1db8561017616942cf80fb0a0a03342c040cb861e31644db89011102230c1e083c707921c2415e80d1008228cc4c68039159a0b5c3978cb303421e443d787bd02ea33440654ca38ec6157c2c1845f0e422a8c32c897098930f041dd82bd1892328c6958a3b1a6725ec48f876f1a2d34ae1878709057a0b5c39781a119a228ec4ce4d2385661b8a519c50b1465334638485250a46334426c8cb489470af41b38c490946328e1878a389893230c51dc763185115a621386d70b49128e384872f06920dc41b985691946128a2b4c569078e0f243c288350e121cbc1b8837306ce1abc3408c491475339e0c284248ad31c243978367078213642918569133928ee4288a3a8947128c6134ca389aa153a51dc9ab0ec61ca432c89a090d7077415281fe8ad31d8c22f886b0ad121462af89aa897b12f41a089351476214260fc7090e65214642888cf0e12328c3994a3b9a5628ea570c191036128ee49a870915f6341c51d87090e5d28ee44a8851119e19e4455892c868312f43e98c1f15c20d042978a3b060e0c346738d331945339e42e8d371099328e1ba8709057a2bec38b8d0719ce0d4431d811b193d28ee51d8ca3119223ac64388ef14621db469188da990f19cc67443418a5e0f045708c1f190e0c341a08d3391b634dc4654cef8c6a1c5a1a0c3c1061a0d041e08d3506ea1c2457d87171a0e18ec640855519dd321e60f8c8715c133be618896e990f0f0469c8d331a6a0dd43848afb0e2e341c6434ae1983e2b846778307061a25dc48d8d378eda1eca677c8f710f2328e1ba870915f633bc6514ae18a5e2b8260fc52f0e12307c3994ced8c6a1afa60fcc1f19d90d0644f876d0681307e38483750e2e18d469b8cdb0e122bc41868305183e1bec3b68c4c9a6f336c69b8d399862236a69bc70906ea1c5c31d8afb1a0e336c69a8d33198e298c6134d3598622172699cc31113d33b6384873315c30f0461889768fa712f43e98d3315c233b42b7899a99db34cc57089a899cf0dd438482bd19da2bea64ec6350d71321e663863b19031e0c61388190ae6155a570c3750e120af41878afb0e2e341c67582d71a4a331c319863b03422b841a78ce70e612b8666382bd06ea33ac384872d19d21e2c64387d10a86320245dcafb0e120dd438b84b1061e331c613857319391f4e25e870911761f4c6998ae10e65318e298891c95c32b843848a6311f622fc3848cb511f621f41ba853118c52b861ba8709061e316450a819f0e2e1ccc397863315c223ac28885ce9a670dd438489cd10f223dc1878d3198b2314457d8717198e34862588c938f26338a45dc7091a36348466d88db0e662b8439747d3897a1c2445d87d30e66324c187899a99271c2439788e315c1318e48e8cdd0c761c5a570c6790ce630fc15e8a39078e0dd43848afb0e2e331c31d86b30f1e309c3e68d308fa712f445d87090fa60c3c186891d030a1ccc3e9830f061a247447d88bf10fa0c144d487090e5e19e463180af15c203ea631cc9315f622ae2a98555184d1f4e3848733078e28540d08c3f057a0dd416c87090e5e19cc33c8c6311561f4c3e581dd1a6632d401680290a5534ce04a809904091f4e3d187d304420d540858105016922ae50a81a1187e0af41ba82d91156331c57d4c638e121cbc33c8a15034230fc15e837505b22e8445582bd174219e43398671078e0f241ba82d9015e30fc51c88c90e122bec38b85510aa618cc359851f1166008c5778c63115e23ac6134c63987e0f1c1e482bd147222cc06883bb18c6337461387cb1a63009c61d4c6391e622945ba808d019d22ae1e383c90e1222ac4738c63196922ee4e689990e121ccc187837518b226cc47b88bb057a0b64057878913121124697c51f19ff154457d47898e12148c397845908aa33fa25ec03d0f1224e425e8d2b925a15bc4954c69852e0ff260cc1850b3d12f63848c191896249a241c75f0abe147c2d2859f09c612f437a84830a1930663af885311a230623c4c03d18d22a1c3c48d2b19b625b2696c30d183d34ae2b78cdb12dd349e12f83ae8f431e842bd4c6b86ce2d02435c9a510d62a0a634c03d18d631a44e78cdb12f531a62978c689a23139c2314c918aca1c92634cd2119b61c241a3875f0e5e19cc4b98c0708be157c2b4872116be31a40998c7b8b3e1694271850c98d72a1c01e4c318eda28da543c76d143f14bc51b4a1798d6193c474c50f0e4116c63b68539146d06563978673137500f638482bd007a24e44678895126e24d40ca892707820da43998d250e622a5433889330b6224bc327862b043e0d3a2d8c369057a2b2c1a78351034a06b450f4195807a24e4499876710a6) (ReplayFast.packedGroup 6 0x20fc411822f07d60d926dac37f07f932260d38c889b671d5c39f4db18aee11542914daf88b22adc238856b09e6166a6d6c6030df536ae3998a950f41160e03180610abe160c3a687250e7e0ebc2c687430b420fac1f684e501211bf63b586fc9b5318546b44da7835621040098c570b7a0b6c21885ab0eea02c46c9884e9b4b048c006888307ea2124009863304960e2c3f687930c6e21ec6d1c7650e45368631f8c57095a1c526cfc0a7021936761c28d049b370cf46124d998716365e3c187ea9b2b16dc377403d801a20e401e88869b2714c42c14d918a5e160a612c01f003a30926c7c53d18490e263c187eb0711363600f8021074a0bba6c5cbd710ad36261c7835c9b0f0a0415c4d8587be1d026c1c403023e0ff26c0c74d0e7d35fe00685a7107e1a644394d7d8e9e1c8a531c57714c5343e06f8d0f01c535ee35280909af31d9c3924d7786ea1c5a6a4c023004235226bac1ad06f60b5a6b9c22f0c552c763848b1c9ae306142154d69803a00846b44d6f835616f26b6c57d140535ae2bf80909ad30ad410e4d678c8e173a19ac76d066935962f5827d056d358e2d485ab0ee93586031801d0042086410e827d0575357e58388869abb0d0c37c4d5b853e07fa6acc1ab1519355e196861e9aab0a7c6a9c6730d75354600884691061353e2d385ba9a9b15bc4434d4b8e12216a6a4c6330c6a173c437417b803e00740bd80cd01ed16360c3858d02b61d0a401c6ef0a4e149416082bf085a135c4014d478ca619440364d458676350e05e82ea9a830d9c1774d3f89c2119269ec45b08ba277269dc3ab075a01b2699c39d073e0b5403684c50e4134c612d812d077134be1af825106c934760e285ca99eb13e467a880e99d70e0c0b8840499a31c5c38a8383070212a468e4ca38b7a120e37682d6882b157c390872504be120c03684c10b36169420a8c8182ba061a241c133026e120a631c1c50ca6194417482ed026e01b2601c3850c821c5a54fc5ab057e1bba234c5a70ce611a42ec4a3b86460bea234c7010ce61cbc26b8469005a1cc451d81530b4e18d467486b90f2e20342dd84d7094e13e2234c6730b4e18d435c84690b7528ee1398ab49467054c4ed4a0588a2149a45dc1e7065a0862448c0b105820b62400cbf114091ebe308803f091115a6519876f07ea0c34384856906ce2d040d58ca3136d15a62858a3b0e6615ac2cd84a310a1011654f8375097a01142b48d330d5e22ea2b4c56919a2318a3c4c00f006115a635787890a5a3202022c7af097a0d1c54f870d0ad20ec43b7845f06ea0eec40080451a6120063d78347153e1c342b48c0307611ebe25e8347153e1c342b483b10ede117c1dd88010f5e011448e47af900212f454f856911222f3c3d74c25830a04023d7c3470e1a0ec457d870906ea1c5c2588633061e1abc15e8ceb142a30fc16c8cc7033e02bc62d87af1a5634ba448c3470e1a22441d84801897a2a7c2b48c25100134e62b980d890030d1c38683b10ede117c0688041146621f438483750e2e18cc18682bd142a30fc40082d8984b12f41a38a9f0e1a15a41d88c81097a1dbc22f80d100820dd425e870915f61c5c2a886331849224625e876f08be142c1ba870915f61c5c2a886330b4a06140208c248ad32a7c1ba84bd0d5e15a444888bb1a6714c4698c91d122a310e1878c5891770dd415e830d0a5a310a448c3c1112225e4298852d19022432448c3bb0d5e1dbc6988d390f1314c42968c5111222134465890f122222ec3c44d318a5a3204668ccd1133533fe34385ea99a30c345668afb06ea28540cf87090e2e30fc47d88bf10fa1c2431984b118b6309c64189be99030c341ba8709057a314438b8ceb142a0b643198801833e068405888008f5f1c2446f88a3130a309c64080d88ad32a7c1ba83c1097a1abc38485691a36236c4bc885d1a61039e224851f01ea039c17e4569897a1dbc54f837507820eec2b48c030f5e34cc62c4c03897a2a7c3578c0306ea0c3415e8c43919233ac61f89b5115e23ac4c188bb0f12264a601ccff0a161dbc22f859b0b4a060c0bf8ca1061a23242c084f109d22f8c4d84569897a1dbc54f83bb1806310c6688d3315f615442b44d399a2e2472699c305061e10940c2891c8ad30eec65085690ede1abc50a819f0b9634bc0c284270db61692697c8911196244c488856f0f11334668b890e9943007c011851e98871824285876f08be28cc00e80410ad2061437385a5056615842ae806c98072a7c601801f004634ba612c76f08be142c304848b0b4a1b9c36e85cb09de05fc15682b3001e0722601c4bd0ede117c0688041061a2a7c1ba83bb057a28546758c3f05b2067c0d080b1146615a4400cc5b0e120af43778c03188620046124c438e12266c453899511c616b445d877701b232d2400c56f0a4600b422c845108aa23bc4004c25861a1c244738ca09807260446f88a3130a25fc2d68a23100115a63b7845f0cd215842b44a9f878212f40658769153e287c4bd4a9f8a5e0f042af87690b062a7c61289730dea181c4b88c0315e930963b4845f1545032e25e86af019634cc61289d318a20c3c2988c43123d30961e08cd118492c4e2258b12991b026c04a8c8c99a30d9c18782bd05ae068451c8c590e1234e445788eb0a62264c48a8d3719a21cba69cc55f196534ce1e083bb0d5e)) (q (ReplayFast.packedGroup 6 0xe2c391874f007903b600681f910de00443b08bd7107206ac0f98d6b1092004c2e18a130b7a10ec21f88730dd21bb42d582d705b6048c07688831b4e1e2c121820708de1afa6d3c1f910de06ac2de86ed1b4d03b60918367001a2f5c41c801103f221bc424884100c6004c1ba8c0315fe208c3c5855107a62acc3ba8ca105f602c40f7884f057203b42104def80c6003404784e309be1d1c31683e9046537b614883fc9bd70f9c1f280909bd3030c41e4de78ade14926f1c5050db936f652984fa9aff1e1c01d4d6b801a36f441b81f910de2f5c41c885f0ec2212400988671bc6220c1bf883f1afe0eec1ff81711ad6221c3808b3517923784601863f193d35ae0fc886f07e20fa41f7809110b635ac34f87050e7e27843ab887a9aff00340fc886f10ce20fc6f3888705fa0bec5e981d10e8e19c46bf86990bb620c26f3c00d17ae20e40fc886f0e022cd45e48c030aa218fc650852d10c6207c6f2c8491082004c6f085551b620f0c1e289ee9bc700345eb88671b7a207c6e082fd01862f4c6a6c5250b0635326e0c00d103e0eec6f0888707e2160c1f78dc09bc31c1c2b787329bbf1d2c3a14dbd801a2f5c41c885f1b3714c465085511b2635ee4418dbd103d287e1bf8dd28ec300341828761111e2f5c41c8a1f0616217a50fc00d0ec2223c1828bd710720c3c4298311109e14c46cd4761860a00345eb88391af620dc186830910a6224c45d8da91062004450f875583f221bc00687610eaa220c23488869af7007c00e87b30a6e04042cc8ca09ac300346bd8d609bb313c40484dcf8ec21bda45dc01d0042180c45d4dcd85da215a6b3c53b184935260a281470e652f8613f82ba96531d1c363874283f337340fc4b1f851207c23f9c0ed019d07e600681f910fe2f8441c80630046019401088830fe6221c6b380111bb2352430785f5104a20c4339834115ba208c449832907a60bec0f8808f05160a0c2e78b290cd91fce0fc887f004600843f9887b0c0e17323f9c7f303f221fc357802300422c7c2e74d61851607c25f0c01f00420c8c1764b1f9bb217d458f806300ca19b45f082fb06060cbc3798bd30e852f86006806503e2023c1458283165312643184b1f865a2e0430787551ac11fce00688831a92018c030801f00420f7c1f4885f076a216c177870513be20e20fcc023001a008458f88251bbe07e443985cd0be600443f98b29077637344418dcf110e0f7c620885e9653008c01081f910e6173c31985cd0bee218c00685f300222c7c412806300ca2ca433885e305f60c0c5f088830cda373c6edc699110d2f860618ddf001a1aec35c829f09e6224c1938767106e00e4070816d0abe2f4c2d04b29804600840fc88730b9e17342fb85f300c600340328b291bb6373411988830cda373c31888870e8e2f8424c4ddd8be20c0c22780c30a4e219a6edc08f1a1f07bc6ed4b299a1e008c01081f910e617342fb8063001a0d945948235011e0a0c6edc4630be12ca66878365001a2ca411788831b9e221c6b587469b9f1fcc01180210b9e18cc6ed87169a1f1fcc01180210b9e18cc0068d0f0e8e221c6ed887716521c5c4414d0f80c22fba3f9c00d163e20946ef81f910e6008401185cd0be600442fb8863003e0d9c1778839107e2ca4441837f11260dd441183d306be0d74031822f05721fcc1c3875b110e376c6878327030a1082687c00d1126208c1e98849108220dc01c8d17060607441028203052a0b4c54080df1a1e050c3dc87e10f2e0f2c54a4d1782be033a3f9c367001a345c213883702da00e407180e105a6030c4fc820283f3008c0108b99001a2c7c4128ddf03f2217c6b38011053e21244208dcf0d7610141fe86730cea19dc0a2883f0f222ca43f9888307a2375e38287169b9f07e442f800d003e00846eb4dcb80c601841f483ef07e20ed46b6809083f307e443d8d679ace21da5c8c7591b0907e60068de110722e443748ddb110e0f7c6ee85d90bb6074417d8303064e003441b80c3163e20940ea8ddf19f221244208023002600842e786330d7607e406f8867019e02c46f14b919bba2e440068de11072008c01085cf0c6635dc6e74b919b9600341ef806110462e4435d8291107e2ca4441871706ce1d6c213835f02fe044a6f1c13f1a792e4600686331a92220c3a78b909b97003458f88251bc220e435783f50046008444386730682378c6e58b990d71378e0068b1f104a008c010829517321aea6f0c01f00420c741764ddf860a0c3c6c54ddb801a1c046e74dcb909221043988a530e5e054c2e04b1f804600340108b1f1062372c4498ddf00223764308886310ce11642e78633064a00740108ddb042607446ee85de9bbf0c943058d689bbb19c433988870eb636126edc29104161aec549867307be221a6ecc023004217326e5c00d003e00846e58dd786ce0bbc41c837f1b9d37563e581d89b97008c0108b991b9537461398dd09ba7064c0c582d69ba3099c1fe4dcb801a372c6e7c8831b9b2ca443b4b1f8046008458f4dcb801a1c5c6e4c703103d371e26684fa9b8b215c00f80211a81359e01180211acd370e00f802107360bba6e0c57d012135ae2be8d6a987b0dec61e4dbf86f60b5c120c24107f936f63818aa89b7708bc1b24db98f8a06c226bc4d70bb135ee3518d7a9b6f0184006857d0afe2fbc048881f0e16) (q (ReplayFast.packedGroup 6 0xb7c16b8b4116c602cc37688230b7a16fc31984af0f16369c0bd883b069218d441f887b0d0e17f42f5886703a2200c06a8202869300344498883072a186a01ec761001a024444981f910de0c9441281ab10fe0b6c05980b106ce00340488893065207e44378325104a06ac164884900261c4444183490c6600f42df84af0f261fb43f9838b18121bba3f9c6331af900f6006888306ce07e44378841002616ac2d487810fda368c01e4349801a220c40f81f910de06ac44988491082004c62b85bd0dd216ac2d487810ef61fb43c7838b095a12842a68547069215ac4338de11abd1c463b0800d012207e44378325104a06ac00e88731092210400988c910460f4c38885bd0dd216ac2d48da113cd1c4600681f910de232441183670c661c4c31a871110f620fc1af8687020618a424787f290ff0d9c0068091112607e44378325104a06ac42480130dd61bb415e85bd0b7e208c31984af07a6186c389838706be1e2c0818da7085e1fce2a6881e8c37003444988830ece1c8a2c1c74d0e85082e1bd81ad05bd00760fc886f001a024400e831f10720cac0f9820b10be169c3b0861b1942219c296886308b22ae42ec8275103e003441c885f109221045118ab70ad615bc2b888870f36160c3e68883143e076230dc00d0aa2157c6bd401d8416217c048800d003a0c8c41c881f0a5e364430d401d801a1fcc00e88368fe70034105885f01220c846cd8838803b0034433820b10be174c048801f004203441a282ef06ce1fcc0b78171003a07e4437800d104a169c4338a290416217c3b088491082004c55c852703a2075406180c513b60c0c62283bb07fa0a640fa89ed087a290a3f9c01f0042024410580d1068a0bbc1b381f910de219c42f876107fe0eec3f98ab90a4e214e0e8880981860c0a3f9c00d10ce174c00ec44f08b220ec296801c8c37220c65087030aa22aa2011c299035207fa00ec1f90046007430d47d38c6a2b7237ec3691b89186e24384890a1618722b4c38309a7155438c420b801a082c44b42e78aea1cca105c1f910de003404885a7063a20e43b08325104a35bc0d58327106e082c443881f05ce1bac3858b630e060b6c1b38da485cf0f7c0fc886f0b4e2a7c37782c109a6149406382e689a70f7c2b5875b0e850b9e2e988491082003400985250a46030c69e830304c607c2105c1f910de0034048831d10720c9c41b88491082004c610820b0e661cbc13b881f1bce2a7c29180c7018a34f2105c00d01db1c1c40f40cb870e02cc16f40919ad6082c44383df05fa0bec048875b0e821d0c0b38d60812307e4437800d1ad6082c44383df16ee20c407682e70022169c17d81d105fa032c3868ab9089e02442ed42e78c2e35a2048c67103f2078c0318023003a003403286af0cde20fc3a38167012237bc243853517a5082e0fc886f019603b46b5800d0416186c30b86051aa1082e006882503f221bc1058011019618d438080ed08ce212400f801300422bfc38b8367024e0b9c41c8c031b4235bc62b80590b5211ae3ff84408417003441280ed1ad6359c6b5876103f221bc006820b10460f4c55982fb03a211ac41c81ab03fe0a443b780cf02fe10a2235c01f00420e3c17342f78a721bf2105c0cb03f221bc3b088c91b15032e0768d6b003a00344418d8d10720bdc443820b1b9e11ac41b84d310b6186c41287d3019614b42b4461b83f221bc00e800d004208646b481e703a2186c00844d39ad60bdc443846b1566212c0af84d28c372ad4418420b9ad60bdc105888685ef0f7c58382f702ce0bf2105cd6b0ece1d8423581f910de00346c6883909a60f740bf82fb084a10a41b383950416216c62c882489a703b42968d6b01da186c269876707b60244280855f0b35186e2b584d307760f4c6a5873289a7033c17e446b81da359c6b542f787be2c1c3a782fb0e820a2c6ec40ed9ad603b42988c2481db0034269886701da07e46b5846b0fe6030c5e982f70c362024443461b8e861d1c3ac85e30c3520266f3881e8fe700346b582fd07760f7c44387559bc2207a269ca871ad511ae17d82ff02330f7406740ed9ad603b443f8a21001a35ac6e7888317ae20e40fc886f08d620943b080111192208c55983d300c6046443982fb03de0ae43b686ff085205643f9446b801a22ec6d48831002204663aa86f681db218c0fc886f003a003401080ed10a608640f381d110622ae422c889681db007c0108dcd10c603b43b081f910de35ac00681ab02f6046421f846b142616f443986e909a620fc60188090c92220a235c1f910de06ac3198877001a07e44378863101220c46f882fb03a22ae423582029be30f6c1ee80910d161dbc6f148098d0e31542f581d103fe0a445b344d383f221bc4248841001a004c37685ab0b4e0b5c16d8873107e048c62a878b089e1dd40528527112d04660fc886f0356003462b8a430c6621cc41f868718aa17ac22781d108e207fc27982910dc103b60f9876103f221bc6b5800d00222f5c41c81ab01da18cc31b86350c7204640bdc43b0b5216fa08cc00d103e220c41c8841002637c40bd82db05be1bac16082bf0232049c2a5854d0ef6134c404417b80c2003409180b31682213c411817b0226212a6f8c00d10721bc442480130f161e0c3f58da7007a0b5a6d3c84100260b0415f8774807b003444183f506ce) (ReplayFast.packedGroup 6 0x16042ce49e387a6358409589e29ac30c741754d5f856a1b7a5d7c5f9175d35461cd835c963f0bfc58f82fc9a9b08c43174d3b85da0ba409b8d3a9a970ba46a3c397073201b269fc2ed05d2172c2e68137098a34ee12f806c9a671e1441a4cb9845e0d74146862a950b09a45424a498c062922650c7150e3218ec1bc878a98c70ce419d804098b316d432144c7898e04ec0364c258252044a610c2c30ddd2fee610856505aa221c1ce87228297153c2a3814b02362fea610c7250e420e7c4434bf390ce0eb43924beb8a1614b42cd41e583ca17aa568c63f15a12f961f1874297c71a941f0874097af1cc454a8d4904d6276a5d7c5ff0cdd2eb6285876f0b492dee00d80190b852d9e42688cb0f252c262da848295df02fc0894837919a003c41b4adf85f60bfc567c165019d12262468d3f09112af63a18bd306052a8e38586ee80b7017402d83df15bd2a8614e89ee801b00346994801801a2002541c00d1a751e26006878894db00345364a4d801a351a520c00d175928fe0068c62882b003420a4a33801a2faa25cc00d097128860068be4943f00345f94087801a021a506c00d17c5021600680848063003401849f7801a2c22044c00d011100ce0068032806b003401a49f5801a2bba4f2c00d147d19a6006866885ab003416a48bb801a2dea44cc00d175d223e0068aa0910f003455e487f801a2a8a43dc00d113121de0068a4c90e70034506406d801a01b2437c00d13e9219e00689e490c700344fb485f898a113242dc7070ade1cba42bc4b709310aee12b82ba909f19c42f8484b8abe2b3a424c24f046520e609781128ec3133c51945298a52003440a865705aa003440a89e5075a1bf63a687248a5300343248011006600d444685290ce219cc2f888308a5300343198649002214a4449803300622b7452588248a5300340198031063a0bfa032c00d00c907e63a687208353124c21b409183aa31cc2ed40658ece2a0a031c1a90346279a01ec32507a62dda010c00d006600c415e8b3f1045007e0d282bf05b500761ef83250601004e3098a2c801b21dc00f8887001a07e443780910026213c1908839065620940d5832710be0cbc4478acb10460074439802105e637ac34d85f10bd61184273803d0c49018634e8d72804300340fc886f0122004c427832110720cac41281ab064e217c197888f0ec22b2c411801d10e6007c443806100ca00841af8113011a033424c830303a207fc14f887b0d0e00f631486330c922f2444140218122004c4278321064e018c0308d930771007e00681f910de0244009884f064220e4195882503560c9c42f832f111e2b2c411801d10e6018c03083e9003e21ec3478a670e8e1d2c1dc8bef13f9007e00681f910de0244009884f064220e4195882503560c9c42f832f111e1d84565882307d20074439829f03fe20fc0e886990be20c0c4338747089e030c2b585288027007443980910ec2003401e8857063a0c7c42f88250026370c42d86fd0042221c00f874d00220a7c1fe883f0776210634c87408043024401e8857063a217c010816f0026370c42d86fd0ec2003418f8825003a212442083c10e122a5439883fd04d61e1414f8cfc86931c2c2b78c4a8043024401e8857063a217c0098dc310b61bf43b0800d063e20941ff840507820a7c443887b003f004c01e8857003e00841778091063a0074439868f1b9607ee3a58740802700f442b801f00423504006888306921d84048803d10ae07e4437831f104a0c7442f801d10e62124009883f109607ec67588bb0c6a18fc2dc887f13da218c407803918ba371c23948bb8e2e22ec3808dda90ff00744398091007a215c18f831d03f221bc03186330c6a21ec34385fd1aca21fa0fdc00d1106024401e8857063a217c18f8825107e00744398291053e21ec34388bb0c6607ec43f883a9177003438b87010e0a221c41183e91b6e1d1a0fdc01d10e600344418091007a215c18e885f03f221bc18f8825107e0a7c43d8687109607ec319863f0b7211cc22785f105e618a40068091007a215c18e885f06920194433881f09321c0c27487190e8e3794443484b803a21cc0068883012200f442b831d0ec20c8c44781f910de0c7c412883f00c6018400f8021100618cc31a887b0d0e212c148887f10c600e410181d105de0ed431583591bb921fe00e88730bfa142c370484b801a2fb40ff883b03a229021a4c00d012200f442b81f910de0c7c412831d10be06a41a488830c820e04401c7170dd216f21a4c00d012200f442b831f104a0c7442f82990ec200744398dc310b61bf41fe883f07760f0444386990e9a1d0201ec03d10060d2442f480383f221bc0d680910ec200341948325111e209462888231006220c601838516c5200e1e98061072a212c089815f02ae0c0c0e881ff05220a6c65c8426807b00f41a4c00d01a20d2444183f50592219c401887f1b820c0a43fc00d01a20d2444183f505920074439809103ce36441a24803801a03441a4888310ce0fd41648bd3018600346a6881e8fe7057c08947118d8616821a4c3f5059200744398091069200346e489de869307e4437800d0c6618d443d883f0d0e0d2430dc5ff15610d263438063068a17ec62a85eb03de0adc370850b16cd00f600681f910de007443980910ec22124420801311260c9441281ab007a))))) (q (q (q (ReplayFast.packedGroup 6 0xccc1754e0f8f461eea706c05b10ce18aa388c6c10e21326e02d8c9a9afb016c17f85ed1afa17aa5d8c1691761382e02d855d0ac201b2704ce0713ae1c0c4d64e078e021c1c4d54e0580b6003c4114233850a08ca701c05b17e61c82700c4e7093137fe35287468dab167c36a859c9bfb17cc2f54dfb8bee17aa6fcc4f7087e11c26cfc1850b4505362a68547029a367a6fbc6950e7d37d630b86e69be70acc2154df180b61b7c36e82b30a120b5443b87289bdf14342cd4deb88d225326f2c24d056d377612d835c8a5715e4399814f0a55376e399872f0a8e09dc26a88049bb325740d589249b9f258c31a895c8f13016c3c44dcd83c60bea6e5c1370771371e1f78dc69b931a7c39f4dc78d421d026d1c6b307f9220e02d800f1105365e3198629179935f60b28a089aef00fc10e4d6b85162cce02d8b329acb18d44cb8689133101161648044868307cc1a044bd8e5612f269ec05b025601b267ac09b19e901160f9804486831cac1a04cad8e1232b269cc02d1a7912f616484bc996f1c1465b4c4580563112073c53501cd22ce43888b2987b0c1c61e4b138cb62c4a683c7051a0d1d8604d87609a671c1c69c4d0b8d3217c263bc28318ed21260cc88489063016c0078830989f016c0078892949f293c4fac05b001e27d25d7c93703ce26fa552c05b15492cce007803291630cbc4584b0d872a1c92585c31d07be0bea404c8090a4d2c0617582fb06ce0eec1fe4ae581620b6a02eca8500b92a2e01c8313040d24161f482fa92031c146bb48fd817a0cdc17648f9863e0ba247ac53711e30d0c37d48ed848e090c0ff48e583a21f22470c6070df523660cc81ca871b365c1c648d5846218aa401c37f0356200a466c1df05f5222e1ff840504d20a8a423c5ab031616f240acd330d091eb61ef8a928e731e5c287c67f178e09cc04f40a38a6e342a050c2450496101204fc5a70bb502760cb81ca812718e43c540838c921c9a03fc6490e41017633d86bc80b70174470852d0a1e027c051859d00b62c02031c3bb0605016e04f850f01460174470852d0b3a15ac47287ad00b5017e31989fe80b7018c3ab809f0a1e028c02e88e10a5a167439b805b013a020c02f84870892126454588f480bb016c48080a100fe2364382836f012624146d1805d0e2d024e40a88fd014223c402d890100fe23641b787050126211c1e0873911c9020609083fe80bb028440a88fd11e2016c480807f11b20dbc031850f0146027c3ab88f90c6a23d4476805d0b3a14442e7819f168235f446a405d80c6020402e80830e6e18ac4528c4f0465205603f88d90142018c3a989050782027c28780a30a5e16742b5805b12021c1439947399aca14c41ff8717119a05c45388de107fa12c41228c9e80ff018c03f8905102a1ce444588f4902b20545728b0a91e3027c04e8305062e0c2c46688d511a314c457e407f91ca016c480870111a2020403f80831ad61cba468c8d111e923762b78ab691a319c4445c08300be1264505881488bf15542a989ec8143239403f80810106018c46e875b120a35ac03188dd0eb624146b28531119a1dbc47c805b12021c044458093010201fc42380830e5e1ccc6d8867b182236a43cb807d0fea0f2c68388ab1941018e22f88e50a5e23f429688e10a622334051809f0a1e16842b5888b0126020403f88470106160403188f90a4a2adc2918cf10186031c06288f108aa2c340e881e711a20c6401c82030142081446e829514d6276c65781a10eed2c3622f80a3013e143c2d0808300fe1604472856b0a46113c29688e1156e2c3447840a183a2079c468803915cd018e22f88e500fe02040418c1100b6240438180a3013e143c2d085810a5e23f429688e10a6223342b5888b0142024c02e884700be371c2928ab70a4633c446e80c511e2113c18b868f16661b8c37285f10e2a1c5c5d785f303a2049c2a988d111da00e40314dc7956e23c41ef8a669b8b0c3c1024dc38e6637060a785249b6f1c043994aa1852e2a82586cb0d0be134161c08d049b53031c2bc8524990b0c945bb44db89b632126d3c1bf05dd2ab601c83131559368e319805b0e2e24026b9c7010e5d2c66382836f0e2d2b8e1c083fc899f133c26d86b880b7239402d875f11fa1d343b18ae31ae62412474c7091895016e051809f0a1e1684580850f0e4a239428780a3013e168422f8da311d215ac291844f11ea017442086990be2016c0f682f303ce072c28982ec93b317e44ec48e9963223a257bcaf707f9369614f84049b4723c4472850f0146027c2d0856b08be14b455b88e09b3716ac0d74d8b96ea1aaa571c76711ba241457188ed1b360f0446c88f50c9e23d4040807f0106368c6c5872e9b4719c431582311029366e482808100fe020c6c5873295c723e46b285b30ece23744728d9b0a620eec472852d11c22b8c56188f095c720545718b749b371bc447c87350ce219cc291852511e2113c2f485f103a2079c4688625062a0a7c29d8403040a035c4664d93848a0ff26c8c6330d661c9c1b383fc9b1b0c0c10682fc975705bc1ff4b63870e0b7c5b18baa997f0afc65f42c78efa0b1a6c5c7071821018e03182029afb06fc40a4d7b863200e406f4b2b861e2caa6b9c07f0102020c6b5c56f182135a62df86ed05b53596287872b0146027c03f80831ac9359e232848a9acb) (ReplayFast.packedGroup 6 0x1c9c4338996957b2af41b382ef0a2e1bf255ecabd07fa0a7c495831f05da02f456f4abd87760bec190874d1579102e44b82bd06d22ffc0ce821f188624ac1a786ef0776169c4ca899717fa38bc68585eb0c0a118a172c28912b2067c172894308162b2c4b6440b8abe0b941448959081635e44a1819f18d5102e1728943112e065c187892b152635e42058c2285cb225c0dd82d505ca25b41d28727132e219c18e8bf085cb225c0db892b03760b540cb819f0752264c4258999051225644c888e3114e219418a8c4b133e1bf414f82e105ca2c02625c315053e1c2c1e08c4b0aea15cc692873107fa360c3cb8d9106d61e2c35f84a70b85212e4258649132d2ffe15e8c43125607845ff4cb383760eac1774c25860a0c5c17680bd12210ea61448959112e0ea40df8943037224ac187819f037a0b546128c6b0e4d0ea61d48c250e4e14542e74b938be217ac2fb8462875330941d448398d4a1d021d4c28912b2160c4a18839027632cc1d4896d06ce0af44c8870b112e173c2e584491726067410f8bef03f2267a5f7c3c1069d20e644b8a6d1072173c2e58251089214540ce87210ec62e4e37886d983da077c31146d583be12f22c1c58307560eb441c458385de2fa428b8a6d0e4d0d662bf800e85131bc44c8858313261b545c9899f0e0e0a241b386d907760d643988bfb0ce2267438b86330c56265a36cc6f10b06264c36a8b930512225c36c812d1c620d9236cc6f10b06264c36a8b93133e0a241b389910e0e225c71f836517f6044c5f7899d02be055c38c85510db238e60cb83028db319a443985cf1c72144436c859e8513225c1448e3b06ba38fe0cc8225146538ee7188b689c67058408942899322267c383889700ce38cc1dd87330ad6382c718836302c204a41448197037206fc71d8e3d87ca003a71dc5050b3a1684298876f019e0d1417f4289833a0a2471d800e9c6738cc44b4e3b8a0a38e62ce85a10a22173c36885cc9727225c5c983e91c652fa605f82ee97270fa41b3858313261b545c9889713222fa41cf813b025a04cc4ce83650e061c5c0cc86330b9e172c28887570e821b242d24be9912e19a471c4b93912e01a40358a33032e06641f483030fe60d9236ac5831326225c4c886d517d226743818b930c661c5c1b38e3b1c7a19444cb4e3d8cda08c44f94e3b80ce08941ae83631c570fb40894b93912e38ac2c1899313321b545f4899d1726173c2258e39932e08c43158d4d0d3e126271bc393072201b2719ce3106b92e4e4c888e310ca067c0cb8199037206fc49589431c6625b41ec835d06ca0e4c5c981129c671c0c6ce89df053e0dfc554863b040e0ff420282df0aaa1e0c0a280dd0f7a05ca5f4c6d50b062fa44c94d938b9e112c28a87271b170e7c1ce806c984b193c4cb4be98e9a157c3928721073e29b236ac6d5132d20e60368a6d17d11b564cf89910e0e26642c189931c56225c47188a710ca08c436a83bb0e622a5439986710ce619ec2ba8a0b0c5626543cb8633149a193c3288115133a380438b8b2f0be2154c0e881e10f1623b449546d5912e08c41ae83651b1622ea2c1c897132216cc7198583133e1c1c36a8839132e3094338873107760d946c5c12d02260234045815f1b153096505862b10c6097c25d866e907326644c8899f0e0e225c1b1835d02c20eec089873100d219c43398997132a282c7008ad88dab160c4cf89910e0e38cc5fd899d0e720d9c41c836306ba05841dd8113184a1cc439980690ce215ac4cb8897141618ac70084990daa14142d086d10bd2364c4ca47398e0e238c45388650e2e1c644cb86330c8218fc2aa862b0f1619c434387310e5e26540a985730e7138d61b28b9382be0c0a2c1ce33172626741f4835d06ca0e7c5f78582972738cc44b89910e062e4c4cc86350e2e0d9c4f94d658872147a5c9c9910e0638d434a86971aca003c38b83ed172538d64cb862b0c96282c24c84e91b6538ce718889697f71d8c5fd4e318462265a717c6a30e8e13b42f84e2b860a225c7158943061e0c2c495896d03be38b61e982fa9c570c1444b8e2b05fe0bec56f83d3017a25b47108315125538ae182819703be2084495831512d9364e44b823113221c1c2898d930a62027c39881d107760d94714cd170605364e2d386710ce618ac4cc86330c9226742de819f0dde1c5c1b382cd05de250a402c731152a2012263c24b1b250906123824080b7016c2634c6380b6318a69dc05b1a75352e02d8d4a97e7016c5f94bfb80b62fea69fc05b1a7d019602d8064801b016c006480180b62002541c05b150529b602d8a6c949b016c5264a4180b6290251fc05b147d105602d84149467016c51944b980b612e2510c05b1441287e02d8a1e941b016c506400f80b6003a334c05b0cd12d9602d8b6485ab016c16a48bb80b622ea44cc05b1131223e02d888e910f016c443487f80b621fa43dc05b10f521de02d887690e7016c439404180b60102021c05b0085282602d8a0880db016c036486f80b621ba433c05b10cd218e02d886290730d8c1ae81611071389e2fe86911c4b11842f74e23935637844eb4e2185da06dc0184e1f8266350a0e6c25b0399387618488909933016c64c4e1b8e8235ac1814e1980b6071468e85cd098a34ea70bc59f0b4612fc2864d4780b6351a70ac25b1c2704ec1da4e118172)) (q (ReplayFast.packedGroup 6 0x7a41814f059caa06ba752cea5125d3c0e31482870c5d06d60da819c9e03022c3554eff8c6a240277ec1e305f60c0c19580ce9df707041744ef988d225da77bcec90e5d3bd60bf8bac9de70dd41aa4ef1844e18ba777c03106053bb64ce89c1156e2632775c30305f60c845e94ee992ba0f044b84ee792ce0f044bd4ee592c20f044ba4ee383562542770c2ad0dc50a3e15581e3051d3b7e114862e9dbb3afc4cf4edb94e225b276cc31f05d93b5e19082ec9dab0dd41b7893e9da7257453889709cbb0a3472e4ed1801e20fa767c71713913ac61598eb09d9b2d5c38c4ecb9a8e0bba756c9b513aa274c75689be9d9326ec33989c49d833b044b34ec792be19cc4b14ec592ca275425e894e9d87259c4eb8ec1897a254275fc959097a250a426cc8f10993af615e836906a13aee4a584bd12c137666ec893c9d730c744624eb788f2118a75ac32d0df13ace19b82ea9d631d943714eaf979a1c5a756c46913993aae45c89389d5301a403583b49d4f25c41bf894684c306ec1304ea5853e25c2751c22b03393a865e689c89d233a2c7484e9f851a0a143154e919d22275a74ec76f0dc53a6e58c897c96030fc45804e999d2a02fc0dd806c94bb0af452e4e9790ee1c9a74accc51d270c741744e918e022722747c3331a851ce619c87389d1b26f422c898896872d0c4d84e8b8e02272a744c1df03393a1e2548c9e9d0b05940af83649b3f01a403583b699231dbc6cf487b8ece324443d4e83801e223269ac76f1a693a0631a85bc9cff0aa473ec3db085139ee298892094af142c52b4e7983c2399a1e7c153099e0f3a3fac7f507a139de2fc85ea9837041460d4e75862a3102739c3f10afe1d1a0fdc69703f539c60f183029cdf078c1804e6d865639b26c0c57d1b0138963518e249cdb0fc406683009cd70dfc1ff4e6986562f3c07c4e678bf217b2732c3251b21398e1e9835e9cc3079c19285ff1cbf35f46424e5d84fe1b8a72dc4f102d20a340074e5987ba2a9418e83db0f120bfa72bc69d0d361e2272ac7c50f1d394e34787590e89394618f8b769c9f04cc0c34897801e225a5d3c1ef16661a8c5d34e4d8c66172a725c69f0e8d392618f8dcc9c8f0c6401c820289c313842314e45837e0bb2721c3ef05f5390635186a50f1138fe5e780fe9c7709f415c4e31864e2aca6dacb510e821a543c44d9183ce0bfa662c3a3074201b2650c0bb00d932061bf87011b6a0ffc5e48aa9048a2f5c0908cc4915b18c44568c7698d70cbc19680408dfb157c37e4c4b865a1bea624c31f1a7530ce48c831712e930962d28c810b35308e56f888f83be00ca1acc88f06b22d1639187211527159c541423784a208da0b5c17d07e203340b54a3383721732400c56111311ce60db82e886b3197c54142f58bd630cc2f642e5837e173a144c99105122564172899d06b2267c39c8b4505ea25b41dd8a93189630944a14739984626641ac899f05ca267414489590de2225c4c888e3114e2194635896d1526066c0cb880103be24ac0228943063a0ba45f8836707421ce451989929003225c43288a711c62644144895905ca26741ac899f18d625b45498197184626643858733189615ac4a1876f063a0ba417688010a26145c6244c6b8e160dbc1e08a7116320ffc1fe85530aaa131c4f68bd69527308c4cc8359133e0b944ce89910512256438586f1112e2a4c1dd83db07ba1ccc007856b0a0a1dbc6258943063a2b7c2988d9e98970dd415e8cad15f52a4e4cf82fb15260c74495894306ea0af457d8045195930961828897032e077c176892b017a0c6448842f5860a0bd444b4c2386b2267c172899d051225644c888ab91c6229c432845f8e16349422f88ab17fb19e42b9872e91570f24683870b11561e5c650445f9a4a341c3858733152a15d43cb89db08be3282425c55513dd0bd617d82fd03be24ac18783191286244405e82f486b3212c1ef83588753146417743599096225c4cb875b07521d0c6e384f106b1212e172899d13220a244ac870b112e062447188a710ca25b41b78b4510961d5c4cc8bfd0ba61c5c38c8d070c6a18ec2aa89930f1e1e4c3c1878b0f8a1f343ec87bd18460eec1de83bf0f2e132c33a8465184a07cc14f8c39080a13cc27a817312fe034429684490082121a612c189125606c40ef8a1505f60c7c4a14c2387fa0a5c14f86b303b208842ed8bff8dda0d3a5fec897132a07b4425875713320b944ce896d051225641b789910e161c5c3198635132e2ff44c986290be233cc688484b92da0b944ce828912b20dbc4c8870b10962fbe3198716968b225c1858315128624ac0db8c249097225c425899696030fbc007484b90961a8434f800f0afe2d12425c73f0c5615f42bf86d5845a003a205c55f03f10ea639f874102d215f41f0800e85cb0b944b68065132d0b96172884b13220a244ac870b112e0ea44cf840b12860af41b486d517de087c0ce440b851225641d4899f07820b944258999184a2c74339855f132e265444b81ed08160bbc1768367063e2af61fe829f1255102e05e80bf15be219c171872687530b941d4899313220a244ac870b0816250c612828912b2264438583a91326212c4cc82e50816250c44b8abd16020d9c1d582d513321d340fc863315ee0a7c0ef892a96030a24172895913221c2c1d489930816250c5f482ef0a2e) (ReplayFast.packedGroup 6 0x247a81fc15b0b453be677c8972a07b14042ce48bb845e22ea81dcd1706c940e63b48b4ea06f25744af896912c611a44b35035845229343174d5d8a7a357430f86f4a01b40344ca5033922e246c2348914a01340244b950319a920ffa817c5cd04ba1722561cac3138140b60e382eea0570f643a1502987d21d0a813c9d10c6a26e26f5c94912a625446f58946a04b01a4033866ea04721d445b88f313dd408643688af11d627ba155c2ab03c6086a7cacf9506c50a0637386dd05020ada5c0c32d170137361f28dcca03f096c0e7501d84ba073a80dc25f077100ce018803305fd3d363b58f4c9e7b25ec79e89cea03301a4033866ca02f06fc7cf501580ce071c4394b3f96661e2459f50139a5e08d2808c32d17893d8e22d8f6291e310e42394619852e1aea29fc53f0c3223c2807c7330e5e0eec3388a1ea01b3e644c9500b91323a72804cef912e139be1958e6e98db14e46364c5398a626e27c8c63317911d461f787509e9b184c51a47518ea21a5c3a0483b801e20ea766cdc712313ac60078b0103d135de15781c31aed3a7e1df8ebc882b1d7c20a4e1187463842700c6af1d61278e1cc89e2951f1d8c1ac487b8ece21ec547887693eb1a643a9873f0afa1d040b48aa50be227d414286311d3e12ec7004ddb8e0e376a67acb7b19e9334604d8cd097af02645eb4b7996f62de25eecbdd1d9901163958044882b14bc20a4efd81323d32734c08b1df90d06164834083af16bc0eb40fb9cd203ea294c00f0a5137c63b78df097cb15fc5f24f43855e3e42758c5d31e8519863308eb09de70af47794a5d8e0a29720b5c57f02d539fe1928e7e997f0c3c65f4d158ece34527e0c7591f81295618e8a54942f1d9c50b405b84be016a6bbc33d1aed401e04b80990809401632785ca83af19dc0eb85daa00719dc6e885daa00319d44ed4fff814e329a7fec1c511f134fe0df8d3e9fef14f47fb4ffb86fe0b6266fc53d19bd3fe634f89749fef0d0c37f4f039e0621243174ff59f8e25ca7f9c7530de93fc615e894a9fdf109421583db05713fb678b89d09fd712f44a34fe9939e19cc4eb4fe7936619cc4dc4f01811a3c02561c9cf136e26344eb8ac313393f9606185269e5b3cb44b44fe382ca3a7c1f94f2d9e5a258a794cf2912bd3f862d6877a9fbf154438a4fdd8cca06f42e743af94da1c9c2e7825b075d3f6e0e28ed89fb30fbc3a34fd7995e313c5658e048eff0ff41ff826502821dfa7b9c4ad1ee53f564a385a712913f4e19080ce9fa3023404586a697cb1d6c5f24fcf8eb629ca7e6c1810b3928fe1988a3e9f9729347de4fb18e860a347d84fc99ce60fbc4414fc78c6a2c627e2ced30e2a1c646e7863506de25da7e1c963163225da7e0c69707c21d127dfccaf06ea38127b0c7051ec13ef674f862b1092173a7ddc3bb0e893ee618788c89f6f23bc7c588de9f6b0fa46da8e1a9f67003c4144fb187e2220a7d7c1830b41375e76a8dd696530fa45944b918d122e42449c82314e2224a7d6c677013e099c35d4fab927a0c444854fa98e12302a7d3c8670e4d3e964b9830b12913ace75987269f470e6c3cc8eb39d6602e44334fa184623a227cfc23103393e761858908826304c409982ea9f37242c4868a71123d3e664cc846913393e5e0e8809e98cf05a46334f95850a0d7a7c9ce3707aa109a7c8c3310382084a7c7c36906160ff27c6c93d11d224fa7c5c09b012a238c22c84749f13027c7c3c2730e613e16320837717293e0e4b08f81963225d27bfcc030f15289e3b78a269ae30cf46b84f7d8cfa11742ec4261844e09827bdc0970132100a266c4cd0bb13de654187269eef31cc5e3826904e607fa7bac64107022e527b9c4b10b753dc61c180810e313dbe31f8d4f095a2cba7b6c02d00561772571c29915c5236612788d89ed71dbc52bc18514ad3da60ab8129030d29660618a589cb31dbc18e85090db614146628e5908453d9e18a8317120d3c7678e893c947f071451f85ce9ecb171c3288d3a9ec716b42ec405f9202017c50a4f5d8f0a20447ae4d21824a34827b0c375057a0d3a7afc30f06322422655c1d519553d762398475094e13ea7adc17113dd3d664b0837512953d5e71b8e629eab02fc7654f53931a11644ce4f518d2a1b8a71ec3e71c793d3e2cd841b0b390d864548361039137766ee81c89e770f5479d4f4d8f2e1f6c1524f4b9a4601b27a4c4c70e2d0d8612d83609e8f25e41bf894e9e8b0d9c5ea4f439d92272a7a0c597084d3cfe1b789689d233a4477b4f3d95ba24e279dc2ad084d3ce6497898318ba245279bc4b10e2d138e27184f10dc508460ef82fb04220672770c6970eb23b8279ac4ed09e217c2799c22503393b8e77189389e6308c41b24f2f8a1e27ba751cea3001d3cb6234895c9e5707bc17d4b3786522cda794c9af126225cc45c894897ab2f5438c4f27864a108a792cbd50e323b544b4893d166a2552784ced51e1224f2791c0cd0f113c8661d803902e53c7e3398b1c98df1c244748c6f0e5d3c7658e893e81d30bec07483029e3704842024f198622246278bc963097a253278ac95f078225ca789c953061625f2637cc6f12ed3c461858c809e1f095c1db4f0d998e327a6d2c9731b4a24c2653c355194e0d42785c6e914fd3bce3828ef29e130dfc4aa4f078d121d124fbc32513ed2ece0968bb283d3))) (q (q (ReplayFast.packedGroup 6 0xb6c16b812304963662069c02110622ccc0078035109e1e240078b3301da018e031873080431e2459980630041009601c8f5c8043008441d8e82803b1bb415f82c10ef631143cd867f0bb500460088c9b0eaa32643c48b33062a00746274021804a003c06988290b4e30441098caf00421bbc3858fb4842714a40e6c74d03f22a4c39140d381a600964418b3f0eaa326460880111936003c40387f7004a2ccc4118897144607342a985550426313c18a836f107e42041dd803307fa0ffc571832105261e2c41b816f0f2d20fe0078823189e0dbc3aa8c990022326c18a8c110e06201c3fb8025195e3f5c0108b0f187e068437787d10b5a0aee60d8ca6842730440e685550aa6003c41187030022326c40387f7004a1e24599801d14d643146578fbf064e008461f8a1505b220dc377878f034202c47f041cd801e208c3c48afb112629ac65740d38e9a12e4768401d860a4312008c00f006a2ccc0088fb31cce20c44318c6d01a60074627883f1d06003c0108755193236fc1648c1103e6009459f88231fae1c2c1b48ebd0dde0b64053877281a7007462781f30eaa42f464c4011907e3a0c608801d189e07cc3aa8c99001e00444418a4b0e060c2c010837f13be00be58486ee802320fc74186fd107e3a0c00790a900420074627875519320c2c164855f216200442d98c6d006a201c01787f716660d9c0e682bb05b20ff41ff82d704260a5c0d2832b106e2244069816f167e1d345b988971a16149c69c8830a153157c657883f1d061d3485445298a523b42858c55f107e3a0c3a590c8a153380c7684fb5967e208a412c825215131b61dd878916660c0a587c703100e1fdc554802106fe277c2aa855305ae09243c5483f8f122ccc031883e9027204c258855693ef15bc0a58b0f0a4520fe00780250fee201c3aa8c99003a313c41f88831e22218e0f98a4a907f1e245998063001e20fc0088035166627dc2f888310ce6218a4fbc00f0ce2218e0768730907f0074627800f10760f0485d483b9822378444b401d803a225a40fc50b0c2e122a00ec7891666207c00e8e82903f003c40f800f1bc20eec4fb482590c642c23aac897104a3a0c007878916660c0c1dd8754904b14bc3a9800f10763ad4412483b912e30443a98a87189e003c7da8011100e1fdc3c48b33107e20c459f8a1d104632bc38582bd060e22e47d98c6d0f6620ec41b803915ce43443774e9f8e16042474f50d1860e0da42d690d1112231140aac10902de0efc2b880c702a9434622c90cf8ada148a866c707219715bc5785091a122121a862c3df06013ed6543878916662874657800f100e1fdc0128c4f218a20dc18487690a5e2d3c37a8c9b0c0e20a47da8e8321962fec181888307763202865cc4f001e432a7dac00f1f6a432e45c8822a19301fc76850c5865e4312863c55f00fd4316007803281f302ec0c080f8a1871bf42af825f03f143062838bd0a17f142c24350bd8616292a5dec765177942ee5fd88229f931cfc3a0857d1f9142e644e884304252e162ae8b84a16f010424650b5826a061a713ce270f113cfe79f897c9b9718cc5ca47ad83c61eb2697cd2f1b960d7a006c55f001942ce38389a49df73bec03640938c6e024a858c7250cae0b52857c52f164d42b60e3806ca157067c16f445388a6115c4ee50a98e461c841ce82d4a0bb180c82e4f5b87fa0ffc1498f5a94132ac44ec83dd1411298629d90a9007e2982854c33d017a3882853c08f01160aa410d8aa508414296806899e95cb0c441608ae4a1471db4850c9df12f9427e39084c10b49427627284f10b45387e05f833b0a6e387c080509b856e09ec13f835c968b1d7c5a24343868636b212ec2eb1a9602fc12e806ca133256c4808944a12f1bf40fc813714d942563b18bea971f19345c786dea127071c2e54a4b8f122ccc5254d1d8bf23472848c4f316712d8649383191219133e2678b610d71423e6688b38a11b06fc2e5508b8d4a1cfa73bc1e71ced41960669064a113115426e5087848e16f2842c873038601b2841c7c3035d420617d8fd30605292e6578a4b193541fe33b809ea0fb2ccc6858ed0907f003c41f507b86ce39d2588c029162141e621184291c6e331412f8133076d2dce3928b730e4141de07088ca9c4b079c7125075807e085a0f4c3ef03d1347e4698d1f119d3f663508fd8a0e700fc6b35071927218d449a506f936e2afc4e04a338c2228ca836c3ef1ce103c628084e70b3a03c4243506b8bee40ba833cfd120cd2efe19e8bbe88f711ec10b5069833e285255dc98d133a2aec4db506782c21d1a62fc1c718bd419619082fc983314c460c502d86163fea10ec2b1043a09743704f0f998a40b2693c4251e1e10a25b9cb731a4d00360068724a0c726dc4a88d6f1271418683089df12022552830c9671d7a25ea82fc307120d1dfe0c680a70efd079634e81e4a0bb079c1968d7d16ed416e34e8630907f2ccc01a8d0b107d22f619d88bca0b307bc2f74a358bf628d20f5c1eb001d415e27684f10bd1404e8098364a0ab0a0c14385eaa0a708a4326862a978301a45e05051844a0d8a825d04b154a28242f5504f851a1aa251ac76b1469413627584e715b1412e2f68d6b0bd1412627584e70bd1411e2f584ef0bd90fae1f683eb167d411671b84249fef1da430a8ff6a08709ec1ae5041a066) (ReplayFast.packedGroup 6 0x435e0df819ca1ab1d4c7b2c7430e821a8483e4dc99a7e021a69dc65106463d946e48d3aa1a7273c4eb899d138243344d54dc986461bec29e8dc8a1a3269c496891312de2ab44c050c983ca093a862c4a90d7142ee7848716a157314c4a9508b9e62396c505505f877636da825c4e91c79410e1b390aa949f061429d859c849f003c34d8a4e806b04e416a824f006909f617d827d14e5198e331844b0ace13226c7cbcf1b1d3bc62cf85a50afa1432113c56705aa195c77882271f5e126273ec9cf0e06269a019c999150e28444e887b3134e15bc33a897713a20cbc45e8033217538c605e8ed69b5b24141f487530e861d042bf857d1ad52b26564819c94230cbc50848bd9c6227444cc8e7d129a22f419d853d1b5a2f3c74889a72083030c6f34e7d8f661db473e89b3201317d466f4e7d8f6639f44bb83431c6227441648f1706fe16cc1978b950c662f3404381ed04620bec7d78e3c9cfb1d7c4e74e3f8a7a2a7271dc4e9141538c64fa89c49c2f05a482543438a6e0d0a701c53914352d2e1968dac8bdf079c2f74749897e27946a987491696380c70b883920f9385e25f83e913c9380e3a18aab211635b61f6800e9aa72f644e44b4b93ca12fc03f874914cb0fa4814874109e23f44353828713e60d941cf811293cb42cc4e54883846206742e38fae8fef40244bd475da13a13944414135826a056e0ad8e168deb410449046d38c7a354a215c42b121a417c484442b88560c341848926885724fc1898922826b385c09a8186882b1d4c3a143598d3e1a84007420f80fe14bc20a86f880ff10ac5fd86f50bf61854107875d169601fc4ad895f12b20d6446e81fb1ad901fe10783590eba157c297807f0df226c44a587f7117225d21acc75d06b116562ca8a6488570ca437a875d08561c8c390856310ed10ae32f86d310ee27942154df39636268a6dac1671b692d2e37a86130c2a083c5478b4a9bdf2d0c25f86ee9adb254c64cc9b912d225f445c893a9697260c4a08957125222e44b541fb9ada07ec5a587548deb1d7429786f4968f25bc1e0895a83f707ec83e8dde8cb31d040b4873e8b270f8c213412f825e0d7a261c969057a254a25fc9610e162692140c9950ade268a107c75d0c0e19642c986f70e421c8c09d8257082601b426184bf168e083c14045938cb2181c3ae86e70dea164c39041359c2e01a409a8dee96ab06143b7842a961f2d2c539442184b20b5207bc92317f20c1418880f70ece24e43b7875b127612f44928b0f120e061421083671c6e0e4c5ad8e3105f6044c1b2819b050607c48098dcb193110862108b55049a0d725aad043057103de4838185124603dc5878429084a095c71d82fb161f0f7c1e9893b097a249207bc907030a2f9407b85311c160acc215842900b60f74007850509c6168a532cdf305a903de0c28be514ca2c3c00783dd019a1094214825716aa14ec5e780f7026e38c41db4b55830a2eb471f4b0f830a141429885a494cb06145f28a65001e14142d084e909e22d54587865f1c0537ce1d38df296ab2d54394840709c5380e314893294cb06141ee8a65161d2f961568e7c94e729cc5f28e02a17b061429d85a4832716bc37781930bb942ee4e88963134e0d244cc50b5874a1d9c39450b18ce221ba701c57d001d2d16701852900b62d121d5d0b107560eb453690a8a1631d3433250a985aa07e2332c7230e4a199416a50938cca424a83ec57d20f9420619d853d19c141f62bf800e9fc3059c0074fd78a5e28627dfcb331395314e4b485b31f7e18cc629890113ad3efe80882c90b92172c78188a91f6b215c275862a911b26e44468fb50d8e314c4eb46c7911a3ed44d6870306521b1a7dac2310b923ebc42b8d4c8d8f25f431989de816f038407180a5016d057636486c70b4a05742cd468d8d161a3400746758ebe1eca0acc15b02b20c0a266c675099a1ae27d9c777087a27b27d7c62b09d618ba25dc62b0c6212ec24c4efb82d2003a768c325156536ee1f28dba9d2314dc19d80bd01f93a0e046808f07e52a4e7018a930a51389632489a480671da47488e09201e00ca6e4c3231a7e07146e480cf163d37261918b1f011605940f88a3a90973dbc38b87190a1e19044254d9984620d8a6b9c67f078e1cc26a8c76f1f5d32be2d686ee9467021c2248a32993705642ce41c78b9617240e3844b00d9326672b862900c2125c0074c6d8bf23862627cb7b10d930fe34d869d001d29561eb800e817302e452a4c178bd6411c3544bdf97ee1cba5dfc331176b021c0db88fd1845021e042808681130cc45f88cc51df5021e0448087001d2dce32585090db92da671b83d7084d2cfe0c2853b177d2cce0f385ff19fd1a4e3498691001d2c3e3b388770849292e2308bde8d031c044ed878513da20d431f8f6f0d021c5444bc4a91671224e4e98d7313a9207e29d803f103d220e85a859a90c702fc612484f834a001400f82d70246305a41fc2d50f3120ee385896e906f0fbc1f88e25001d20c639782770e651ade19e86b6905318445634823801e15f46e4480795ce2ed423947f7865a24ca3c4c6b308091d561f8800e8a531c942b28a4084271cd41098732847b0a7c18981fe84271c1c33989a6806b0e6c5b48d50804308f461a8f8f052e325c3ec87d50f021f142d481b0801f034c741800f006a008483e883081db)) (q (ReplayFast.packedGroup 6 0x272c338885b134902165ce89a480c72f344c380630d22292a031cbcd130e17f403180850d2641640074085979a17f456b80848bcf0ff414980e480c7261c5e6850b1ea2265c2fe863300c61b743ab89cb0bce0eec7f2cb75010d179e6f089a480c73d445e686710d1e179c4e58e8b00c53d464cb8f51089e3f927a8cbcd0bfa2b5c0184ed78c362f32729c7591ea11ab636f8bb90d59378e1598e0a85e31dbc3498de305e11dae1f18e5285e31a4c00782ad0dbd03964d886412045004687b90f90ed60c145ad8ea121fe1d641ef8a6b05f60bc41d0809d01ca2f94008869521e1039653580e51dad0bc6212842301ca0acc17850ff932e272c18290f721f21dac7188d430742027417f90411349370e6e189b0a1fb14ec5d64dc38c8223cc79789ba941f15e46e1476ba1ee43e4750893312960c3c4e3876b060a283a1edc3db07ba003a178c09d05e143e649990f712ea0c5418389c721f2252a87dc7690f6543e675087691c7d43de4998919062625d448c8933063243d654389c6a1e71dbc66284250846060c159806ca1e341f43a24aaf8eb62aba2c9c17f0b25135e770907c85630ac46fa40d981b219f426b50ef9a66212a863c763218d43b66be82faa1d319f452250e78a62147a872c575078a1cca7c4c67f1f11384e2d386ef151a37661668716967b06143b786b69423053c39947518ebe2a4a38fc52f1435028e3a880a30bea1c7c49e8a8712aa28442978ff3215e25a459a89668147028c82e875081471c7c6ec892512ba028c54389550e3e24f4508875112ce384c59a896312d217ec2978b3c8147028c4858a8712aa1d4403f8963155a255c3008533164d43662978a5e81471c7c3a88537065e1ecc0518ce1150e24f44ae896312aa1d7c709d0e512cd3516705851e943b05bc201471f8e3e14643a8841b0a5e0c8c17682eb04b629246708a1d0395106e19188c1068614dc3d98e311a8a2f3c12d8e1f15fa01b420d875f1d511c7e19187511c2614dc3d980bd0e3e147a50ec32303da2872709cacf0ea11c7e043851720960bac17684170e3e06ec7094acf86462b3a508c7510aa214bc86c83231422147c05e8acfa096287617d8acf143928463a8852f1436258c86c8a9d0ebe1eac2fa860112ae2d2c4928a8712aa11347548ad51a8a067c50850d9a1b2439c4ac50d9927a436487550e7950e259c3a8852f143624f44aa8963212e27844ae85f51fe625a44ad885b0ce2412c57650d9950e25543a8852f1436258c84b8cdf0cea17d44b389e112b930de0cb81c8900f0c4c01c8807186e2ab2702c769002528663068ac694232ab4485475192b228443a8895f0a5e226c4b1875312d243344ad4a11942225a486a896094231d44297895b12be226c4b190cd12b1226e3038a188ea31d4454389548ea3226c3a98a110ea241f43a18e050e7d284644d8a11169e1d4c297895d21ce2a7449e4b4f8ea6083a508ca111135279e2d38ad102f632c4065889113cd226e543852f12b243a44b4895f0ed201fc4aa90d912ce257442c88d711362a743d98b4f127a10ac49289df196218fc6408aa919062db41e189db13da15544ad50e992be3cb48748966a1d71d7c1074d5d8ea63572874c75f0f66083a873c96712c6439686c89e0a1c706141938428a12f436484b84bea1b32f2c4b350979eca42565fb89688b07160c848c1bf010d41ee33f907a9e5f3dbc79741ad8c720dec0d68ca296db0f145b6508b8cf641ee1e187309c0b0fc434a8e04941317e45048c849ecb1d34411c8231ec941b683e8742a0cf29340e3504b83da021a7adc3131eb513362d384cc9f931bc40224ec782c6419a6b9c7091ae5396e2af90949c47157c84b48c38d3218a22a4c931122e26144de8aad12e5127e4e7893912f62ab44c6403793f6259a010c64f0c8e273c4e089ab133a00dc86689d70c6600842928b150a4e15ac4c6844f1f9e25ec2248a330a5a24e402090908043193c4ce8037123e031463789d31356270432389cf1186220424f83bb1c460f7c1f4897b12ce1c2c2a4895106d2302c15e8acb069e16bc01045498c9e191c4e78a4d017e021c7ed81bf127241ec177449f8c9e267401b891f018a031c06189ab1382288c32389cf11fe230c4408a4d022a18cc86689d70a921ae435d8f631cb6276c3bb85af14fe1764290849e9cb7098c14b907d1f9e25ea24fc9db0f0a076c408849e8a93270451188ff118619c433b8b871f92276c3c2856b20fa1d6c0ed8811156e25ec24f8b3920da24e224fc4f9093e12a42a485470e16043201bc64f006e293271dc75b1a77371c53949f1817615844f84037933a270405d85610a62147c224898d08b200dc0618b14806f02ec29885610a3e10e407c803708e531be08888b18a5e4042446c88d2155044645886470ca2293486c8111150e193c6298e091a763b7426f856f0a1b251425e895a89bf1cbc6378ec6822314bc2b08087214604442ce850d09be139450541118462412c096811106ba160472d8e3aa0973cc4825908aa14704cc0948d98a14300cc48d4c53a1b234ec4a9864f13ae3824319852f18a628dc8504c538c66193c4eb89531c12428a363c64f13ae183445a85330d8e314a870c16d0809437e55b8980a1bb044479848b19162183429984490082122286dc5510a3d43663a990d5a1aa208e6e383f11045) (q (ReplayFast.packedGroup 6 0x2d0c3774a1b8ea643543a08ff101451cfe39f8b4920f927d64fa8749174614bc3a98a1b146e19644a589c91a52271232ccd810cb22d240074d2993c225d25d1c75321aa26c23a0c75307d236b48148741065e15fc5d140f39b16147c079909e9a131d4c53a4bcd862631025d1d07d0afa0a1c81d8e1a969b05fc212842907420ae2533c753107320e4836478d9e2e028c3958ec31fd618d45438dd68e8b12f449f42b180c2021c6a68231209a38f40078e8516e903966b6874280570ac43a280631396269401589870f1a299c5e6850b0eae14b45a685510b3641f44cb826314461dac0724b4d8562018c4e58bcd0eae02cc3a289a50f1a299c5ee899714461dac072826320fa40a23b5c571018e1492158c02b130e246429a870d016625d4158801100c6272c6a9802b130e2f34319850b0eae2d344a5837f155215442cd85a520fa05b434b876b08092d3603189cb179a1d5c01589870a1618cc5a685510b3641f434b8e5d0e812d363868d530e32292e1b384d68ed70a4437142b1979a00ac4c3861700c6272c319850b0eae2d34158907d0bcd1d1638680b312ea354c3a24063816625d43c6806316861c0406c89a521ca15a43b5474587061c642aa89a489270afc0d8402b80563a2c4e58063016625d43c68b4310ea299c4cb845918f21bbc6418f8b03262bac4d88b6d162a2e744ed80ad0fc61ddc249843b086d00ae031870d0056271c05989750f1a2d0c5338bcd1aa626943ab899708b21bbc7c58a7f14522bac58a8ab7149619c405685710e8a039458883bb070605c418b83fe95d7177413a85d895af0f148184aa582e2049453e44d78642350a015c9970056252c5e680f98ed229d2015c02b20722f32015c78d0e1a24cc00880f90056074c26b8919136202cc4ba837f0f1a21d40d588f313cd135e87d8bcc81f3018c3c6845916861772059d0f5179a18cc0598aa50a16135c3198bcd0ede2a94285859301f20104059856b13963a2c39786711d3a348c1568e0b0a5a169477a8183001e01b42768bd0954b02cc4c38a4b8ad61e3455b899681672f34059884b8ede2c3a2c9c76f056a212a059cbcd0ede0fd43c68063168618cc4e58e8b0b2624cc7b680d90166261c2858aa51a4619c439787310bb6269452581d50ed6011c2aa8d090b812a965e685930166261c3b785e6949715d44d2476b80c62d0c3c68f6d10ea370a2f3ce0b17d502ce031870d00223a2c5a189cb0f1a03647b6893301f224645e6876f0de20fd443a8a670c66119c01c862101660a4415982ad17da08140c581d50bce1b74338872f0e6217640a980e5008e114c2e082c50ddd179e12484f30a12141462e806d001e16e408a813f204102ce07c89191d16018c5a189cb0f1a03645e6876f14ce18cc37386df0d5a14243388263051a1cbc398815301ca02cc4a5831d21e5164e5e6876f0c660ad42c9817f0306179c425876b130d212e2858df48ed70eec5e682b51d16272c07c878d00c62d0c43a863308ce010c7b687310e6619c44d888f31d3a142428289a500da003c552857507aa3d0c7ac90ee8bcf164c0bf8bcd056a1dbc3b58505001e23cc4d885e71d16018c5a189cb0f1a03647b68875134a212c1738e8b13961e3443a884b079225841928dcc946b15545d1478d80c626ea3b5cbcd056a272c3198e9d0ce22694367c85b132d179e1b38f268b272f3415a876f0b260c94214459387762f3415a8e8b139618cc39886711d3a14141ed40f9979a1dbc38681850a6203e452b86911832324415985510a0a354c2c985e707b61ada2f3c0630de22f3431986210e321b7c3568367051a109a2c9c70d179a1dbc07c8c191aa614c464885050aa21a441598fc1001e2bac2c940f9830a2f343b786f100c618cc07c907d055a0f8435b85e681f318cc5e680630ede06142b585310de2272c74586cf0e5e19c407c85a51a46382a07cc5310ede142428585050c422f3c36f82b3055a01b4007816701f11b3e3198bcd0ede061415a86b709c60f6a348ce0b1831179e77086970a16188436f4293801e141472942038eae2d4483e873e828705fc3b786cf0a122da2042c57f0ed5018e4cb814313963a2c3c689c7141e179c3868bcd00c61a44149861b002224cc1fa89970286272c7458a67010a252c68f8d291b6203941c38a350e3215ac66385c10e6502ce1c380b30e3204845404085979a018c34882930c3624cc3868143139600444cb85e707ea3a2c53386af063a0214072805315ae246401c8a4b033e2fb4101802b1df92b5e1498633179a050c4e589971d162d6c1788e5915ae15ac39989a514b30eec52c8de695af2f342988c908bcf050c4e58e8b0bcd292e01c82e905da0d9c05787190242038a51acbcd0ede0e1c38c85510242049460c8a8112311e361498a351799179e4cb88310ade2692149c9970e1a050c4e58e8b00c6299c4ba85e7126600445b68a4b00e20a4c1e184031ee22f1c5718275040a21d401c878c949702145b68a67149603941c18718810b11540424a678c7e26c2525cb6d134a12c42aa8a9101c9179e3488ed68287265c3488bcd0e1a354c4d28a4b07760f7c1f883ef07d2003c26581430bde13b46d9414392ea1c3449980110bce15c42928bdd02861c4c1ff4a4b979a1d5c53345e792ea2f747b887130962179a2f7c5ff0bdd1a464cb8bcd0d1e) (ReplayFast.packedGroup 6 0xfd41648305060e2bec215892f0a6e238257dcb351792289418486af0782297408d84b1057a32dc7fb8b6719c528965e48b3509620f0452e811b057a32dc20083750e0a3d8451280170f1e1e943c987c7014e02d41848a1506821b1c3774a2585b20b74183830900320634850879313c22c9a200c375012e026451288fb15f6236c2008c19826a240a200c3c108012bee5128a8711f52896025804700e201cc024806f144a40847dc88cf0132026c38282bd0dde169c47788f316662b8667688f6944b24043198afb0aa2289460c830b15c2236a60cc05f087211246464ae191ee0264039807100de012c023809b00920c3c18888cf119620a450488b315c21d6c48186730d792b8646f8c190ad62adc4714a25944a0c3c1858311119e236c465860b056a1dbc8718bb907b5289659188df012a01cc038806f0096011c0248a1500be067c21c8c5b1166289447148a3861e0c4446788cb056a0f7c87146c78b6a2b8203ac4490a5a147c2a886c70b9d00a61868375057a0b64057889111922b343828cdd19161eec4578075005200b418680e108e6228c22481750a5a30a686d8aa898430cac68b4c07857624ec18789d497fb0e947494ba38b9240bc3364b458b563082593c7c70361200e31a880294633cac79182fc823f047c09180e293cf096c09b806c91e3429469b82810ade11a44d544478a0e111c2464607a00a193c45485c90a733ed43174415882a18aa15dc2bb13a21da42978a9d0a72263c49d82bb13a21da44a986070f662482303c9d10e3e270c7eb8607137206ac03f89d712062214463830d150e25f41bf82d7057e279a363c6330e350aee29786af13960aec4dc833513ae1b1c3b6897d11e2254c1bf893b060e021c14f888d18a628c44548197164e42ac1fe86f316092c9e6a6862b09d61aac1468cb91a623cc2446c953137217d44468ce09463021c4e582bb1372173c2258a3104622f8a518c2bb1372272c2e7844b0d8e172c37980870eda2f8c116819b05f60bfc0b283f291e3021c36382bb137223c40df85cb0b9e1bcc28c8e4491e31b1c3b6897d13960aec4dc8539131e24ec62985f52102201c49047d380ce2daa363c9cb057626e419a89d70a72263c49d852f1462270c629899f08b230c43d98a9d085624844a980390972028c47890690b9d12e6043823117c63ebc5d143358ebe12e215dc9cb12760aec4eb875f143601945a280a312fa22e44a942bb8576028c31a8a871d350aee35782bb13961c342d98b27010e01a403382310cde2f8a15dc6710d5e24ec363852f0576254c19a87d312f90aee297870d0b6630c415d4a5f8462021a50cc17f16d11b1e3868e088b632c6c4e145398b621d7c70486c7138628642d887690ebe297c4a989b913ae274431a85a70a722a342dd819f08721c5c1b382e90de6318c24445b18a7216c454e8952964f021c50f8e33145b021c118886f1b3116c636389c3143228b430985b114be272c50d8c9894bf24ec4e889b91ab2275a50cc6c71396314c50c46c78d8e380c29c8601164e2ff452f8e0905752ff629c860117f91b1e29c86010d8e2ff63d589528d8f272c3638a1897c718ac31784eb09312f1609a8c091c12286c84b4ba397822d3e1ae83e707ca003a576c08f0116160219cc33917892a6606380c513b9299e0068a6681e703cc6fd4837906e3942079c449010e065c2e6400d938a03cc0068cde81e7003429786fb0646003429786fb21b225d448c80f31295083e1e2816f1cd503ce07989c906fe3b2400686710e922f24757863319e62bb42e589870412067c556893281e742bc006c00d150e25d2006ca671d92180c4998a990bea26c43af852f001a028c45c8a9d12950036297875f0df2157c0068c2901e6083a54cca8715312cde297833495332a642fa813513623a843a489c5139226944ba89cb0cf219ec5978f750aaa154c8118b6d132d2a667648a67826a272a51bcfe91381286e3af8824940b1a1c31549f59f7e274244fc3851a02120a15cc6051531095e1ef8327030a438c21282570572361c5a448758eb62f8c836475d999634ba3a9c83b15f624046ce86350c761d4c2aa896e8ea70af441d885d11b61e2c3c787d10f4a1f143a987810eba10c43774753857a20ec16c82dd061e1d4c0d84781816a00147ff475d857a20ec44f885d0622224416b87750ea70644377443188a210c450280d508e51d063028ab08dc31c1c5fe46c988b225aa20ad0551bca1b8219fcd7b1bd2391a072d07d01c90aee4eb897d137227844e841358ea61ecc2978b370ea6435409a87490a5e1d4c37c83230e82252c60580a2826b04d45a789c8826b1d4c29781350df23fcc3078a3111360aec3a080a285771bb43a4830506463b544dd85ad0b5e22dc4798875134a271449989751232252c4488e9f0eee1e043ec815b15ba18ec31e82ba82b719dc8004135882a27d42978753026a1a3c35286a314ce41f4007808d02b504d64fa852f0ea63fcc50d8743051a04d434a86c9207e003a09ac7530a5e1be47f9841513ea357430f833f026a02343ae4a1b8ea614bc37c8ff3082a27d483e86971aad10564fa841520fa1a8450d8d091295286e16489f5082a41f435086a50e921d0450d80a2882b10541f487530a5e301c86a80a30e922a7450dcff1146d27d66848a1b13ea1d4c86a8749146f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x640d58c89136a17cc65789be808b1dbc282816b008a2324046802f003200b4200870506ea240438c8633096209244d48555138e324c34681ab0dc60ad449b4045899600bc00c802d08021c141ba89010e3212c412480451226155464981ab00bd0116017890104921c141ba8719096200644648401057a0c445d08c9f195a0f240228c27078e2c9c7b688950bfe22ca0b5c5050ede00bc0cf89010c661b7434584f1005614143b7816b17721744159844b1c163544036416b8cba19a47058d50810b06140428b5482170ad41ed84290b0a05fc2c980d300860aaa042c50517721b945dd805b0e2100be15e837505ba005c01684010e0a240438c84b1024a02142d98c93057a0dd4382808516820c14164810b061e00bc07b410b857a0dd416e8705120208fc1aa80a7196e1c640928b41005223244ea83c1021602d43d187e7008a0c6a085c08511920af41ba870516820c14186802f126d021615e837505ba1c1438c8125120212c400b8b41119210043778085062202c445f89b51ac63dfa042c705057a1bbc480802b06ea0b7438c81250962042c00b8b41005a232420082c9010a26d44578c93061e08fc07b8b3306aa26bc05385af0b5a1df43d380b4810b1c141ba8719024a2404258801708020af4601808482170af41ba82dd002e2d0401688c908021c144e689010e320c44258812502162d9c042410b805a0dd45a082bd0e0a00a41a382c91fda0c14017c08703722384744402d80522324200870506ea0af448087191b3a12c40178555005a2d0416e801713da1e0c3c987a70fb21e0418888bf13aa266c5318cb51bc100b6017837500521abc3828d9d0e32240425884010aaa00643c987d9005a042c3e387830f4e067c31a82bd0dde1b1c0f98341118e301c4dc8c8b05b210d463880af0f0201d4669898e805f1c141ba8719120212c46ce8401031a05ac00c802f061e3c32017c18d02d6240431a870506ea1c646ce802e831b23244d4402f805e046c779802d031a36e43ea402f803224043828375005e1c620b5c70506ea1c6448084b11b3a100415e8b4105ba0c4400b8125010b1e0c3c987a70fb21e0202fc70506ea1c642aa8901005f12c420082bd13b900a615e808507c2017c0b58a390e0a0dd438c8cc7080224042588a1504920164416802912ee00bc32140298e0a0dd404283e10e32017c0b58cc708020af451c89010962285412487930fb200a4016c70506ea0af41a88ef304de325a014c705010a0f84480805f02d6285412483750e32331c15e8a39096210043c187a70f261f6416c87810c6a327c3e380590ffe1bbc3638191005a306c2218027005100b61ba808507c2017c0b58705120228541248719198e0af451c84b108021e0c3d387930fb20b643c08891005a1f1c363863513da1f2c057819f0b5a31c46698545053e30d420283bd01ba30ea2a2c97100ea25aa016c08507c2240402f816b142a092438283750e32331c2588401057a28e43c987c70d8e00b421a8c8a82d70dd4480863305920c2c5fc89770c6a25c4414896d0ea625aa02fca730e0a0dd404288c907c21c6448084b110fa26a42aa8401139a36744f6897902d60efc45f83bd13b6132c31a89b5138e1e4c3ec8633057a285402f8c97089222941aa898b0ce215142a1899b09ea4222539c8c907c225e43828375010a1c644d48555120212c4200887d139a36743c987d90f061e9c15e8d1b06121e0416e89dd964e1bba0b5c08511920f8448089cd0c6a26d44e389790c663d8452e821f020618ac317869f0d42215c007805f061205ac48e43e187c21d6c4648d3b138d22de3ad86991b090f863ad8a7306ea0af4382808507c20b640578a15033e28e4200826313ba27144d288b71d5e240438c8d9d0962331c3c1879300ea1e9c3ec8987192e1e04377835503222c9c60d8039086a31c423949dd8eb6371a1f0c75b05920c14187831101ee3f3c83e83e1055210a40c28ecc8b1304ec27285a0810b24043198085119216244e386b78eae18b6344873e8b13162438283750e32240425886af08020af418586ef1472331c44f8b09192516263828375120218cc3ab82bd0b1225d4315821f0c5a3eec1a7462d8eae25d46e3907c8b131a244ba45858846367c83c42f1917e21f44ee408591920af41a385851722271c4d88fb9126637bc2ff808505e116163ab88c906ea0b242c2819f168230c43ab89c70b120c440c289188b130b244e3830f062203dc48c83df0d6d16163ab858507c60f84007907d1bed16163ab874318b61d5c1ba82bd0afa41f434b8ee1055a142c2c285890b2210a418282d9015e147c3828375057a10e442b862d132e26ec6d7898698631a2431588a915f3182c6af462d8c5a087c57c834e805f1c141ba82bd061600ba464c13511912d9e601863d13652c9e1248e550d8d232651288c913722c1477f89d0960b40e415d4afba0ae385a512c52f1192404409a82ba91c3087c0cd8b05069d14e610f853891932a1c464852f11c225dc480863512e2404425e48c991c22a1c4648a0512e123264708a870ed214bc81c89271a5a2322502c52f113523865e4863307823d8410f8a2511c216cc0158a0507ea2bec2d98705057a0b241a38c011e512bee81c8a2491c328943578b350782297408d8bc909620af465b840111c228e464948e1944a) (ReplayFast.packedGroup 6 0xeec17d83030642030c83b43d184f623dc481847711f6026404a830f005e081446b81d107d20c0c22b88db0eb236d4815427b920611dc47d8099013612d447f83d111a609ec01781d111ae23cc1f486bd0d7e0c0c33886330c5618a44fd822f09d23f821e8c90305920f4446d8e3b11e50f4623b88fb096a23fc0378071009201cc023804b017222cc04c8095012e026c18a8c751672081480384030c6a074c1b781b307a21f843e044b5920611dc47d809b0e9a12d446d8315200e0d9c59d8722896b0124025806f00e201cc02384b488ef11dc60c454591ee14f605c806f00e2012403980470096321c459447780de01c40248073008e012c05c88b308ee23fc03f84dd990e23da25ac065204511de23b88f700de01c40248073008e012c05c88b30132026c35e8673183111de23b88db01723d347db447788ee0c4c87d88ca88ef11dc46980b903e6401c7bd836706de0eec46b8ad51476065c0f8808f05062d3a23bc30708af0dfc80340b980e601c4037804b008e012405c9022886b17dc60980f30d8233ca215c095012e0c64071437586ce0e9415dd00711b502e615d80b9116e240c1ba844f11c610065ce88e686eb31542f4840111ed0ade04c809b19d902e615d88db06ea23ec18a80b911d60adc47b864718b6067c63a42b78132026c63a819f0ef2172a05cc0b911fe026404d8ae111b60dd415b88fa86eb236c15d8375060a0c4c37d853d11950dd646d80b911fe401c7bd836706de0eec46b83519706021a13dc099012a3712084cbb30fe502e605c88eb0576193c0849093107e4014849864f0b923c0c25b82d51ef104260f982bb0172181c47540b9857602e447d827b060a042213dc0b911f61d442d981f31a3d02e613d88f70b6607cc04c809b06ea236c21580b90d7e33a468f863306a21c8a05cc319061e232c46980b9074a2902215c3750ece236a1bac27b11ee0aec04c8095062a33a4472820484f70aec0f9807f11f609ec3b288db056f0c5415d8099012a08140e88cfe84f71a1c324862b0c521b7c36e8b8f04f612d415b887717790aee0f98375086a0aec47d80650ebe1d443d9842a857710d41ba8305057607cc18a8319061e236c46588d3074a38441748b5b11b2412c18d85e11c1910d647f8375060a0124025806f00e201cc02382bb204210d447d831506320c3c46d88cb11a614c45ad818508ae18d447b876f1cb22f94648800f20963cd222bc8b712061c045258716886b0124025806f00e201cc02382bb2042026404d85fb15c110063388ce887c31d7c29443758092012c037807100e6011c15d902103e6026404a8d1f040a31d40e8819f07c223dc1e3837505dd0f1e1b383c687c3025404d86870bfa330c2f843c78132026c80388db074a33b447f4375815e025404b80e3017a232a1a8c09706ce0e943c488da857717dc46f85f306a217d447d83190576232a1a8c8f70132025404d8c7508ee067c21c87790b9d0aee15d85f511f60c1418a88db16b6412c18dc5f11cae0bfa178c44f04dd0aee22785f711be09be04a809b08e9099654282a0847f2e744cc41a1833e3a020c8c17f0b2e06363468e9c82d705ac2aa85530f2505ae38c8715070618fc3c941098ebe1bda022c2bb0a5e312c022875f13ae2c144e58bc513a20aec30786031372270c31a810912a62c144e8863505761c5c1b38739010d011629780450df104263af8e1313ad011619682ba805f2324014804513aa04241ba82bd180e0b64017893b18a23ee400c802d08021c144808d210e3104260f981090321046e6b28d4e821714b45d64109805200b402289d1119227543828375057a0b2438c811b198e0d441888f1307762cf44904045821604243828375008a1c641648bf9031a08fa085c1090e0a0dd4022871903e606446638555061625ba084c8c9008a240438283750e3212c40178249003200b420082bd12f20f0452e811b0f2620ac377824918b10116016805f008a00bc00c84010e0a0dd44808719049212c40848ce503210426464802d139a1c141ba870d057a0b241a381150236331c1a883050ede06141dd8d2680bf01143828375057a0b2438c805f0212046c663818d06a203dc1dd8b3c821306340c8405f8682017c01689a6808b00b44648045139a246c1a0816a808b00bc46484010e0a0dd415e81090342011448e819f035626d418688911742042c726871b0aa626a2085c1ab136a22fc00c819f191232bc4df8c61138d011646481a10212011438682c9068e24dc3b783250215068608480450e0a0dd438683470e3206340d0823f998e06420d0c76f05920c1408580f683231c1415e8401005e00641ba8719120212c44ee418d805e2404124870506ea1c642588019005a10040c84109805e006401684010e0a0dd408489010e3212c4124818d03233ee41878cc7192506360b5891300bf00bc00c805e82d700bc48082490e0a0dd438c84b10032100415e83111742017c64f410991921c1415e891d021224dc30585ff136a30044df4109919200bc4d484010e0a0dd415e81ab061a26d45d088910c1217cc0b5898b137e154c38d84ab094a042422b85730cfa1372084c8c9005e0af41ba81ab136a1c144d48401061a22440d38019117e06842f989bf195e1dec3ea8ca702121ddc304898b007232d462282f11ec20994102416b917e)) (q (ReplayFast.packedGroup 6 0x1e6e29e83f28f2f250c3c9c94511ba25023c8c92b125a24c486689348f1f24c4234892e8f1738dc211416ba14a15bc47889a6808f011c0b54785808e2c9a3c1c04719251e060238e8680ff01fc0238a988efb01fc0238daa82b701fc023815a8b8301fc02385c08ef7011c03f8f2e8127011c0494779808e01fc7d94777808e213a3bac04700fe3222229c07f008e114a340c07f008e1a0200ec04700fe00723b9c04700fe20523b2c04700fe3c423b0c04700fe27da3acc07f008e3d6a076c04701d9009603f804700491d4e0238f048ea3011c588474b808e27aa39cc047188d1c6e03f804715410e2602383888e23011c03f87a08dff011c03f8f5c879f01fc02383ce8def011c03f88048d8f01fc0238c1a8d83011c03f8c808d1701fc6b1445f808e01fc22f465d80fe011c6ed438d808e0e320a5c07f008e052a307c07f17ad181e03f87608c07011c69c45ef80fe31f22f0c07f008e32d22ecc04700fe309a2eac047193d002e03f800a8b9301fc3bb459780fe1dea2c2c07f0ee9160603f804713b5151603f80470f3514f6023807f0f2d148603f80470f09137603f80470f2101f603f804700f912d6023878288ef011c3c94059808e016222bc0470f1d10ae02389ec87e7011c3c543d1808e31121e3c07f0ee50dd6498892f08d224d2178c4f10b010b1e03f82c685a72c0417d42bb8c0a432215bcbcb0e3109ee0c290fc84df14d405e84d7198a11142ae851e8407079c72f4201833e3a4a0c6cc670b4503961cd86fc81330f7c43a407f98f2229a039c1c511f2182c0e283a310e501c609a804480df3a0c1f9828d1a1d018e0f3805f9ca20c7c6be404ba12e2f2c38589aa809302345a74027934e01fc4d44015808e005401389ee808f017c47d852f00be23ec09a8903008e017c47d8099119e1854031404780be23ec09a8903040223fc0378071009201cc023804b01ca22cc04c88cf065a404437f90210ed20632100c8e700be23ec03f88f711c601bc038804900e6011c02580e51166017c47d8135219a240a0c6c46911ed039604c88cf00be417447d40b9972a2b145e3409b8aba34d204ac75704062d4434a80e4810b0cf4673405f80be026c47b405f80be236c04a88d3010a401c1b488d708ae2fec47f409b80be236c04a88d3010a115c47f809b017104e617d8c210605017e02f8099119e28cc471805f0132233c46f813911de0bc44ec413988b209ba04bc185064a14ec3088b3f007e2edc6bb80cd088e01b409b8139214e003c2808bf5149d017e024804b00de01c403980472042025c4818099119e017c0c688ef1cca030c4718de711cd063604a88d307a609ec46b405f8092012c037807100e6011c8108099119e0c9404a88d3031a23fc15b805f0ede23da0c6c87f00c7026c47b405f8092012c037807100e6011c8108099119e0adc02f870111ee235c15a842308520d9c71b817f0e2e1424319818d00c5025e04c88cf012a234c3ad87ad20fa40ac58388d7005e23fa04ac201119602644678085012a025c15d88eb1fb602bc07142bb91960264467831f010a025404b80e3015e0bac0428099119e0c7c1b383c711ee0dd415d409b85a633a2042c305010a232c188831711a6236c04d837519d223da1bac09b0132233c3b78b0f07a2240c47f837501671c043b782b50e620eec51e90f3084605fc1b3868d172a02cc200c60b15350dd63b78099119e2c3c48183d111fe1c0415a809b0e620eec87984230a120d9c6e586e281370264467837511ee19c45bf88df012a026c23a844f0bde3eda1e8c76f056a2ff41d281c115a60b540c1888721690dd604c88cf0ce20dd4169890286eb1d6c1ef87ad21e1021604c88cf0402234c18588db030a021447b8ce90ce20b4c481875b07be39fc87842d38ce202644678095013619cc47781e70be22ac4227860519810216182820111a60c2c46d8099119e01cc038806f0096011c02482b50ede2cf445183d307b6240c46b80850c1617fc81088b304f7169c7d442018132233c0e9c8fd01c306dc04340b992063d94479409980de01c40248073008e012c811847711f6026418a88db0632232c0c2830f11a60c140e988f70ede02e41c787d6817311dc47d80990632232c05c831511b6019447f8fb70a7606140e988f7175a15443b7830504021cac46b870901c20eec7a2842483a714f410040e1840201bc038804900e6011c02580b91166137423b88fb01320c64465831511b6080405c876f1f6e1ccc2b58a56813308040378071009201cc023804b017222cc4718099012a081407085d70801038605c8099012a08041ba827b11fe08140e88701178e1cbc2b580e11196074c46d876f14ae3eda0e9c3bb08ae234c19082fa81c301bc038804900e6011c02580b9116611dc47d820106ea09ec47f88e31ec61c043978099012a08140e98c750d5e222404b88450856038405285210eea17643e088270b4e190c0d982d30e2d0dd62a2820084f709ec4698375012a31d40cf809705d20bbc19080af01c6232a13dc099012a0814100806f00e201240398047009602e44598bfb11ce235c4718b9d0baa3ea2100c20111fe09ec47b890303f71d2c0fd4201920611dc47d8099012a0f4446984b5062a0c6446d88cb16160744100819f1c6112d61e888d31206026404a8097040a074458588db0806) (ReplayFast.packedGroup 6 0x3041b38d99203123be29684491fbe147a475c53513e229344dd48e194da02ec19b48db8892182466b89ba91931824224852d0a1628cc85b48b5863a142428283db21e5198633082d4900f0ad46b847b3898e090450946d39062170225cc2c90e1a04d4022852f001a12e43fb9011097a028c0888974897304d4022800d12e638144b5896d11ba0422038c23117062f045f1400d80e2003409a80450e020b2438689df0c6612e2038c8c9014500360068135008a00ac5e4400d8a5e40445028135008a0b2438684bd014601c4088800d0d9d19d68728d330a7918560bd801c8c274124231460d853a1b4a300c17d019a03fa27ec4fd128517ee2b78a9101e6152c0ed810c8b33028c25e80448a7f250c4c989e112d914de3aa87428207040c7314533814e045c08644359bc2250a009c0130cea43ac00940f3a1ca20c42c0401381e6270409a802713ae1da4009899d1ea6343429140f38e3e009e543853301e6009c56784348a6714bc5a580f2868711042df432f89f2016440840f3826a434a013c135004e0d0c47a86150a7e03cc5614027865e1ecc66f8135004e2704079899d0a661da430f4533826a275c30990cd139d0cbe54387b3065e337c29b80f30c0217ec5e78435083602f47188e911c3e2bf446288d90fe616641b2851f1c7a217c7d789c8886b03cc09a89d70f1a2724196c2b1204a406c043823116d503ce29985f519be14cc5438a05139e17d44bd80f3131a247c21a85330a5e0cb46704533826a28148694435900e24e2079c4890c1a22d463583230a6610d4224844701e62e8a244c8b518d612223b6c19703e11d7e1f48a1e8e9304b43f946f9963611643388ab90c560744564452998124252101c3250405140e0f683bb01d113f663f885a88d70cdc05785170b9e410c393400b8dda0afc16085bf001611aa209c4610a06122a12ac37f05be120c16b80af0b7e1bac21c8c28843700fc195841300da223c10cc21904aa086a209c44509fa12321f0c32b176d0ec629489a485ef2c0c70442dd959e187a084c135004f0424022875f125a1bc443482dd004e26ac543896f168e0bdc4a283070d810bde16e80f9134d0b7635782f7166e0b7217bc109008a1d7c28642dd8762244c16e8109014601143af892d12de2d1c18989a507c20bda1d8c6af05ba0424022875f00e226844d283e1135611a4286841b13450bde4d5836f18810b761d88b37128a104c4d586f9134e042405182bd0ebe24b403889a103560ec41b38a1505ba0c1418680af05ee363c48946f98212028c022875f0d5e12f2209c33507630d9c08483b1021201145a3896f0ebe24b437880270cea0a7c489831307f90ec61d8896f008a04245a3875f125a03e44d38c41062623844894109882625bc3a488db13561be44a289df0c6604245e089a50eda239e194806c8edb236c4d58045082625bc03889a10e921be44a289df0c7e190443481150baa2cd2209c10906ce01c44d088db1356011420989a70e7b18d45ca441382120e4c71b876d134a1d7c473873d082623ac5b98a210bf60ab40f88e2c91d71b2c86c473d8c9614243b68e9d0d1a05fc39e48e79c6e192c1eb83d5080e1a34472ce9d0a0a142450c800e91c701ac194c22917c5042619487690ebe24b437c8945134a236c4d58749021225bc183837f13be18cc47183bb07ce0f94346800f0a0a37b437148e38ed22e0c1ae835f045208bc84d88e303e20c0c0af868d14f6003a471c5fb0d0e1b7a194c6f9128a236c4d5874900e226844d389e112de1db4084c32915660f4c0848e628df30c8c038875f134a2cdc4b789a111b626ac496852f0df21da44d38635053e297c47182eb06c6012457748e3873242c435d48e180e226844d587491c7e1da467789a691b7286c4d24749808a1d247048a1b17ed235e33c85808ebf01c44d081350a5e011446b87690ebe269c4d584691696268a46bc52f1d690cd603289a480e3235c038876d12dd01c619a80708de7287c043433591ae0cd43b489a6866b0cd4379867311b50cd637989a5066a236e80489a2866b1bcc458833507ea174c58e80a306760442379c913116224b446b872b0082236c244898100721da44d389a30ce60cd4704873107760c4c5568ae7033e074417d86f31c9a2b72244c60d0a66122246dc5f511ae1da445883f511c2172c67988da91c318cc2978ce1066a26ac1918bc91289237e4548ddc8223044425c48d791ae26ac19ac3351349235e53a88d691b7067c86848d7970204d45028045150e25bc38689450a1a2f2431984b91349234e2a287cd03b1233e51f844b0111232e0cb8ade893f127c48f48c7a07629da244c44909110cee19d8894917f03a428f48af8ed614f2453d07d0e8d22960db8ed891470fa471489fc912b02f4444488d817a0c84444ce45010d21d634d8630874b0e946bc43378a3e0b547ee808681fb02f419b8535007e388407e42f5810e07b417a45d188961742439c6711ced03ce4d580f30ce226742d9869910b62232427c60b063e3862422d0ad1d2920fe31689c88eab0fbc3aa42e585ca021a415cf030b9d20a67c68952904f14d428f4815862e0c5448a81d3125d201633987e7950a1aea32dca67138d174632d85d08fc3049c2ea47d780561c5230cc6770c311eb60dd81c1064200c458f47a38b2e15123d0d0df1345))) (q (q (ReplayFast.packedGroup 6 0x23ec45a80df056a02cc74e869d144e060c2bd40df81be0bb2410ccd71349207601c8459004a19fc655873090130ad4198842281670cc4059469d86ce331438b85090c663a722f2c63f085515ee44c89a482330bb42bd89a301be394455381d3023115ee17683c7135a11a44d0857b01bd0f1e71d89a485db0cd44d540e3836e24b206fc31d01be350c174831d0d39037e18e892d078e010466283a11c160d9c24e891305da02bc06f838f12b60c740718981088a141c860848d1e9e2b7c2f28bda81c7127406f8809034221a401c80e302da026c4d38d070e3207f609085d481bf20241fa81a10a5a26444c0803901c6037c06387190242155c0fe817485db0c74176869d9196021a1e3c3a11c1633140c280bd0a622bf428f8445179d068608489a9060a0f1c352896f034224b418c8913030a02f429888951c622bf46b0825b013a2f3c6628e0b082e141c85e41a1903a269c1e386a512de0c1443481a10112127434e87150e2e0d9c3f0824705d20ddc0e2895b1342284c01e89a28d3b20744d383c70d4a25bc31a869c903b0f1c352896f060a04244d4876f109626b43bf8913063224b445a82b5011202cc371864b13491f56044855d1a6a038420488cd010d038607082e88eff0614298809b198a3a3a352c10913520c5418b892d03a6244a059c67101651a764d0857b919e269229cc5a701b21dea0d0cbcb0dd20f1c1828a51104206844d043c7928a04244d4831112260c3c496830b12de0c144048991005e256c1e98b77167a268c4d383c7130211644d28e3b135a298c3398af1178e29fc2ef85790b5e09cc46943c7821226a4185896f060a0c3c4968311122600bc4ad83d316ee268c59e89a71012025c1e389a10c6a0b462de82d10e2d10f61e982f7805e256a0e4c2f705922aa40e4896f056a1dbc79d8b691772003a1f0cf730fc10f1e2d38a3313410d3e7b183c70bb6062c2e48dd4850f0a1c1458dbb06ba1d2418141db8ce21abc2b584f10e5e27940ed86ab050e36ec738834d8e920d720edc4f103ce1a747f0830282831d347b28b0314ca1d0c352907c821f0fd41a3802f1356043c5a389ad1eca2692087c10913522b2c0cf802f13560c2c15e836905b215ec1a38dbf07fe0ff461a892d069e0a5c37484bf07c22684802864f197a17e430889a31302043c29c834c821f04740a080a7021e1edc0ed84dd02b629121f0c16d023a0da415e8869034a0f8464b834d0282029c08787b50f6e1ec42cb84b5012610f42dd43e1815e21a43ec87d50fa211dc04985bb087a10fc2cb89810162244c29a83e0869f0da408489a906160ffc15e82d9023a36fc565834f0efe3af22bdc369068e04244d4830b07ea269c47e89ad0a522d1c58e88e9152a0ffc1fe8d4904d6137440e89010af523f64d3834711fa15ac47f48fd934e00bc47e89aa9203256c01789ab11fe15ac47e890092071f6c1514901821226a4185895b057a0da416c83f5135a14a45a3857907fa0ffc75e811d0c1e029c65248ff92b600bc4d588e903f626b247ecddf14061d5247dc2f7179520263868bd91c7638223f5c5af0b2d133e26d84ce8f9700bc58c8fc7128a18cc4d081c50b9e14647ed45f786de1c1408489a910d20a7c18a87191a0e1f2c28bc8030ba9144e25a87830fd61c541c54027804e14b4224906b1a89009e519844920d617dc2e688fb186e37ec5b88ac70a2623fc01380bb01d229343aa904e804f17dc5638a33089241ac2e688fb186e37ec28988ff11fa145c2f6844f16e222a40608ccb026e0d8c01390eb1af20d12013c6710c66406434c8809008a009c08480a31202216c4a14809868a0f6c4048edc91ff112433486c3017642da47ec5f7209643b247dc449010e06fc2e648f78c5e18ac78084eb1ad523d625e892291e7059c64d47f580fa1fd206dc0db0dfd23c63a6855f17e523ae2d38ab915d6234a46dc43919a5225e7b38b6090d71acc0ad814587fa0514202404d809a1ae217bc70d1c122f643ab868905ed200e1c18f1a8f9718ec44b470f82e61012254c31918c90ca6016845f1289020e04188db137d020e0f9808309521abc4d782c907ea3ca41948bfb13810ca62588307035621c41bf870f0c820b5c24182df057e0b042df812508ae1e942cb80b508760ca44c24083895215444d7808303560c1c2418d6e810726bc1b3837f138235bc0418b42895326bc0d5830703e621c44de829f10d612a40d68d5b040e1f2c09380590ffe200c6b78c570b5211bc220480383e60c1c0d584a9035a356c3e5880311d51f2e1fa87ca91d718cc67d89c091b70fd4006486b937a0a7c4d786bf0c6a21ac4e047cb9ba21f2a435c29f03560c1c0f9855107ea1af459c8633096218e46ad8c7315b61f2e4388da505be374c08e81dd0f9a115a006c00d0025179e13b87728527142c2968ee120fa179c2d182b302fe0a4a194c52d065226bc0d58467062221c46018da104aa032c57289bb085601641f989730d161f2c3ee87ff0b7e1104004886b1c763ddc4e1432991d62704478855d1c16236c017895f065226ea478c8eb1382236c22480d1059214b428f80871996173c0608199026e00bc1b1895e91d7236c22483110a5a11aa46dc8db089214b4475864f066e388c4e189e505023bda475c9a311d618cc16489c10e0624044af88ef8c6623bc66580870e2e) (ReplayFast.packedGroup 6 0xa4c4ad8b47163a100c338816d0be211f42ce4293810e269c3cc86330d7619c44d286f30be2118471e424f8a1a26940438f9f0462407c3e981ce83b700b44b789a7009a1f2456e8c39163a18cc279895b134a16740308159049d017e016896f0c0a079c0ed895b021e017c4a241db83ce1814296804d005a076c6c58b85088a141c0ac8b8b1c9d076e30280630abe0a4c0ed87268527079c302904683b7079c302852d004e01340168b4f1086094c44e907503b62e1452f866a83b705647b48f951821038e3958109005a25bc4d38027134201344c8852d08ce21a44d587711c0e18d44f08aff128a1544043859f0b363f1c53181ed0a02256c847815901c63a8a06fc04d135a037c4d5828d12b630344fd40df8e9a2aac29b404d8ad600b44b781db135a23a44ad804d01be05a2143c52119f9076e0ed87570c5a26920edc1db135a41f44d380df009a0a1c3a689ab051a256c45d89a4851b00b44b787cb0bee24b2143c9ad1b8e2692109c6a51289076e016896f01be01342b588e912b605a637989a482332d3c08ac74906c9037e06f83ef0ad600b44b789ad022a23a44ad411587ca037e0b483bb005a41f46088b5d09d213b406f89a7135a15ac3998bfb1c11037e016896f068e01342b580df005a25bc08489a9060a068418a830b062e26ac496894512260e6c17481c105aa3acc4d240df8d5e04244d489ad10d21ccc10989a50dd2382438089a30be207440f38629125a18cc433864f167239d408a89a111da16ec6b784a707190136278828d009a037c4d640d3928a043c4ad404d8ce215ac5ef86710ad60a4c026882513490136016896f021226a439b8587135a01342948e092166034c18a830b062e24b44a28fa31225034e39b804d1c121d8c4d389ad216614a437584f1050e076c35580d3125a058c0b38bb115123cc41b0830306ce1c744a285e305ae172c0d589a0809b1cdc53489ac805b00b4338804d0ad60f1c4d681190ece0a4e703872e851b0a3477d411982320f1c4d6802d009a13c42b5867115da1aa43978529104a382206fd07d0d422692026c04d1f9e26b2059d02912b5013619a8e0713560134059802d0232269c4d2829306a20eec13f8a970d36268a026c335135602cc08c89a701be18d44d082931c6e251470383670e3218ec31e81a1009a21a422585d50b9e067c5b14293934e21a4194895a809b18cc06f89ab009a060c176404d8c66037c4d587670232269c0168671009a159417640df8232269c01686710166251438087151b3a1c5c1c380de823300b408c86c305e226ac149855105ee35442bd42f7805a15ac17b89ad0d2e41f217bc02d02320bc44d588fb15e50bc636186c50ede197c44388770aca060c21385a1051a05a4278800e852723ec58b811985e2154443f89ab02322604285876f01662514017895b0526382c4d682b3165e1b9c30488e300550bc608c89810ede00b4149810b17d605fc17841198232268417b89a30b4e00b4338838594fe264217bc02d0d0e2692126cbc702a6169c58d850f01b21c4208cc1191349072615a8400823316cc3b786af005a19c4059894507ea21a450b86890d1a26ac4d68e0902fe1cbc2b5802f12b60f5c0a185a10aa21c641b38387070a144c2138b83093a1b2c15981c90b9500b608c824d135600b40598945005e256c1a889a485231f8438a4119849a26ac08c89a70166251414885091c6e0bda148c367052218cc08c89a7049a26ac47d871685230d9c08c89a7049a26ac47d81a10ede02cc4a288690dba1b8c15a8419125a1c64017855112b6168471b856b093a264414889a10356300c5b185d4852318242f987a0849b093468a89a0849b00b408c89a7049a1dbc1ca83b10522164436b842687630e5408c89a70ede10321cac119134e1dbc08489a9016625141b3839510ee256c284865f0dc60ad4621892c849b1dbc12688770ac6142432f85a108321b8a126c76f049a0a4444386d7172d0a46284876f1be23a5c36d8f40849b1dbc33087291aa2221a08cc9a5023201944d54119878e26b44d2802d016621a419486f312b5037e3868e0710d21cbc5e390c50fce10ac30386b8805b02cc4a28119135600b406f89a70a0a09fc17b40df87be26b408c80de805b0f7c08c89ad005a269c06fc9ab016621a419480de805b04644d5802d01663a743198594823304641ef89ad05220932176c86713490a463b383bb072a21dc20485290ac6296c2d0411982320f6a13fc3d514a909363b383b082331d9c27f8877076100b60598945082209fc2038119049a0f641f1895b001e14144d38291005a26aa148c4210e4909361268d15135a046414889a7049a09fc1dd82ec852309fc05982911289093608c84f3080e09fc20880b3128a0934148c5050db61b5c0078df107ae0bdc4d5424d93420a444d386bf0c6618d44d289ab0e5218ac12682d48233101c20880b30232269c21e89a1076226ac31a859587a64262210c4210e4510f621e8d15135510f608c89a70166251421e83d9005a256a21ec119134e1c3413f83bb135a0bb670482ed152e39dc4d142ed9786269208cc40704fe10441dd81190ad641f44d682ed135610363308e250e510bb647d87328233103c2068411016625142d185a10b2a10f44d540df87a6256a059c119134e1dbc0598b0f135902ce08c89a705da)) (q (ReplayFast.packedGroup 6 0x100c0a3853d0a8a1ee43e68f20849f046c4d186730e5e1cc408d89a30ce608ec084805f130233e4016896f078a0f0c35781f30c46015c4d0886918722b7427a84f70c0e18cc38887fb14fe11647b186ed0b92110c2e58b15014a334c0cf891305b622344a2423b925a017c08d8057134200b44b7824d13462a5c1e2823a849b17e417a423b805a25bc845805f130226440d0c67314c6116453f85df0b5e234a038c02d12de043c4ad82c910d21c343608bc9134a0eec3198071010d046e4d38057134200b44b7811b125a213c4a2810f12b62fec4d5805f130221a40d08913065626445b686c107760f0c5bb89a3190611640fac53d1afe1bfa0d0c02d12de269c02b89a1023624b44278945021e256c5fd89ab06fe017c4c0886915521c5c03584b107860f140d088130baa155c29e80a10492205c52982df0ffa076e06e8ba483430dfc029817101962e8444582bf0fba1f0c0d8411b934e015c4d0802d12de017c4c0811b128a2234489823b135606841c18aa50e31068602f8981134e046c4a28057005a25bc43481a10e322cbc1b3838109ae244c01c81db08ae01643fe88111b7a2e920edc4ab1a25068608489a900be2604016896f10d2068438b836707021f8426b8781095a317448941a18e2612c403585d50aae0f1405082990492068208dc1091352017c4c08057134200b44b78869021e256c5fd89ab166a2f24360863309620f0c1e2811b0baa155c0d380a10532068640d8bed0f7e05ca08dc37f021226a44348803024a3fec16f8cbf0dda0b040cf81f518b6268c22985dc80af076c08d802d12de068402f89810e02269402b895b10d2268c12783670e3201ac043900f0e5a0932127c11b1346068402f8981005a25bc02b895b0e022694434824f0e3201ac1dd8350849f11a40d0850f0b4e43a47b78f750e0221a41c1837f0ef6115c23b8945078a35243d287df09ae100c48982a3007202da0edc05712b62694043823103da076c1b38b4f0483413443a41db80ae256c016896f02361c044d280870462068443487190e2e01ac31983bb1f5e0464181411b80ae256c02f81090b6626ac5fd811b1b16076c4d189a50423195404382f51a9a08c4312904d1c7a08420edc9ab00ae256c02f898117f6269c2d386730709046e016896f021226a402b895b1356214408d894503b6067c02f898117f6269c18587270c6606f449689a51f42021a0edc7270c6604244d48bfb134e00b44b7830b00be26040d685b310d2328c0bd85bd0b860df437685ab087e115c16d89a50b2e3e9c05880e3122506f614f8c5703562c9459c411b80ae256c4d58bfb134e214402f8981021226a4016896f07361e6426b8913023624b414f8bed134a067c7d386551ea9046e1cd831f04ba19544d2405780be2604016896f10d21c2408789450d4a046c02b836f06d626ac0ed81bd0f820fcc21f823b134e024c27b85bb0b862ce46cd423ba18e26920edc02d12de2db44c841bd805a25bc1e08709152a14f469289a5218e269a02bc3c10e122a544748b1d07fe0ff40a3860f04d614f43be87e30fca1ee43ed8173037a015c1f98241098e08ec5ff85bc80af09ac02b843f05463f1c35a86b31bf215642598451092906f654a829f103a1bda08dc02d12de043c4a286a50782017c1b683ff02da05c448985310642074c5e78afc81c701a429880bb089a147a069c2d7089627fa035cf491ee23cdc2ea405f80be038c0de89a51342268c4d3802d12de013403589ab0c6a11a47d689ad099a0a344ad89fb0ce20d6456e809f027e211c469406b8a5a268c4d389a1023601ac705840b010e26b439380d312b61e646c5839f04623534222886f11ee13ac28f819d1c7a1aac06081cf023239ba069c02d1e3e25ba035c02d12de01ac03381db135621447d38f79073a034a0edc04d08d226b4146895b13f60fa411486710d3e04640abc9f9013d046e4d089a7134a046c32b825f04a626ac234824e823726944d089a70a5a013408d89ab0cde11a45c289ad051a256c4fd83e906b2189c0ab83648237382c319802d12de14b432a8867010e046c69e8137017e366406941bd837a076c32989a4849f26b414689f312b5076e02f80e3134e06f43198449134600b44b7852d10d2382c519851f125a021c0ed89450b0602fc4d58a4d00da354c24e8d0505221c5a0edc10f12b62b744d286710ce61d7c4d641bd889204244d4852d005a25bc0de8e0b1466147c4968087015e0c542e7819f037e25142358a79135506f622485cf037a021a071c0e313421824224882081c7013472d89ab11f6068401686af00be268c296846712de21a42d389a501c61c5c38c86410c7e15442ea8beb1ee20484401875704d226b406c83c5168e0f042a2807d0ffa1f7c44581db03ea027c043872d201d076e12a85bf0882001c004879518e1038e016804d1cb626ac47d805f1346169c4d2846712de21a41b3836f07060e041bf895b128a0f8438a86330c7e0fcc02c87ff01c616fc220800700121e7463840e389ae244c0268e5b135600b40d085a711f6142c296896f10d2067c47c82ef125a010405f80e3091a42fc594844f135a2afc2ee8aeb01b207d434083c51439038e22288e680bf017c2fe89a5209633fa02fc0270a5a0134016896f021226a44d380df01c6157c02f892d062a0a7c82581db049e) (q (ReplayFast.packedGroup 6 0xfa408a8905068a39043518e670bf2228c2318217027611fc24088f280d70d740358364813f06dc09d812f022627f2025cd53005a1c0c70481350d32012c1ac83ed013e26dc01086a102ae3cc40b3830305fa07c410682090b95059e0258e09026a0d641f681571e6200c20abce09026a0d640af80871c1204d434f804b005a1c0c34c835907da027c4db80211a9a215c71c85ce813f09ac140802d0e06382409a86991382012c1ac83ed02ae0034704802d0e060d9c09a86991382274c3448e7d06b204fc34f867111021c2c70386e902ce03347d8891f133a027c0e88417145225ec801853d00fa1fd43e783ff1cea07640b88093108d0a0601687031c1204d434c89c1009619c41828f97120909ae01687031c1204d434c89c100960d641f6835f02be055e338815684030fa445d88a6826b04d4043416ba0fa2e2209ac04b0ebe382207cc3171241028e11783e5051d01163ab883e806700344e3401386ce0802006ca87006603e400680a3026a011400980330e3e12e449f83c1086a00b2019c52f00664044019816b050214bc009870d026a292419c90a482d7003405180130e1a04d4022852f006605ac19c8a4904d61fda0b5c03302d60a0682e828082d722c4019c033001a028c09a804502d609ae1e08292806709ac00680a3002600cc512894284d70034051801302d60dbc09a8045078200cc19d892b13322f34488416b92ee00b4019852f026a01144b685b3001a028c3a290cd189a1eaa019c135008a0034051803312da1d14016816b0776410453b416b826a37840224033806609ac00680a3002604d402283c106de00b41a48abc806705ac2978135008a00340198f1705ba1eaa135c16b0a5e0c1437d861f001a028c09a804504d60a443a242939bc200b2135c16b0a5e0c1437d861f026a011400680a304d623d4148c41b159d09ae00680a3002604d402283c10a5e0c1437d861f0e1a0c4c3c6841b122236dc134c56f005905ae135800d0146004c382870d026a011413488c10fee0f040b5873284d30c8c1358013026a011400680a31e123c5c14088c1060a16644918269127d0a06009870d026a12e46f5426b804e1222134c29f07820ff20dbc4f109ca167209dc13b0771003609a800c822b066c08a8b8c801b00340094111a01e3bda006c70d0de214bc543800d02222d2c38f826912e206dc49789b315ba19c432d82b114be40944378b6a84d317d40cac02705e90446543852f0e1a12e40ca901104d204444a542698a5e404444d8a87008a0c8c1348a67010e06fc17481090c661e444e28add12e909a66378a5f010e23dc86b4195950e12e4006870d005a251c07c89b3135e0114866900c801b16cc01680450e0e09a40ca800d0e3e22f4567894d13be06de31982b1005500363868269008a16cc543800d036e37ac4a48e050f2d06de3868195008a16cc07c803302d6271419185b3008a021c52f8adf118e23dc0cb83bb0e6a409485882e8832b011413485b3150e14bc386802d0e0e1abc234826b169600341408deb032a021c0db8fa084d718d402284690d5e09a42d9802d0e0e1bc4135878f05022b7432d828da01e021a135c6350b662a1c297826b159e135c71880bd072e067c2e18e0b1ac909ae357870d005a1c1c378853f10b60cb432d4269950e011401682690ed23be42978b4b150e01144b6856f010e07b4135893f20be28ea135c1ed0b660b244ba82b1203a3e7a134c5b3150e14bc3868045153a24fc25c871f12ee18d45ca8367010e25d41588b831b324094719425d975201b2129cd3301e5093e00b801905bd08ee0518964842701144ea41a18c5e18ac2758b4e82d30c2c6ba411b835635bc59582d70246024a087c60305821bba072c4af0e71037e16085968167030c5ba407190ce1c745f4406b825a044a02fc1c5164234742628c4880af0b142cb404d8ce63c2c0d0402d805a25bc035894500e2017c4c089a5021e256c02b89ad009a27ec1f489910ce21a644d18459162a214c2ef406b80e2015c4d6806b134e02cc4ad828d1356102c47889a4816702cc4d0807100d6269c06f8057135a0134016896f10d203944d5863515fe1c5c1c089fb181e0f82059c0b3134601c402b89ad00d6269c02f8981075626ac146895b009a27ec4c88671134a11642ef808703a2405a059c06b134e01c402b89ad075626ac06f802d12de341402f828d12b621a404381bf05ea17e4496829f01660bbc05e81ed114502ce1b38d470e32127428b406b80e2015c4d68757009a02cc06f807100ae26b454789ab0eae0134016896f10d20dbc538806b134a0eec78340df80e2015c4d6811b134205a44d580df11f6269a0b4c40b0dfa23c41cd84be81bf017c4c0807100ae26b4026804b13f6037c4c886711be5046e0388057135a0eac0258d53023629341cc80bf028f4244177411b821242442e782ef089602fc47341099a8e034e22582e480e300b44b7810913520c2c109405780ae268439580710dd614a470490b30abe193c664879906ce362c069894480e3093c2e9802d12de046c11d829f00be2604845814707762d1c038867102d101c6016896f00be260408d823b053e093c2e9908b028e0f1402b89a1009a30e456e84f309ea18cc2a287cd187600e44898531111a251403889ab10a21c9c2ce836721c1051e6c18733152a) (ReplayFast.packedGroup 6 0x3d415140e79296208c4a4856b0afa162c2c3873b0b1e250c55b846512821124519848701ce010215bcf65129509b6338894b04da1d3432790a9180a28ba136c95104da15ac4a5894d0ce20834133893f0e8e0eec1008fd9127a3c2415b8da31bad09b6136894b0ce2099c16586330c9e0084526804b070a23bc85d42cb8c560aae2248a3314dd09b61368948854f1dac484426d92822adc4a142679c76252a108c94d03c71adc4a541b585920c441a9802f123d05462fe90ec815707b4876403b8d7612ac35e402992da2fe419a893f062224340148305007625ac30b803f103e14ec2858d6709de2f6c10e821b1c163f3201dc93f0622243401482b1066a25cc5fc803b0d5e0aac055897c819315e45088b6e81572adc58a8db102a202ac37481f50cfe3e1c2ef40ab8bba2bac46980050ea100ee227881f0d9225b2014c33512e600a44b5803b08b225b201dc96d060a24fc5fc82b106220cd44b9802912d600ec131897712ea2adc58a856b02a23f64026897c807725dc4b68975156e2c540da800f0076288c4b7403b82a224340648787007611d40558a7f0bbe1ba42d781d111a639b4139873112f906d60618151099603243c3803b08ea11cc21c80ab14fe2afc2ef86e90b5e25c40e888d30602099c13986bb0e6218cc4be869f120a3ef2055c1510ad619c433986770d6225f41e7875113f60d6c05584068193030c3d4853d019219dc57582c10156177c37481d104da09cc18083570e6225541f4897c805324fc188890d17f20cd41828029067614ec01f8601001e084422481e3036a25f20f1d07d1ff2078a108c501090e12342778bdb0c22078e4b989710b4e06d44be89fb054e25520dac97312e22b044bb4029927e0c44486853b060a2fe401f8601066a113c1b08211090e1ebc280800f03c625d401490b912fa1fdc2af80870a3e06d46504211889225c421c893f062224345fc803f089e0d841088976854f20ec6054211866a25cc2d3893f1a9e16fc319863505960844377855f10761c9c6c5895484cb099415340478e06011a13ec31d04f9000e15f800281e313a4078443591aa021a0a0c3e902811086033903488371c3402589e088331c340258718882f1c340258afe88271c340258aa888231c1c3b0400380061dda079c70701e510360458b4c88131ba444f40f18a7603c2203c04b20c1094e383825288031c1c33a43e386621f5210dc5350435083e184820e835b0c2c0d643e18c16421203fc31914f90006000807e878f1c1c87242578eb6095a1d8c01b0ef10eae00c8774873b00643a9414197f605021cbc5fd08250e56302883684071814101438d80321e121c2c53513e10d962968b8486c314b4860435b8e9a1962113c227010d0d4e7d5823a869b3c4c1094345986600ca07bc0f7051d00a65fc893f03c60c144828f6512aa00a4108433b97f225b40f183051c863c4c17d83bb05250cd649f8311121a2fe41828219066a25aa10cc03f0a76180410c4335860a2fe449f8311121a0cd40668d90866b2fe449f833512e90ce6349861a866b0c14233833503ce0ce44aa8b771b220c6c5b28d11141600c219cc34700de2dda19ac1e7120a255401789751eca25ea10cc1e7007e0862155c6b712e908663028d9104320aac71342b997f20c1429280c31b2108660f382b904322f845bb42b7866a2fe449f894b128608440258fa5005a1adc83e89fb129a1d1c1dd83391e1224f44a08ab7056e375c2a1863319760d4a19cc93d1f8e28cc4a34335866a252c49f831712120c141ac83f116b10cd633889431e260cb642d802c84232544135830b12f500360068210865300344494323801a3d1a17bc00d1d590bc60068ec485db003436c42dd801a2eba158c00d1a350a8e0068344852300343b8428f801a24da142c00d10f90a0e0068978850300344e6426b801a274a11ac00d131508ae006899a841b00344a74209801a24720f7c00d0c4507a600689be836f00344da4167801a18920afc00d0c39055e0068620825f116c0978f628277259c75589b68273184c2f4412f95d61a0a08ccb2d20fa0a1425d41158c2e41ca084c617007e14ec6b3408f81d21d72035c06b011e07a4043408f80d6023c1f481190456021a035c3e900d604ec1af406b87d201ac0978115021204e40cc80c302be1fcc7518069025638bc765815713f615ac01985250511055e04f86951d422d0c49989b11ade252a09cc13b027227f209dc09f00960d9c0ab80451d4204ea0abc02b0e2d04ee0258ece82730fa408a8138825f404c097834c80d70fa4181888f00d504d683e89fa80d70fa4181813503e2066c035413587d23f9204fc3e9013e0c0c09a8b8d010d04d61f4809f060604d40cd828306b6404a09ac3e9013e0bf418180950276097c33684c502ae2dd40f38167026a1732035c09500d504ee04f813b02ae059e1f483030bc607bc4534157812a0fa4035c06b06c904ee1f4809f0606223c04a83e906ca04ec035cec700d504ee1f4809f05fa2dd42e5813585c2237a04fc09f006104be809823500ce1fca04fc3e9021208ac04f41099d0a01aa04fc3e91392012c04f812f02be0d7c1b38bef021104be1f48115120a3f4c04fd07d1f9e27ec11283e9022a241409780cd01d603bc04f800e825f025483e8fcf108627ec0cc8225025e3f44067412f801a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c41f980930d761dcc22c88a111d5061e1e283c3078216044ac87e31bce0314208417993a20f044b1416180922a0c24e8367006a2134016808d027a0384095897d1bc225b2095c3fd02560ffa09ec9111bc22482095c16f08810386370898f133e1154867408d93a237844cc40719506159c1d684450a5a141c612871d0992126c274808d030e0d92024c4d70abe1bf40248fa7017e1c9c32486550c66332454982eb0a5a147c0438071087222940cc819f01c2170c4b889b9136624bc6aa89ae8227428c5a7850117ea1672070c24109320ee40bc813d1a2e05845ba40498dfa135c17580490abe14b42c180870a3e32cc2228a8f0cd61c9a024c04908d200b2024c2eb0abe14b404380bf02561e645fd858301c20104024866b098a13041b08289091a113c0af852708c2030c71e8b7480930894828804902251196375854c85d7157c37e846519921c9c32486331f4e02fc095834505de0bac0cf831f02ce0bd401682890a92284c4dc90cd1365119637e846488d3118c4e54465939600b40958583151e03840b3828905ea3b2442d4463932e3b946f0440b9d921b3a1a2c0bd0a62217c28f412b850600cc095839b068901a605e8068868b3d94149c23b04260f04149822a825700cc54982830abe431c7b287271f4e33241408213010e18cc32a80bf114a01c414788d915ba355433881e90c62413424c40e1863e0382034c445104d00d609580350abe2a3c034839b068a38c405e888d0a62074c0cf851f087212dc26284451e06059c17a8b430b7e20544b84345806a07061828bb5112d01a62af812b00d2135c7d38344825700d41828a8309ae0bac17480bf00da070444b4035806a04ac1478313860a2ed216ac1df15bd04ae1418313041238c405e84d704b62a0c16a90e7098a102a01ac22b04260a0c182802d1bc20eec1e0823b07360d7c17582e9025600d47d3803281370614298809a844f0f4c0c290e30a6234ac04d82b31a7a3d5a0f0c27b1bc6438a0cec6af0a5a157c04389cb01ae01944dc816d0e4e18cc6a785c318ae270c0cf893b03c218140ce86270bd505b64be82130592021c016836702da02bc28f84451b1625a4261870b159622e4377819f1276169c4e181e10c0a06742f6884308f505b616482d905be2ba4261819f1f4224ea06bc2c9139601941a6864f01ae263c296844908d5035e4e5822719920d9c32782c900ca0d34109897d010e0a24016846308e211cc291852709e615ac06180d707fe10141dd829f127636345a940d782da035c73d859c88c716cc164834d042625f44e58189089e116422a8451138639e449d829f1cea0514231846d15ce081c0e88273033e3e7c2a2896909861e7c55144638bce1af2229c1531b81093612680870546110e0f68ade888305c438d434b8696152a19ac5670a621d9c0c2833509821c8221fc4b5103110f61e981ed05f60c0c19380ce881f288450580690931101e0c1840f20150fbe33d88d6879f1adc01943b9801e1b5482d42a18cf60a821d4c1850cce1d9c1d4866b09820cd2132c2430e960994568843f0fba16ac84185c287530abc12f8d7086a700fc30885010a762edc5fa8b9a867718ec21543358ece0b542d242f385920c3c07b42cb819e2dd215bcc1d1bcd0aae3a1873f0d2a1d52136c48b09de359a133c76f0a0a13ac6a88f4a83931dbc0e442638c161dbc15a817f15362da210bc25b13ce3512021c76f100e182c15a8af900861ab41458216846f079c60b4233810e364c116c19703720a8c56f4211861a0822100c20d0562186c1474119840204643aa86a31b01080608c81e58e9a20e20c7c2370339046608c801503ca0fbc03582010c66412c0c7808683cb005408c81e4840300ac4e441e5a09601ac3198eeb010e1d1c6ff868f1d42063e86b81bf0b9e08dc1d441198c66005434c862b023208b404341198c661a6431588c31ce641f40b5800f13f6139c8268233109217c412882f305d1005610880e70232251c00a894b0d3239da0a4c1e502d5005600a863308160834133893f1246005431980e70232251c4a8894b0d32230c31588a90292126425b85ce82931a642be8e4b077639d41008f08802b04644a3814904ce24fc491829f041a2fe442a802d15ba2ce426884f7031e012c4a887150e2e15541c084770f8e0a2404381890366081c639846d002a15c4291418f8e9a19941b38af68293039c09ac027128104664a1894b005a099c49f80e70ba6215439586990232012c4a884171a0a3f1c31a80470aa6155449e84cf10660164215880b026a1a142c08c9d0ae233442928cf10292335209ac2630269046634c874d1b02046442040e7856e039c4a3894b0d6e25344a886350096099c49f89491faa215401684170b7a154c2aa85bb0e2e13341c083f304da10ec0c785850dde02b458a8942831f039c4a3894b0d6e253402589510c6a3f542de818f0ddd09b622b87fd211e1104004839c81cf078c07340f591920e143348b2281cf252c073893d056e099c1f482010d3e0d640438b8321ba2f041dc8a4d09323b7a073c94310aa0adc4a8802d04ce24fc4a68ed51296039c53885550aa6252468384770fb22c6431985511fb20d1c025826d01ea250455b845914fe150c0c986ed194d03d6296844914660aac2e7851f10561db40438faf08ca1264169850717a2) (ReplayFast.packedGroup 6 0x344b889b70056277a006c04b0003006c547800d10fe00020c8c191084d08b60bf83dd085106e613f8426803700340dc8001801a21ec0008015045a00343a7801b14ca258415e8dee845b003471d80008037006c00042258a5a123210ac3db146107ee78c894a83f31dac2e041e59ebe03da0efc943219625220e6c2730951019638383f50ade283c6f088310776170464284bc8003003443d802d001a01943b383f50002102c60a4001839a003403287670abe2c341fa800104063aec60a4001801a1d9c1fa8c15039a00b400687670abe2c340328ebb03be1ca474b83a7066a00020efc0010a620ea20e6c00d0373157c1d2419d995e1fac377419b8afa41f43aa8e4880370d6c0f286a30ea9005e00d8017003235a442a418f860a01245fc8d91019a0ce20c3c1730141050614b8dd106fa00ee01d814082db0c1c0d58a9f03ba356a08dca0f0b81035e29e811b11a6211c06b8dd282cb0afc469416181be0b5a049c0931a9d050619786bc827b26bc66685f103ce059a037ce51154e0594037413783ce17c2082c8c31a22412c68540f1932e2adc4c340df857e037a075c3bd18d103a60f38d0a81c7344450540d786fa024a060c015060a0c1c16e890481672a7c0874007800e10cc0a5403586562332006c0350abe00340fd86fd0282430c0fc835b0e9a3d945af806d0cd604dc0998a2b010e2d7c77885310a2208b42e68be705da063a006c00d218e00b44e5800d17f6431c2314057928615bc414404980520c5c7ce400d8abe00d4006852d010e0124224851f1fba015c1c288e1075e01b46c98507032e198c07480f11c79015e006852d0abe0124224851f1466009c04380350546332c0608adf026e066c664836300ae0a0c1098281041a0a3c66d823a80af00b414489cb097e15bc77b404980ae08ac01682130ade0a0c0718057045601241094057806a021c016800d0abe0a2402b80b301ae254c4be834d13a226e4261896906d21c2c377819d0b6e120a06bc52d17ee15bc26f856f03da1cbc33885f10bd6378423c80d68167015c1448035010e00b400680b3044a254c4be89d11372130c4b4870b159636540ce408b820a243202bc00d0a5a157c01a80570116254c1a689d1137205b44e5408b8512021c016855f0e0e15bc807856f0e0e14b477b81ed053a216c28f867115b211e42f540578512021c016855f001a14b401a80b30116254c4e889cb00ae0582045c7070ade403c0458ef681670c1416a8bf8811707b456f82a30c0a08dc04583e5059500360068283042608ac016856f0166038e474823a81af0eec45f40b38456012601680870ade1c1c42d900f0cb50036006802d010e0a2405980e301660124298800d006a254c4be834d13a2130c4b4836905b202bc06b40e397ee04f42b784630ce2137c32786291a222b62059c0490a620a24043800d0abe00d40718bf90166254c4e5864f1992353423584b71b15038e043832b03be06e417d8d931e662f8447085c5042902ce016856f0e0e14c404381111bc2216c82583bb0ce217c45ba82fb1726138427680eb0b3901260438189051200b4006803501c601244a9888512fa0d344e8898f1242130c4b480e102aa0da4385889105b202cc37740e3805a00d412682330c9e0a32059c4310b92160414b83bd1f1d0126006855f17ee118c09e864f199219c4314862b1a22094463b85f109be1cb40d7400d806a0124016808705120034112895312fa26e4261896906d21c2c62186ef1276169c19581df1386233417f80cd00dd00361448087005a157c0598231039a038c0c38d8b10de263c4dc800d0ce216c214ec56f0e0e3bdc2818de0851b102c4e54049806a01240168087051208944a9888512fa0d344e8898f13722484261896902d203843b58acd06d21c2c5658e1d0dde1a2c2da85ef07e6160427b82970d7d08965fb813d173a15bc338844f15b2137a09ecbf710b61cc44b683c112b1012609e8035068e00b40438289046207341b38d8b073e21bc24e800d0ce2216c02441cd84622e0c5a783bb048237844c789b90df2270a024c86112fa0d344e8899f137224844e180e10ed6169c80187f5009106be0468de10e0e2a5c4ca419989fa254a09ec035005a0006000894a82570c2c01440019396265c383856f10b6379c5ce88311362261c26d8451153e000448c40b3805a021c14489cb1bc21c1c2b78de7077602cc0884049811a04f4024812b12f905b60b6819d1f4e10e461640d7866e10e406b4187805a05e638382890ade0a320b0c51f0872067202bcccb00ae04dc06040579b32021a024c707027a37840468a95025625b201ac0491506159c2c1803500d2015c1a281cc80af01245418567006a01a405e8583073614c401683450a3e33dc7188f0308d100d60248057006901c618f8bb480af2a0c2b383ad0e9a07341ad84c1184a16342d0857d0afe1d546b58eea806b01245418567006a11142968071010e147c547865505c62b7c0f6819b11ed00d654780491506160c24e839b06ce00d41648161005a015c4b8896b12fa24344bb8955107625b46d88d251bce2e745a284510001015e4268179020a038402b41059222242c1a4892080af061c4dc8969131e267c38583bf077a14f403e8545168a1f043ec8199080a0a7414f871b035e0884082817b00ae0d520ccc53d07f2)) (q (ReplayFast.packedGroup 6 0x113c09b400380020034053898d136e006c35786e1066a174c25e89391dc6073c24f897b01a206b484583c7037a356c2a286370f9a000c0ee41cf80020fd44ce814f801a15bc6f084530da5029e00d833508ce053c09d80a71d4e25c4436801b066a264c0b6c00d0ade28d46ce871714c60cec07940a78406029a0a7c001014e267442d86710e81029e233801b0d5e0cd425e80a7027624bc006895d10da367451a86e108ce26c40b687150aa610ac40784f90d720fbc2ba8733029e379c4c9416d90da18cc31d83f30856203c27c8c2b0a7a04fc61f8434827700346ce8a350dc2278431a841716f6154c23b842b08ae1f7c40787fd09f22de464e86bf03560a82053c001001a006c37083350ba626dc49c80a721160f1c2a287cd02d9029e000800d136e006c19a89391dc61abc25e852d0276418c62b8ca30dda16ac2d48439165602bc091851f0aa2382c11c838b014e1fa425087b1029904ee00680011102119c31b863901da0ce4376800b0b7e10bc1bb40a9800204ec4bd4023801a283c5489020803700b419a80230152073c4d98b33003502a601189f50152008c19a81cf03fe00346018a3510f225dc5e486c1078e18fc1e1842b0b0215cc39784d9047d07fe5998232839f02a419a802f0046398417541a793320476006856f10b62a445078831050d02a60548022822f15bc32e40a98002273c59989c8804700040068335004626dc4dc811701523a9c38b40b580a6069c14c8c3d05be101416081731c1e02d2054c001001a26cc4db85d30e2a15441ad80a8822f00044d989b700561a1c319802f086a2572054c98304ee264a011c001001a0cd401189d7110a24ec0d58a351806368423b84570fbe1ff405489df1ade1c542e18b79185e1bb42a8843900722cac086c921015e439a054c00d0002275c49d8c03110a368451a8457035602a44be837f04aa2c2416b85bf01be10ec296898e815300044eb893b1396274434386330c52123c44280a9070a263a054c00d1b42300c51a84b50f6e115c01781ab02f6037c59582d70e260532011c335004602a400685d30e2a15444ef8009124e24d42e9835b125209dc1444009801a1c542aa8b7b0aa6300c22b87fd08ee1f7c3e789df001102a60008023066a220449c8ee320c6170c37689c90b5616a421c8b2b1946048c08b810d12f605a422b87fd16f2119c5e780a8821b000449c83f5021a029a08bc00d000212b42508376821b000449c823906e223b40e7896703a23e7c04340a98002273c2e982250735029e000800d0246220423b83f30fb21fb42c2838b014e3f241ab873104e20882011c33503fe008c006863f0c82174c0178a35002e11dc21583f30fbe1eec3d880a906fe1b041e383c30b0215cc39784d5022e222c0b98891021a153a08bc00d15d214cc2a740a9801a190431f8a3508ae1ff423b87df0f9e00244934023800207fc19a888112723b8c4bd813b068e045c01180a8822f003402a84af096212942df8d690b5616a40a6854d0f6a029c2cb4023800225ec49c8239098e008c0e789c9077607447cf8eee8153000400683c711020ce41a1837d16122ba416b85bf0152045c08e82bf08ca0ffc2a5842f078615cc3d143438002220439c4339800222041b18338854b00343208a350c7e11dc3ef84570ffa1f3c00441ff801a0fd431983350ba6005c1cf8a350c8218fc23b84570f9e1f7c3fe8009126a0e141d2400983563ddc15281ff03ba002400185ab17da0d0a1d2c5d3125209dc495439f8002273c31985d3070a0e6e4c6827713390e163b785fd06b6142c64a8e0a86ef128c2a342258bfa142c1124363824a049c16f4339887e156a0dcc18303710cd6000800d12a6251c4a883390c6a105c38b812706c60cd40164265800200344a886350e2e0004006803d127a34944a8837707ea07cc093863510aa1e0435f820304ca250219ac001001a21544a8845f0aa624f401e893f1eea422c1e3842b06690d8e4a98339128e248c000895110aa00b41a2c00d082e18d438b81270dc2117c2a9834507120fcc84583c70a790d16123829b0b861afc103846f19e90ce64a683391666252a19cc001001a0ce44a9894712a20d1438a8717005a00040938951127e3dd442a8553085600344a1856f152203ca1a2c00112a20ce4319802b005a25344a985d306c61a1c28585fd08290ce64a68e6112a60004006894d12a2174c19c87150aa20d6c1a24365824e16f47b982470ba90d8e4a0827712850d6e2fe852d04f63bd40208693072e2df41aac2ad001d0ce6000894d0ede25442e9863300561a1c19c83459282250c0168277801a378442d8a0f1b6209dc14343398a1617f436e4337801a2b5a19ac00d0b020fbc5298c9c865f2cac24880a70aea153a187c5890d4d0c2e3ad8823009501ee006807b150a00ea183c00d0a710bae01e896285c7003437742dd801a3002165c00d1f11032600680c8853b003454f850f18063dbc017856f146a37841f9877b02961614219852a851b00341c38b9f0e31032e006850f01b2300c3778a9f141e0b04301877b0a4e23ac3a881ab061e032a128c001002a0af4035895c82ef1adc4dd40b98ede164c15a8b7f0c662264338868d02ee02e2126c015012a1adc11bc02f12c108661958203043106e61c981b8846700ac5e48974809700044e4401b8002) (q (ReplayFast.packedGroup 6 0x16f400a86ef059a3aba076c0090006005400580150eb60b7400082bd12ce208c035401f8006002400a800b0d6e007c0158015001a169c50986ef001a3762048c00d0e2d01160008044803f000402280088017000400689c102ee26f44f089730eb6208c4dd40098002000c00580091bd6007c05c809113a102e600686351c25024600f8081805a003400085a701b221840408f98803f00b400689bd1386278401786e1029e2652004c00b0012000c00f809110c202e44a9897d005a00344ef863f0b4e032c0f98a35008e115c3e780e5133d028e34680a281cb00342d38a9f0dde037c22d8ab915d6076205cc02d001a169c06c82cb1ede032c04a893f010225b2048c003138600b400186af010704744ca401f805a02e44a98091003e0024005802f12d2020c490899f001a169c15a876f03e62a7c514876b11d60c9422c822d131e1a345bf40b98122007c004800b00062184016800d0b4e036405c80810511037674e88e50a1208bc71b835c817302e406bc94111ba250a065c00d0c82421c38b40b3801a029c1bc84d2814f00347c285a701b23dbc3bd85d905cd0246016800b0006270c00f80090d5e02e44c282771329020e3b78807013638da00fc00d001600ac0018b43003e1c544308a131ee61c5c12387e11396003406c894b0102265a00fc0031375002e000800d000627042d389d712a2220400481f305960364005897b003e273c51b8a97156a1cbc0a9816501ad007e000897b12a22204357801f133a00342d380d905962db402b401f8002169c44082bf034a007c0b482d7142616fc09180e480af00342d3810f11d5002e000800d1382169c4eb82cb1102267400589cf146e2b0454b872f02a602ca005c00b0059006e2968b7f1dea1a32005c001133a15bc42d867116fe3bb2004c0570036000c00489c312762184016899f001a06ac54685a7012236846018a350dde0fcc005882f14461a0a004c0010006006c02b88610012020c85288610195020e0068c03137a24c431a8417035636841b185d507e61b84053813a8013000c4308009010600342d380d905961abc60180ed035603742988b63060e032c4b6820f1221032e2d380ca81db0034601892b124e2db459a877b0a7a240c40140dd8356095406e896c810725cc4988083166903a63b7868d0dba1b7c28283548013003443080090b4e0364144886101bb00b4040c00d0b4e1bbc160829c80130fd43578931005a0a9400440578002006c0018deb1faa252402b80811285025600684010ad20fca040c00d12a60364287892319622154040893f16da1dec1c187190aaa00b2040c00d127a036435789230ede02045e7894108b203241138025121102060168de107761dbc1fa81e1054e1702030c1f91bc1015e00083470036000c4a4892312a632c47b78fd510aa37ac4a18061127e3c947848057078202042ea406192460254521843900c21e4a05ac8dd0059018629680b5008242fc2278060812b003406c850f19621abc0d180951282116455c80c903ee1bfa04ac00d0a1e3dbc42a86ef016a24246d480950ef616e41bc8b94816b1dbc7b581e10ad60eec60f4095801a0b1450786030a4216045ce880b0352172200ecf6b04f6078470583db0c9a0acc271400b8b4e29fc7b1800a8037000400680031382169c4eb8ee312722544440906314860b2c06c801b139e0d0451b8abf152e2ad4397842d02a6007406b85c08037003400089c112723b8c52184af0b4e036416589510d5e006c4bd809516da267204ac521105a19141bd82990142082c05a80dd040d006e0008951127227047718a43095e1abc00d888107ea03b4000800d1382169c06c8939148622044ce80951ea626342958614812b00044ce888108ce002c2168061973a00b200dc0011102006c6288738802f14b42fe850b06b60e14705825f04b21b94349817f0319000e0008017136e000c00a8095116e3a9c030800d000226dc45b8ea70d321adc00a85d3005e1c5c4ae8d970292344409e4061801a00044b886b7136626dc497802f12ba1c5c73a8633077601840b540959362005e0068003002a00b404a801701d2278431a8417037a00bc6ce8a350e2e15441b383f3026e22dc4aa81cf124e079c482832b1145052630282bb07da05220e7c1ab1ade315c376868b08722cac57280af21ce243209bc09912e903a60008095000604dc02588b712f603a40e780378002113c34c8015133a34443188523043e15ac5c483bb006e003415e82f8839f1a643a0413780021abc00a89391dc6272445b869912f602a46ad81d11a1617ac0b3846107d6043645d816a812b00340868003002a00bc09b89df012a271445b8976812b1adc04a8960826f18cc01586b70d3210d44b1410d8002000c02289ce80370dcc62140038002003419a801b0006275c4dc89e10c6a25f4017871712d20e1c0868da1026d0436006800113ae00bc4b48d9d110a105c2a889e112fa18d41f9810d026f00f449d410d910a06ac62b8d6f08721bb43458b2b15ca043202ec00d00b9000e001802c804700f44ac4003801a000c00d83350046278409b4023801a006c00181bd066a367451a8993001a15bc4188022837b003431d85530e2904de01786e1029e0a22053c00d07662dec0d58d6f1eee05ec376868b065e14f2001c003051215bc42d85230ce2) (ReplayFast.packedGroup 6 0xcac2778447043a01b40c0835281e3076c16f404384ba00b408186af0ede03c44e1899f008604fc131893b01ea263c22c8a23028606ac4904043933e270c129898f14462adc2b889c3133e263c22c86af04fe010c490893b0287009401c81d51a06177a078c25d005a0d7c0c1810301e20f5c0bf876f0c8e05f40c8814313d1060e016835f04ba040c0c180f19376265c2b780f08307191c346817d0372414c314856b1c16125c13340438ede07240b182b51c6e010c2b081831f260ab2021c1c90cd201b40e18042855b0ad430581c90ede003c1f085051776354213fc76f0355050e0a1843483731a343b7800f04fe0ab40dc8669003d0e161c5813a84a7182412989ca84bb00b41af825d01af254c06b894884bb09741c2838b827a0e1e09188dd026d0e16017837d92be256446e895686ef048c1138de084bb097409d435f81ea040a084c50b02110d763b7860b056a08b412942dd8c162d4a15dc23b04f705a4017820c84bb00bc4b442538c8e03a20bec647035219c421a41638c16191c5a98086820700241e780fb8012084c08180fb001206dc0b483230e7a0a0207dc0fb0ba6002410986af0456047401640fb8012084c081828502d206dc1068283064608ac0f4802d0ade078420c855500ae094a066c1690aa21062051c0a307ce03340be80fb0576058c21a86cd0b39028e34680a3001e18a412e8cf718590976829825c822b142c30b803f022a086c5fa8fcc825308ac01682130ade07a413d81290a5a0dea13dce0b05ba193411486710c5504a6115802d0ade07a40b4827b06f6142c61285a5025204cc82f835e84f709ec1bb80a306b90dde1f380cd02fa03ec2cf816305750d76346800f0a0a16942cd818109d2283213dc50b103e2fac276811483570f4c0c2809b064e41120c6c8dd0469042e0858183113209ea081c009020600ca0bdc3d306b9040e0048213020605ec0b481b7050218d45ca836707a60d420bdc00902d206dc106821302060a0477f823a820700240818161805a174c357811d0455040e00481b7041a07a4081816115ea0a3a0b0c009045608343b781e902c208ec016856f056a0df444c818307262cc20b0c02f02d1040e00481b703d208ac10681690c66190431f802d0ade0ddc0b0837d051e06ac0bd82d706ce040c0c6417b851e06ac0b4828507a606440bd80df036a115a0c8c76f1c160acc1c8819086fb00241be822a82c305a431f86410c6607a414285510e26155422b8385051e06ac0b0817b84f605ec11a427b8ede14b45f5850b02163bd413d8bdb03061a3402083611e950e16115856f06fb164c1bdcab704690dde2d3820d1f5208ea1b9c02f0475077e2ba8c1e801b00340ef419d801a06721a5c00d0695001e006800685a3003416841b5801a28d2000c00103690dc6000903680d70004035409f8002027a088c00d02210d6e00685fa86af00344024355800240921a1c00d0fad0d060068b44867700047a94075801a01d219cc00d211d0046000801081b3003406c432f801a283a194c0011c290c96006907a85f3000451b42f7801a422a175c0010de90b9e00087f6832700340c942dd80020ca2166c00d10610aee0008d2e854f000485242a580023362151c00115750a86000906e853b0004838429180022f02143c0011e7909c60008ec084d70034807425f80023e6a12cc00d1f8909560068f7084a3000417b423f801a329a119c00d1d5d089e0008ee684430004754421f80023b0a0a6c00d0299052e006814a841f0034682420b801a2a42101c00d150907fe006860e83f300346ce41f7801a298a0f0c00d13bd07760068c8283b3003454a41cf801a2a5a0d6c001110106a6006872e834b0004148418d801a152a0bbc00d0a9d05ae006873282d300041354165800225ea0a4c00112a10516000891e828300044e7413d8002270209dc00113ad04de000898c824700044ce411b80020eda087c001076903be000866e81db00044db40e5801a1c5206ec001127102a6000896680af19042f2400980020034001800910da26dc4a389af00ae26cc6ce802d037a28d422b84b508561ef405489711d4e277c43589931ec6037c37782d7033a0e3470e829f028a1c3a054c001015200244db8947005e257471d806a815300240018057015102e604a802c815326bc4d989b91326023e866802c80af002402b86b700062d0c12882e280af0004004899300ae25c44db89b90d5e000c4d7894710da014e0068413179212c4017876519062db483d85810a7a1f8c3f287ef0f72190c02980a10492155c0b98ae50821006e2c988010035015e000800d001226dc4a3802f005a264c4dc856f000626bc397867d0cfe3784006899307ea046a00fc76f01b9002e00686ef145204bc06f4009801a000c004802d002a002c00f80ed10c2015c51a80b9180625dc02389df0f9e18fc22b808f01ca2662047c37f0356290c12a82d70a5a037c21d898880af000c00480150016007c076808f001a00040f9897b139e06b443085a7133a302c0258a9f12ce0fa4054907d114e2e1c1ac8b1b0bb641bc09f845d0282015a054c3e91cd1023e00089cf12f6169c00a89391dc6418c0548d5b19b23a840e8843910460fa4482808f06060a8c07780cd0a3e0d642c3874681db03b4004875b003e000c00a800b1046003400085a71d42)))) (q (q (ReplayFast.packedGroup 6 0x2364cc891b011a15bc3b5820b016901960fb8039010a019421580cd87de16045e38203039901962bc80648177026c01680cd0176254a066c0cd005e25a400080d7864e03468258e2c819b026c01680bb864e06140008003004e14c45e780ff0c02030c05d843d010d02ee0058de71d7d02d616685c0813f00bc01e8968813700045048002812f18f414d8091048e2fb2042c63b09ee03942568c5c80f715d4032cca902d50136000800b00c9001637081bd0f35000603d8001000a002c185821e800b01ec000830b0002052400281450622002c0a0813d015207cc004813b024601345198136800b001403dc09f00160004014c2f9027600360d48269024500160058001000a095c10f40058002002c0a08123000a04f404f808f027500160008005061604ea002c00101520014091800b028204f40f98097009a04da002c001027a03b42d38149057a0b8a000c00b000a0c14000894905e60c4448b8185001a270c3ad8e3b07be2abc04f80851cfe0abc83e90f1061e046a006c001132a00a41fa800d068e00b40fb814e801b0004024894880030004073802912a60034016404d819235cc0264001805200141798311000201ec04f8921133e026c4dc8097131e2c540618ed0813f38ec035407b805a00a486682888003000401789691c762582000c02d000a01ec179802f0002025c1be407b8e56002c03d409b8b4e18d4168407b805e3cb2002c00b000a039c03cc1990059007631e86bb04860242002c07b0012001400e809b1385007600e8005132a15bc0d480050052007403d83470cf219ec395899507ea002c0d7832f0b8100764d1800580f600a401683f5001216cc1a3805d036a06f40fc83d30136267c442842b07e6115c3f887d10766001449d801d1ec633e42cb822300f20f3404f856d0b020a540ea8278813f221455b8a230b020a5401d407980f215c4083849102ed007633886f31c0100160da81f9037a002404d888508ee1f1c22b842b0b6607cc04f8f6301be067400281b1003a0b6c49080a5012e028e58a898e813f056c2b88ab71466263a02ec1b5037a07e433981cf219a1b840d4815310ca10ac1f984770fe216043d883b30f8e0d5c0eb827300ba176c0d886ed0b5a0b5c16d84910e26053203dc02900f621540738953010324f422f802c80f7012401483f500f638ec11b407b805e07e4503895912d207dc33981cf035215e42e0820304e6176c2ef86ed08b20a3401d405d8ce6073c0d48575079601740ea807b195611b42ef4049805e257a014c00b129a00a400b800b133225341798009005a026c4e880870ade0442014c00b129a26f402483111236020404b8989005e258c04d802913a10206005894d137a26cc4e28e3b01022742024c00b129a00bc4b180090092274404dce3b013d012600580491236253401789bd07ea26640ee802d00c219fc42d4049801625340178963030a0cf402489d10eb60f64212842907220aa483e86908093002c00489bd14662624014c0b51331007e2bc83c9183d007623b84570f8e06c45728596803710840364017805e258a007c1cf0281002e005801b001e0074005800f031e006a007c01b0016398407b800f1ebe0844106400f8016006c730876f060a06145f280170a62026c5e781010c0202ec349800f00da14141598d230b4a016c5aa401d84021a1c019401b8016006c35b81e3003a04ac019401d9096006e00d820d00160074104830905060c34147803300160c143b782b5045a08340b4868d005e08ec1e981030c96007a00ec01b041a002c00e82b1051e00a40b18032807f0b740434029803600cc00d800b041a0074158828f021214c40b483230506084c017823b025203347c880a2803b002c182801d01ae00a45e7876f030a2f94298809b0c02040400780bb0a0a42743348f4a805303d400ec18501ae006c00583050a6200745e781570066180408080e90176226200ec01d0065006e005830500520794024817d001600a402481e501e2250c4848953029225244a38fd50a1e3df4134800b0d5e252c00d894108b2032406d8b6e805303c44a989431292002c35780d102fe00a45fc8315022a00fc4a0845901922adc2bb832503e90456005817f00520c545fc80d101e2254c0a4894312921abc4a38109128211640648ab70aee143c0fa41098a62042430b821b0ac204520bfc0f11286254c13480f11292250c55b8941129600763b7801c81e3002c18882f30256035c48b800b05e604ac06b830501e205f61ae81fa82070f4c3c540f180160c44179812b01ae24542d38311028a0c143b782f3056a08b400082d107a62464319868d003d035e3b782b5167a201c0c283db0a0a14c484e85a500b63a72053c0a701430de42aa8bd480fb11640a1400b80161adc025824d0015010e6f083bb056d002e081800b0be60652005c02d0206002c0f48213045603d40c6400b805a040c021835f070a035c2d986af0142270c442897d133e263c1bf8459083202442a9855514462adc2b880f10a8a160403e842b1066102400540f195d610243c140a18d5e020c09f85b30d5e0dfc209809102fa154c2aa8c8f1a660c9420087f9101a0fcc02984fb04920284078897e82fb0dfc0da841303c2093c1e383250802154c3dc818707e504fe4b9896d11ba25aa01fc6090a1614ec084881f007e) (ReplayFast.packedGroup 6 0x34c422403780020c7403383a302623ff47f7401d801625644af802d219a0df407a8962801b19cc00e400b8016003409d83770059003600689b90016270c2d380cb12d225f47e38a711ee6267c442802d008e288c2aa883305c60d0409783f300370b142c2400d801600344d78ee9039e3ba4436895d12e2004c00d8ed2805f073c538801300372c64263801789621e0a006c00b001a21c44af89731e2a0dbc1ff80910026015c0ff83fc801b218400d800c80270f0412a400d8016169c28780cb10c23dbc05c89548017000400580ed027a169c091813b015200b41c5856f1bc2216c29682e300960be41f1834b0aa2042a005c00d12ba00b400089b9135e264c46e89830a5a15bc18e8bf110da06a4005867113623f9c44c876f116a348c705810a801b005c00689c3005a2654438845f02390036000802f139600b400689d10c6a2a340098090801b000418e8bf1133e1dbc45a877f113224843b58a23006e08b4006403780021dfc49086af133e0ad4159893b1c16042c03e898e805f005c430801b816600b200bc37112be25644b485a70a1e3df400083f50efe242c030802c802b000445a876f063a08b4319802b001b1a34371400b88be002c1b78a7116320f041fe83ff0aaa154c263842b03fd002e000800b016625c41f189b2801700044b983e31379002616480018016000400685d3001205a4106828305020054158828f006e0304109802f0091005600480150426005c00d803780120aea00bc00100120a0c0058281041a01240b4401580121cac00a802f002e002c178800d0002065482580871f3e08c444185c7169e0174317402f801200342fc8ab1005e08ec0f389d916ca0c0c061822b1bce00b2017c00904f5005e0048032802b1cac07d4009801a0004004801512a6005c4a182690571005e0048017124600bc01b8943001200544a9803d005900de004801512a6002c4a68001127e05244148f1d1e121cb473a402f8012252a00bc009002a003419a8943001200544a9800d1cee19c41964009802e012c00b8001025600240068027024600bc09d81650d3200dc82585f0805f00bc016885b1bc219c41dd86f3009500be0008165001a002c054827110e62c7200bc00d002e0dfc000812b0012014c017801b012218cc4e580870462353482681a100bb0a4424c402f80a600040958009001a009c00b837f005e02444b48633020a2582029c02d00a600b400685d30016069a029c01706fe000409584190aaa07e41278337009b0bdc0024017800204ac01789550002002400d802d12fa05e400b403d810e15bc1354017800225d2006c00d002e002c140816900020a0c073803d0036012620d81b6807b003400b816906e6039a011c5530aaa0fcc3638022802f00f4000800d01ce04ac004802d0016006c00b813d028202a40918369057a0b6402582e30042120c74f80eb033e173c21c8449026e0cec58a84731446029406a8750802f003400080e70256002400d803d002e012400680e706fe00040958009005a06f420c8555005e02440fc824f12b200d422b8f6301be40b416b819d015e067c0528075162a255a00bc00d0002039c09580090036005a01ec001001a039c095800902ca00bc4aa801b800201ac1f480870ebe2e0c798869f052204b424c801a801b0034109800b050207a4339832d0455003600689c300020d3400589d1110a25f44a9813b06fe10640fc81e10c7600d44cf803d051a200c1b182c1053e0a5c1a7403d800225f44a9800b13a20d34442813b06fe10640fc81e10c7600d47b1800908ae037c81682d7033a02bc0cf80a500ea028a01ac78910d60484215400d801600d417c800c806b002c03c8001025600d401e837f009a07e420981e1049e12c402989951b4a05b40fe405386fe0cdc17b8673012a02142ea829f10050136000812b001216cc005804c807b002c0008035097a04ac00485b312e625dc02e802c806b000409580090b66002c0f98a33007a0dfc20981e1066e093c25886c107760f0c01a804d03f2014c0428985132a36c42c088b30f860a342498b62810b02542ea828d0dda0afc2ed80d911a5014e33983ef0f12245c0b8842a809b0dfc12789bd00a6266201ac035010d00f60008003827e00b2000c04d0132002c001804d060a000401e80d105e100f60008169009a083401e8372809b00040268e3b006502061ef8c84800700040198e3b0005008e3e8823e8007000401180fb009a00cc1e98003032a30fc2f18087046238d2026c00104560004109800b0502023c0f4402380020aea001c3d30de5000600180990001005e00580168007002c00181410276048c0fb8149009a00b2001c0010006008c4a9809f05e5008e0018023010a0794005894d10aa000406b8080810b00045048001007a24f4005894d10aa251c22f8265082d008e00183f505e6008c016820b005e053a011c001005e008a03dc3c903bd000e005807b13a2254c4cf80bb124207e404d893b110a000400183f5004e263c042802d01c206d43b5842b0f7616040ba829515022fb405882cf075610c4171407b8176026c0008003001601ec42a894d12862424491813500cb025c01c8065023e1064090812500fd01ee0008003004e00b404d80bb001612f41fa81b5109a023407081bd03f210ac0268911125625fc01c807b0199)) (q (ReplayFast.packedGroup 6 0x4c02d816700160fd401685d3063a02ac75c80af017a213404281bd00c60394048855506ce0ba40cf81cb04720e2422f8096814b002c051c001063a1dfc034409f817e358204bc98f12760cfc490407992fa27447e389b880df01bc00040719666002a02dcbbf0001004e00580270026016c0388009001601e434c811901220d9c049ce7300021a6404384d715b2033c2308eb080f3016c01684690002002c009805b04b21544016808703da14b40d285d300f202441b384d7010a024c2f585f108c23adc23e88630a3d024e3388c3f0d72056468c4079801600b4009805b010e07b42e9863300f221340318085834e274203cc00106420bec7f182fe80e32d5c119405b80b60004005831d00d3110c043405b8026016c00540639b9e18d422f89b880b70004199821508c22d6c53080271d1e38c41b383a1013a0c6c11940579a820242028d0150001007e0008e0b00d201b2009c00b003e14b40098041044a0e5c28a852d0a1617f404381ed03d60564479859d15f62dd200fc00103ce0c7c0a840138002009c2fe8219017a0c8405588c4801f018c000400b803e04f402b833b026e004c0a28123001600b400781410616059458a80c5018e012c511805b0326014202dc14500fe016c46d80dc80a304f4076805111d5015e00f80130246002c00780a9028a0c2c0b2802d02aa00b409e81411446015c224804b00b7000401082e480af000409e80ed0b4e0d0417182c500a201c406e4051827a03b42d381ad053e014429382a115722bac061815b03a214f418183bb0f66360c1d8809280a3116c30183d120fd00d603880008027007c09e8123002604dc58a80c3005e000409e82a3064220f2009c0010a76002c00f813d006a004c71884d7033e08841528439042d00d6000818506661d6c1ef827d155d007e0008009001e015c02d80510b6600b44468097037a21340428d0700fe007c2aa803508ae25cc48b89850a9224c43e281b30072062c573401f801e016c02880e5083218cc1b3801e806b341c426802d0aaa0fcc21584570f761e9404f8b1906de00d407580a300f214f451182888147243c48389111cea30e43038ab6813f0024486896b124e25b401c876b02ea02da042c00112ae242c4af895908b2021c0df808503de249404dc8db0b99025e0008051111a003c02b805b005a26f44b18977123626241b78079133211645118143126a01fe042808680b700040288057089214b403f851f05ca02fc526805b12c101fe00085511c16317c5ee405b800214b4224851f05ca02fc3198a4d1f010146028802d001e015c12c85550aa61544430807d00b601fc68383f3013e025c016809b12e2264c1b78079144603ac29e409b8c6a3f1c2668fad115e25b203fc00110c2257c4ae89551216255c6e785a7099a2a3430c80910196067c1b383f311f20bbc29e8925015e05bc03f405b801e002c4d989bd12c6016c2d382c305c501f60008531017a135c28f822108990146007805704b21544043818908ce002c01685550aa62184028805b00fa341c2158085012e026c04fcff5135d026e144880f0ed6288c0ad84f90d7a32747524097921a3f1c48a408580020c7c16a407d801221844af895d12aa373c2d384cd151a032c19c839c80b700b412c85550aa6218439589b3137a258c4bb85a70196011c1f9883313320b8c51182c5025e1612028c001010e38c426b80fd00d21eb419088d9032e0d9c07782d31f5e08ca01bc00100261d6c535803700a2211202bc05b001e002c000875b063a0f7c535888d006e09f4422842308960d9c02880910c66015a02dc00b001e00043ad831d07be208c13e842306ce08ca028c55d0a0e14b45e9859a809f258c5388976803f00047fe808703de4232009c001089202f429a851f010e0b9402d8da6801f002c35b804b0016004c028807d00161adc007801f0b661abc0168085109a25d45388b190aa615544998919009e261a042c95f121625644ab8925004b1164511802480fb03d400f40518002223400f402f911a0002012c76b0285007e00586b7001e00760158f82802700040cd87570555003e425800b803a004c09e813b044e003c009813b003a089c054800b00021abc09d813d109e03746b981d9009600845918123026e0cec00f888d004a0512009c001003a002c0168013005e270c442896912fa27441b78a71037a155468380eb111a0fcc49080790a7a288c4cf402f802600b4017887112be117c4de402f802600b400e800b0b66014403e83c1039e21e4017407d90b2258c0e781bd0c1a0f0c04a405192aa217422f8976802700b400e800b002625a44be8001110a1abc2d9884f127629c42a985551632223407a8921131e013e01c8783053209241034013805a0074009895f12e60d244ca4013809e00b402889610782004c58c8a711a6601ec6b984c70962408a028c04f003a25d2027c00b0c8e1abc01685b3164634cc03e83c7064a14844168085005e2c6402780510c8502163238b2306f901f6016801d027d01e61df8baa805f0f04017407583ba1bfa00ec01d0016014c025401d801600744e5805380020c745f88067108900760168053003a002c000831d17e221140338ec9035227142b788aa80cf0004225865105c901761b3809080af00040e385cf038a07ba029c00b0093000418e8bf10cd2) (q (ReplayFast.packedGroup 6 0x2c02d817b11b2025a052c2e712f9026604280cb1361022e1ea822f01310186035800a8087265408e89c2802b004c005834712fa24344b8896d12e634cc165806080270054009800b005a022c09d80430245028e34c84348117005403583e905fa022c1ac875f0061004e0178012809b0f1c02640019ffa0002050cc6d0001027e45a8000813b317c00040999b120002004c009058d025e74980008127002405b408ba0ca0002044d01700010216004838881073b2c00040819a8e000203ec9e3000101ee6a5800080f32fc4000407794a20002039c31d000101c605f800080df00240d9405d85de000202dc38f0001015e1708000806f06fc000401f838a000200dc3310001005619080008027005402b8001001602f42988e3109ae236412d83671a8e382c28f8cf7098a18bc00940158016000471884d704b60e6400f401380560242008c09710f1002e000801100160704017800100ae002c0088015060a02f471884d7118a06ec04e8329021e390c16981310a6201f483e903c8023000400a800b060a004c58580110eb6212c04c803703de34fc0f8828b1691004600080150026002c02d83df00360c143ad8e3b04fa004402e8422802b0004005806f0026225c18280bd11120004005806f0026225c71884d7065201f4000800b00de004c44b84d71c62096c0878133065202f400a81a5060a14d457e851f090a1692037c0010026002c182805b00822fc4037884500e201a4000801500160c140f78dc880e300042ae852d004e141c1b0808717b606fc7a78e9280df004c005805b001e00541828069003640cc18c837480b7004c005830500b62f3c02fc001030a234202dc26f000101667c28b2f0142154c215405783a6000200ac00b00b20c1400a8057000217fc0f38d7d1ca1016605180148037037418c8144802b005400583050036015e44b8001017a135c7188531111a2314110825b0652065c036807d0302142c17d859d15da2d7200dc001002a002c00d8165062e074c0a2401b8002002c00a81d300ae006c427802d10c2022c18b8955014e25c202bc0f912f9006e48b831712e500560058305002a01140a283190036037200ec68d11321b8a00dc001056a1dbc11688b50112012c346864b0dc50056022801500ae002c007802d0d5e012400e801b0105015e00a80450082013e000804f1c16157474a81bb010d013e000876f17d6021c5ed8361198a3a646b040458efe000200ec92f0632245200dc37d10c2029a00ac00b005a00544cf8001138601cc4dc88b5060a0f8c5f8852d131e2c6c15a86711d3a22644e54015800201cc15a8015116a1dbc0488367144e20241dd8bc71bc219c4203899680270004189800a801f24ec18c89208017004c00780a90016002439581ad0ba604640278137024601140a084cf003a006c0b2805701ba0a1c73a829f16720db41b5840309ee12d402c87bd106a1a1403b8275095205ca02bc00103ce394455383f101863904293844f0be1006e040801a803b00240008119024601140a084cf0e56174c1dd84531ca2006c0b2801d050d013e004800102321cac2e9839501ba01140a0801b02ca0a1c14f8b390ce2013c1fe83670126012a027c4d1077e00761de877280270004016800f0276048c1bb8a591bc1003e027809106ce004c00e800f00162d5c000888d0d3239cc04381bf03da369c0678be90a323f2c181404f8012002c08c8013803a00b400984688047017c00040138002003c009809106ce008c05e814680470074009805b0016003c0278fc3005a2134011845f1d35013e00085f9038a419c05f80568027000402d800f001618cc68e802d003a223442680130e26092c027825f1e7e007422f8955124a0bdc14f8ceb000b0f1c00240138002004c02d800f001618cc68e888d109a00b400e85d317aa12c42aa80850046022c31e845f08ae24ec4c7897d0f9a00e414f80eb1875016e000800f001617cc0288b1300da02fc02d800101220d9c0a3405b8002002c00786332122316a00ec01d0c66003c048836700024244749401b80021d6c00d401d80160264007805b00260074426802d00de272c4b0845f138901be0008063089601bc705851d1e1d01be000844b198a3584000844b198a02fc28d808700da06fc13082e9083e107463d406385ca000202dc00106662252011c013109a25a44b18957124a242c0328958803b0004007800b162633142f98051013e01b200dc31d07be2c2c2068ba6801f006c007823316ae0004009800f003608cc1b38e8f063a308c011400f801e006c00e400f8026003c00d802b01220d9c011c00109ae008a007c00b0bfe003a011c001063a3a4c6b0819f015e261c48c833f1265006e011800b0d32006c009803502ce17ac09c88ac8047006c02d802300f225a2011c013003600b400585d30046025c22f806f00c62492037c00b0026016c0374023931209dc4cc401b80b61adc016801300e222144b4897d1372263c4cf8a7106de2c643208341003616a421d845119e2150421b401b8aaa154c1f9801b004501c602d86b7002600b403886af0016174c05580a500f6045c76d40a580f615442a9807d0116213408e896d132624ac1e0836f014902ae4ab827712b102960ec8f750eb1016e00588b700b5025e5238c4e80c7002442c834512b9016e0008009014a) (ReplayFast.packedGroup 6 0x48011001600040018027001a021c1768088800300040088005000e000c34c8e730476003c141836f006a0a3c01780870412033c5ba83bb002d003e71d8007800a000411d800704260a0c1e0836f006a0a3c001802f002e0822003c035000e2f3c008807300be01a2003c011004e000e003800307d2003a001c011000e000c007c011000a0004007823b000e06dc45b8014801b0bd40084007800200b4006800f000200b4109822b03ee000411582131bc2003c0008005000e08ec10981b70c6a01642f04011801600040f48013046a00440438035006e08ac147802f03de116404d8208802f00040078bcd0505004e0008011089214b4019809d0026018a008c00b000a003c00081b704a218d4019801100aa08ea008c005001e000400880159f8e0a0a008c001006638ec0084013949a382c038851e80230004019800b0002014c128400f80160004140400b80020f3c000821302c200041e7800100660004005802d001b084c01e822a8017000400582930505002e000802d042608ac2b7800b000207a402280410456013c1bd400b80020ad400d876f013e08b403c801d006500260008032800f00041424005800205a2001c69902190006000800b00d60004004800b008e019c04040018002005400080290002012c0168001001204f409d802116460e1a000c003060a0024009800b0002028401288968003000c18280090026002c0008003005a00140048013001601dc00780110815000644b801f000201ec1b3844b17320242002c0030012004c00580170092225a001c00d005a001c0098009000621342d980270032008c4ba8061000a248449d89d1131e0a7c55681bd041e00e4102818b08ae1f140374005800a271200cc0270026002c2f9801716260144040806d00e201740cf8019124224ec4c78e4703a237f42f6869316ca280200cc6af0ba60212006c007139600240018027001628241fa802d000e004c4268347003202340098919001a265a012c05b00e6025c55980370061006600585f31626014403e806c801b24cc0328986800b004c42680610009001e02b8002800b083c0264003800a272c0018005132e3b241964005800600240098019000a25f444289c31242267c4e8802d14461dac1078061037a1c6c1f9842b08ae14f40ad81d71ec600ec2cb80c51629001600480190006004c0128005122e2654003802c800b000c0048019004a004c192884d005a0184015800d000900ae009891b000e2662012c97312da023c4bb4003804a000c4e540258016002400b800300561abc00980f512ea24644dd83251266261c4cb803908b2032403a4017803e182c01f85d10cd201c404140038012191c0b1802b0d5e16cc0098b23109a000c01680610086009469983c7064a13743d3807f011624ac4bf80390286024c04a8bc707ee024420c80b1002d025604c83250bae1cb42548ae307f602542a98418813306a40b585d707f212a2045c00b068e216c6f08de70ade19c40628ccf029501fe009891111ba243a001c00312f900ae02480088033002c03b80118016022c02d8013012e01cc1e98e630eda345c18040098012012c02b800900960024008802900160064008803502be004c020800901ba04f40a080a902ca0a8461c844f067613cc296848a80330fa433886f2802b015c02540118012012c00486b7005a04ec005803d0245002600580110012005403580a30d32021c1aa8a1f1c5628b200ac019002301fc053802d013200ac00a80090ba603941198555002225d41c089cb009a069a03fc01300fd026600480578016004c043823103da110c1208f9f00ae2d3a00ac0150d5e00242e9802d1396021608e899680c315540554015801600243438013002a0104030808701c62b62030c6870a5a021c1cb840e802b2ccc004c015001601ac0058015001201560488367008f0fa41a84009806a004c054889710c201540168009122a24bc4d789711366264c752820f037a1dac5118ceb2042115c0eb81d50f8a01bc11e4009806a00540548013112e218402a800b005a1cac02083470c6a0a7432089bd12ee169c023883313320fa451182e3025e018400480ad010e149c5c1844f1d1a0d84040406199f2068c639868280ab005400cc6b700c100560428015168600ac04c89b100aa039404885bd0aaa0e0400c89cb015e26ea04cc08507ea00545a1802b00160d1c04888610686154c2aa8098810b00545a1802b01ca02444308365136101564b88861168600ac005834701ca02440658f73024e021200ac02d0026005417580350152225c0528861054e1dac003893b1372270c81389d1053e32c456e81bd02b633ac21540078ed6002c1a381af1bce15bc5ce820b07860314079800702961f8c24880550aa60d6a055c3830831005600580a9006a00b43578013112e010c00a8861008202d407284190c66092c1b38383016602ac7058229034102ce0098025016602bc25784ab1e7102d600580a9006a00b43578013112e010c00a8861008215442a980b30a5a142c04380ab0462192c44c80812146044c36885a48167009419280951eea264c46e8982816309141248a8a804b004c49d8921133e00944c740af878e0c1a055c52d0a16021c46a868d02ba09b2054c035014f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h53 h58 h59 h64 h91 h105 h106 h112 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z974 u52 52) u148 148),(R (R Z1611 u64 64) u160 160),Z2681⟩,⟨⟨(R u71 Z302 71),Z3935,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),Z1834,(R Z2829 u53 53)⟩,⟨⟨Z579,Z4012,Z579,Z579⟩,(R (R u91 Z1373 91) u123 123),(R u112 Z2042 112),(R u57 Z3106 57)⟩,⟨⟨(R u112 Z778 112),(R Z4104 u109 109),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1496,(R (R Z2434 u107 107) u109 109),Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3757,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1027 u5 5) u53 53),Z1634,Z2697⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3954,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1184,(R u6 Z1912 6),Z2847⟩,⟨⟨(R u6 Z648 6),Z4031,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1404 91),Z2188,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z847,(R Z4133 u109 109),Z847,Z847⟩,Z1518,(R u112 Z2485 112),Z3390⟩⟩,⟨⟨⟨Z188,Z3897,Z188,Z188⟩,(R u6 Z1069 6),(R Z1715 u42 42),Z2771⟩,⟨⟨(R Z468 u73 73),Z3974,(R Z468 u73 73),(R Z468 u73 73)⟩,(R u57 Z1226 57),(R u70 Z1947 70),Z2887⟩,⟨⟨(R u7 Z688 7),Z4051,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,Z2278,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z882,Z4156,Z882,Z882⟩,Z1538,(R (R Z2566 u58 58) u178 178),Z3488⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3915,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,Z1778,Z2794⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3992,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1306,(R u71 Z1991 71),Z2908⟩,⟨⟨(R u71 Z726 71),(R Z4085 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R u112 (R u106 Z2368 106) 112),Z3303⟩,⟨Z928,Z1569,Z2626,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,Z979,Z1616,Z2685⟩,⟨⟨(R u71 Z310 71),Z3939,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),Z1849,Z2834⟩,⟨⟨Z596,Z4016,Z596,Z596⟩,Z1387,(R u112 Z2051 112),(R u57 Z3118 57)⟩,⟨⟨Z792,Z4109,Z792,Z792⟩,Z1502,(R u112 Z2466 112),Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3811,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1039,Z1638,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z376 1),(R Z3960 u107 107),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1194,(R u6 Z1920 6),Z2856⟩,⟨⟨(R u70 Z661 70),Z4036,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1408 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨⟨Z858,(R Z4137 u109 109),Z858,Z858⟩,Z1523,(R u57 Z2496 57),Z3422⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3901,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1076 6),(R u106 Z1733 106),Z2781⟩,⟨⟨(R Z495 u27 27),Z3978,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1269,Z1952,Z2891⟩,⟨⟨(R u7 Z697 7),Z4057,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,(R (R Z2298 u41 41) u173 173),Z3291⟩,⟨⟨Z892,(R Z4160 u53 53),Z892,Z892⟩,Z1550,(R (R Z2588 u113 113) u122 122),Z3498⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3921 u109 109),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),Z1800,Z2801⟩,⟨⟨Z556,(R Z3998 u109 109),Z556,Z556⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1999 71),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z732 71),Z4089,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1482,(R u106 Z2374 106),(R u112 Z3307 112)⟩,⟨(R u91 Z935 91),(R u91 Z1573 91),(R (R Z2641 u113 113) u123 123),Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3696,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z992,Z1622,Z2689⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,(R (R Z1875 u5 5) u53 53),Z2838⟩,⟨⟨Z609,(R Z4022 u107 107),Z609,Z609⟩,Z1391,(R u106 (R u105 Z2145 105) 106),Z3167⟩,⟨⟨(R u1 Z802 1),(R (R Z4123 u107 107) u109 109),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,(R u112 Z2470 112),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1048,(R u1 Z1650 1),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z424,Z3966,Z424,Z424⟩,Z1202,(R u6 Z1925 6),Z2862⟩,⟨⟨(R u70 Z670 70),Z4042,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,(R u112 (R u106 Z2262 106) 112),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z868,(R Z4148 u53 53),Z868,Z868⟩,Z1529,(R Z2511 u53 53),Z3441⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3905,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1091 70),Z1748,Z2785⟩,⟨⟨Z527,Z3982,Z527,Z527⟩,Z1280,(R u7 Z1968 7),Z2896⟩,⟨⟨(R u7 Z704 7),Z4061,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u157 157),Z2329,Z3295⟩,⟨⟨Z898,Z4164,Z898,Z898⟩,(R Z1560 u27 27),(R Z2593 u122 122),Z3517⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3927,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1126 7),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2806⟩,⟨⟨Z564,Z4004,Z564,Z564⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z3052⟩,⟨⟨Z751,Z4095,Z751,Z751⟩,Z1486,Z2395,Z3312⟩,⟨Z947,(R u91 Z1579 91),(R (R Z2646 u113 113) u123 123),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3746,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1001,Z1627,Z2693⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3948,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1174,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2843⟩,⟨⟨(R u6 Z641 6),(R Z4027 u53 53),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R u106 (R u105 Z2152 105) 106),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u65 Z824 65),(R Z4128 u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,(R u112 Z2477 112),Z3384⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,Z1057,Z1693,Z2766⟩,⟨⟨Z459,(R Z3970 u53 53),Z459,Z459⟩,Z1212,(R u70 Z1940 70),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z677 70),Z4046,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,(R u112 Z2266 112),Z3246⟩,⟨⟨Z875,Z4152,Z875,Z875⟩,Z1533,Z2560,Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3911,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),Z1754,Z2790⟩,⟨⟨Z533,Z3988,Z533,Z533⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1977 7),Z2902⟩,⟨⟨(R u71 Z717 71),(R Z4080 u107 107),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R (R Z2352 u42 42) u48 48),Z3299⟩,⟨(R Z919 u27 27),Z1564,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3524⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3931,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1132 u151 151),Z1828,Z2814⟩,⟨⟨Z575,Z4008,Z575,Z575⟩,(R u91 (R Z1369 u89 89) 91),(R Z2033 u48 48),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u112 Z769 112),Z4099,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1491,Z2401,Z3320⟩,⟨Z957,Z1595,Z2677,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z975 u52 52) u148 148),(R (R Z1612 u64 64) u160 160),Z2682⟩,⟨⟨(R u71 Z303 71),Z3936,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),Z1837,(R Z2830 u53 53)⟩,⟨⟨Z580,Z4013,Z580,Z580⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2043,(R u57 Z3111 57)⟩,⟨⟨(R u112 Z781 112),Z4106,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1497,(R u112 Z2462 112),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3767,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1029 u5 5) u53 53),Z1635,Z2698⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3955,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1186,(R u6 Z1914 6),Z2849⟩,⟨⟨(R u6 Z650 6),Z4032,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1405 91),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z849,(R Z4134 u109 109),Z849,Z849⟩,Z1519,(R u112 Z2486 112),Z3413⟩⟩,⟨⟨⟨Z189,Z3898,Z189,Z189⟩,(R u6 Z1071 6),(R Z1718 u42 42),(R Z2776 u53 53)⟩,⟨⟨Z474,Z3975,Z474,Z474⟩,(R u57 Z1234 57),(R u70 Z1949 70),Z2888⟩,⟨⟨(R u7 Z691 7),(R Z4053 u107 107),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,Z2280,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z884,Z4157,Z884,Z884⟩,Z1543,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3489⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3916,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R (R Z1794 u97 97) u107 107),Z2796⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z3995 u107 107),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1307,(R u71 Z1993 71),Z2909⟩,⟨⟨(R u71 Z727 71),Z4086,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1479 u89 89) u125 125),(R u112 Z2369 112),(R u112 Z3304 112)⟩,⟨(R u91 Z929 91),Z1570,Z2627,Z3559⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z984,Z1617,Z2686⟩,⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),Z1850,Z2835⟩,⟨⟨Z599,Z4018,Z599,Z599⟩,Z1388,(R u112 Z2054 112),(R u57 Z3124 57)⟩,⟨⟨(R u1 Z795 1),Z4110,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1505,(R u112 Z2467 112),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3816,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1041,Z1639,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),(R Z3961 u109 109),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R u6 Z1921 6),Z2857⟩,⟨⟨(R u70 Z664 70),(R Z4038 u107 107),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1409 91),(R (R (R Z2196 u41 41) u59 59) u171 171),Z3211⟩,⟨⟨Z860,(R Z4138 u109 109),Z860,Z860⟩,Z1525,(R u57 Z2497 57),Z3424⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3902,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1077 6),(R u106 Z1736 106),Z2782⟩,⟨⟨(R Z500 u27 27),Z3979,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1271,Z1958,Z2892⟩,⟨⟨(R u7 Z700 7),(R Z4058 u53 53),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,(R (R Z2299 u41 41) u173 173),Z3292⟩,⟨⟨Z894,(R Z4161 u53 53),Z894,Z894⟩,(R Z1555 u27 27),(R (R Z2589 u113 113) u122 122),Z3500⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3922 u109 109),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),Z1803,Z2802⟩,⟨⟨Z559,Z4001,Z559,Z559⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2000 71),(R u57 Z2925 57)⟩,⟨⟨Z735,Z4090,Z735,Z735⟩,Z1483,Z2382,Z3308⟩,⟨Z937,Z1575,(R (R Z2642 u113 113) u123 123),Z3602⟩⟩⟩,⟨⟨⟨⟨Z35,Z3742,Z35,Z35⟩,Z998,Z1624,Z2690⟩,⟨⟨Z315,Z3944,Z315,Z315⟩,Z1168,(R (R Z1876 u5 5) u53 53),Z2839⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z4023 u109 109),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1392,(R u106 (R u105 Z2147 105) 106),Z3178⟩,⟨⟨(R u1 Z806 1),(R Z4125 u107 107),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,(R u112 Z2472 112),Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1051 u69 69),(R u1 Z1653 1),Z2753⟩,⟨⟨Z433,Z3967,Z433,Z433⟩,Z1204,(R Z1926 u166 166),Z2863⟩,⟨⟨(R u70 Z673 70),(R Z4043 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,(R u106 Z2263 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z870,Z4149,Z870,Z870⟩,Z1530,Z2541,Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3906,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),Z1749,Z2786⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,Z1286,(R u7 Z1973 7),Z2898⟩,⟨⟨(R u7 Z706 7),Z4062,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1452 u157 157),Z2337,(R u112 Z3296 112)⟩,⟨⟨Z902,Z4165,Z902,Z902⟩,(R u91 Z1561 91),Z2594,Z3519⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3928,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2811⟩,⟨⟨Z565,(R Z4005 u53 53),Z565,Z565⟩,(R u91 Z1353 91),Z2011,Z3096⟩,⟨⟨(R Z761 u48 48),Z4096,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1487,Z2396,Z3317⟩,⟨Z951,Z1584,Z2674,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3749,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1002,Z1629,Z2694⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3951,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1176,(R (R (R Z1904 u69 69) u97 97) u109 109),Z2844⟩,⟨⟨(R u6 Z642 6),Z4028,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1400 u27 27),(R u106 Z2158 106),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u65 Z830 65),(R Z4129 u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R u112 Z2482 112),Z3385⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,(R u6 Z1060 6),Z1696,Z2767⟩,⟨⟨(R u106 Z460 106),Z3971,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1213,(R u70 Z1941 70),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z679 70),Z4047,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,(R u112 Z2267 112),Z3247⟩,⟨⟨Z876,(R Z4153 u53 53),Z876,Z876⟩,Z1534,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3470⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3912,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),Z1760,Z2791⟩,⟨⟨Z535,Z3989,Z535,Z535⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1978 7),Z2904⟩,⟨⟨(R u71 Z720 71),(R Z4081 u109 109),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R (R Z2355 u42 42) u48 48),(R u112 Z3300 112)⟩,⟨(R Z922 u27 27),(R u91 Z1565 91),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3545⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3932,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1139 71),Z1829,Z2815⟩,⟨⟨Z576,Z4009,Z576,Z576⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2035 u48 48),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z771,Z4100,Z771,Z771⟩,Z1492,(R Z2404 u48 48),Z3321⟩,⟨Z963,Z1601,Z2678,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z976 u52 52) u148 148),(R (R Z1613 u64 64) u160 160),Z2683⟩,⟨⟨(R u71 Z308 71),Z3937,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),Z1838,(R Z2832 u53 53)⟩,⟨⟨Z590,Z4014,Z590,Z590⟩,Z1375,(R u112 Z2045 112),(R u57 Z3112 57)⟩,⟨⟨(R u112 Z784 112),Z4107,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1499,(R u112 Z2463 112),Z3328⟩⟩,⟨⟨⟨Z88,Z3769,Z88,Z88⟩,Z1035,Z1636,Z2699⟩,⟨⟨(R u1 Z370 1),Z3956,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1187,(R u6 Z1915 6),Z2850⟩,⟨⟨(R u6 Z651 6),Z4034,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1406 91),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z854,(R (R Z4135 u53 53) u109 109),Z854,Z854⟩,Z1520,(R u112 Z2487 112),Z3415⟩⟩,⟨⟨⟨Z190,Z3899,Z190,Z190⟩,(R u6 Z1073 6),(R u106 Z1730 106),(R Z2777 u53 53)⟩,⟨⟨Z478,Z3976,Z478,Z478⟩,(R u57 Z1235 57),(R u70 Z1950 70),Z2889⟩,⟨⟨(R u7 Z694 7),(R Z4054 u109 109),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1427,Z2285,(R Z3261 u125 125)⟩,⟨⟨Z886,(R Z4158 u53 53),Z886,Z886⟩,Z1544,Z2579,Z3491⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3919 u107 107),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1113 7),(R (R Z1798 u97 97) u107 107),Z2797⟩,⟨⟨Z554,(R Z3996 u107 107),Z554,Z554⟩,Z1312,(R u71 Z1994 71),Z2910⟩,⟨⟨(R u71 Z729 71),Z4087,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2371 112),Z3305⟩,⟨Z931,(R u91 Z1571 91),Z2630,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,Z986,Z1618,Z2687⟩,⟨⟨(R u71 Z312 71),Z3941,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z1851,Z2836⟩,⟨⟨(R Z601 u5 5),Z4019,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,Z2060,Z3158⟩,⟨⟨(R u1 Z798 1),Z4111,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,(R u112 Z2468 112),Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3817,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,(R u1 Z1644 1),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z382 1),(R Z3962 u109 109),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1198,(R u6 Z1923 6),Z2858⟩,⟨⟨(R u70 Z667 70),(R Z4039 u109 109),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1410 91),(R u112 (R u106 Z2260 106) 112),Z3231⟩,⟨⟨Z863,(R Z4139 u109 109),Z863,Z863⟩,Z1526,(R u57 Z2502 57),Z3425⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3903,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1086 70),(R Z1742 u97 97),Z2783⟩,⟨⟨(R u91 Z506 91),Z3980,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1274,(R u7 Z1965 7),Z2893⟩,⟨⟨(R u7 Z701 7),Z4059,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1449 u157 157),(R (R Z2301 u41 41) u173 173),(R u112 Z3293 112)⟩,⟨⟨Z896,Z4162,Z896,Z896⟩,(R Z1557 u27 27),(R (R Z2591 u113 113) u122 122),Z3501⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3925,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1122 7),Z1806,Z2803⟩,⟨⟨Z560,Z4002,Z560,Z560⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨Z739,(R Z4092 u107 107),Z739,Z739⟩,Z1484,Z2393,(R u112 Z3309 112)⟩,⟨(R u91 Z939 91),Z1576,(R (R Z2644 u113 113) u123 123),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3743,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z999,Z1625,Z2691⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1170,(R (R Z1878 u5 5) u53 53),Z2840⟩,⟨⟨Z633,Z4025,Z633,Z633⟩,Z1393,(R u106 (R u105 Z2148 105) 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z808 1),(R Z4126 u107 107),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1511,(R u112 Z2474 112),Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1053 u69 69),(R u1 Z1656 1),Z2764⟩,⟨⟨(R Z443 u42 42),Z3968,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1207,(R u70 Z1935 70),Z2869⟩,⟨⟨(R u70 Z674 70),Z4044,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,(R u106 Z2264 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z872,Z4150,Z872,Z872⟩,Z1531,Z2548,Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3907,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1095 70),Z1751,Z2787⟩,⟨⟨Z529,Z3984,Z529,Z529⟩,(R Z1290 u154 154),(R u7 Z1974 7),Z2899⟩,⟨⟨(R Z709 u143 143),Z4077,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1453 u157 157),Z2339,Z3297⟩,⟨⟨Z905,Z4166,Z905,Z905⟩,Z1562,Z2610,Z3521⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3929 u53 53),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1129 7),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2812⟩,⟨⟨Z567,(R Z4006 u53 53),Z567,Z567⟩,(R u91 Z1356 91),Z2017,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z763 u48 48),(R Z4097 u53 53),(R Z763 u48 48),(R Z763 u48 48)⟩,Z1488,Z2398,Z3318⟩,⟨Z952,Z1587,Z2675,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3754,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1003,Z1630,Z2695⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3952,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1178,Z1905,Z2845⟩,⟨⟨(R u6 Z644 6),Z4029,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1402 91),(R u106 Z2161 106),Z3199⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4130 u107 107),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1516,(R u112 Z2483 112),Z3386⟩⟩,⟨⟨⟨Z163,Z3895,Z163,Z163⟩,(R u6 Z1063 6),Z1699,Z2768⟩,⟨⟨(R u106 Z463 106),Z3972,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u57 Z1223 57),(R u70 Z1944 70),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z682,Z4049,Z682,Z682⟩,Z1418,(R u112 Z2268 112),Z3257⟩,⟨⟨Z878,Z4154,Z878,Z878⟩,Z1536,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3472⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3913,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),Z1763,Z2792⟩,⟨⟨Z538,Z3990,Z538,Z538⟩,(R (R Z1294 u58 58) u154 154),(R Z1979 u167 167),Z2906⟩,⟨⟨(R u71 Z721 71),Z4083,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1476 u89 89) u125 125),(R u112 (R u106 Z2366 106) 112),Z3301⟩,⟨(R Z924 u27 27),(R u91 Z1566 91),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3933,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),Z1831,Z2823⟩,⟨⟨Z577,Z4010,Z577,Z577⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2038,(R Z3103 u123 123)⟩,⟨⟨(R u112 Z772 112),Z4101,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1493,(R u112 Z2416 112),Z3323⟩,⟨(R Z972 u148 148),(R (R Z1609 u64 64) u160 160),Z2679,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z977 u52 52) u148 148),Z1615,Z2684⟩,⟨⟨(R u71 Z309 71),Z3938,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),Z1847,Z2833⟩,⟨⟨Z593,Z4015,Z593,Z593⟩,Z1386,(R u112 Z2048 112),(R u57 Z3117 57)⟩,⟨⟨Z786,(R Z4108 u53 53),Z786,Z786⟩,Z1500,(R u112 Z2464 112),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3810,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1037,Z1637,Z2730⟩,⟨⟨(R u1 Z373 1),(R Z3959 u107 107),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1189,(R u6 Z1918 6),Z2855⟩,⟨⟨(R u6 Z653 6),Z4035,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1407 91),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z856,(R Z4136 u109 109),Z856,Z856⟩,Z1522,(R u57 Z2490 57),Z3417⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3900,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1074 6),Z1731,Z2780⟩,⟨⟨Z481,Z3977,Z481,Z481⟩,(R Z1237 u27 27),(R u70 Z1951 70),Z2890⟩,⟨⟨(R u7 Z695 7),Z4056,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R (R Z2297 u41 41) u173 173),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z889,(R Z4159 u53 53),Z889,Z889⟩,Z1549,Z2580,Z3495⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3920 u107 107),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),Z1799,Z2800⟩,⟨⟨Z555,(R Z3997 u109 109),Z555,Z555⟩,(R Z1316 u89 89),(R u71 Z1997 71),Z2911⟩,⟨⟨(R u71 Z730 71),Z4088,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,(R u106 Z2372 106),(R u112 Z3306 112)⟩,⟨(R u91 Z933 91),(R u91 Z1572 91),Z2639,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,Z988,Z1621,Z2688⟩,⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z1852,Z2837⟩,⟨⟨(R Z602 u5 5),Z4020,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R u106 (R u105 Z2144 105) 106),Z3166⟩,⟨⟨(R u1 Z800 1),Z4112,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1508,(R u112 Z2469 112),Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1045,(R u1 Z1647 1),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z421,Z3965,Z421,Z421⟩,Z1200,(R u6 Z1924 6),Z2859⟩,⟨⟨(R u70 Z668 70),Z4041,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1411 91),(R u112 (R u106 Z2261 106) 112),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z866,Z4147,Z866,Z866⟩,Z1528,(R u57 Z2503 57),Z3427⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3904,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1089 70),Z1746,Z2784⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z3981,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,Z1277,(R u7 Z1967 7),Z2895⟩,⟨⟨(R u7 Z703 7),Z4060,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u157 157),(R (R Z2302 u41 41) u173 173),Z3294⟩,⟨⟨Z897,Z4163,Z897,Z897⟩,(R Z1559 u27 27),(R (R Z2592 u113 113) u122 122),Z3505⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3926,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1124 7),Z1812,Z2805⟩,⟨⟨Z563,Z4003,Z563,Z563⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2003 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z745,(R Z4093 u109 109),Z745,Z745⟩,Z1485,Z2394,(R u112 Z3310 112)⟩,⟨(R u91 Z942 91),(R u91 Z1578 91),(R Z2645 u123 123),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3745,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1000,Z1626,Z2692⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1172,Z1881,Z2841⟩,⟨⟨(R u6 Z638 6),Z4026,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1394,(R u106 (R u105 Z2150 105) 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u65 Z821 65),(R (R Z4127 u53 53) u107 107),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R u112 Z2476 112),Z3382⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,(R Z1054 u69 69),(R (R Z1661 u41 41) u161 161),Z2765⟩,⟨⟨(R Z446 u42 42),(R Z3969 u53 53),(R Z446 u42 42),(R Z446 u42 42)⟩,Z1210,(R u70 Z1938 70),Z2875⟩,⟨⟨(R u70 Z676 70),Z4045,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,(R u106 Z2265 106),Z3245⟩,⟨⟨Z873,Z4151,Z873,Z873⟩,Z1532,Z2551,Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3908,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),Z1752,Z2788⟩,⟨⟨Z532,Z3987,Z532,Z532⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1976 7),Z2901⟩,⟨⟨(R u71 Z714 71),Z4078,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u157 157),(R (R Z2351 u42 42) u48 48),(R u112 Z3298 112)⟩,⟨⟨Z911,Z4167,Z911,Z911⟩,Z1563,Z2613,Z3522⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3930 u53 53),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2813⟩,⟨⟨Z574,Z4007,Z574,Z574⟩,(R u91 Z1365 91),Z2023,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z768,Z4098,Z768,Z768⟩,Z1490,Z2399,Z3319⟩,⟨Z954,Z1590,Z2676,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3756,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1004,Z1631,Z2696⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3953,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1181,(R u6 Z1909 6),Z2846⟩,⟨⟨(R u6 Z647 6),Z4030,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1403 91),(R (R u106 Z2169 106) u122 122),Z3200⟩,⟨⟨Z845,(R Z4131 u107 107),Z845,Z845⟩,Z1517,(R u112 Z2484 112),Z3388⟩⟩,⟨⟨⟨Z187,Z3896,Z187,Z187⟩,(R u6 Z1067 6),Z1705,Z2770⟩,⟨⟨(R u106 Z466 106),Z3973,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u57 Z1225 57),(R u70 Z1946 70),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z686,Z4050,Z686,Z686⟩,Z1419,Z2269,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z880,Z4155,Z880,Z880⟩,Z1537,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3475⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3914,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),Z1769,Z2793⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3991,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1988 71),Z2907⟩,⟨⟨(R u71 Z723 71),Z4084,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1477 u89 89) u125 125),(R u112 (R u106 Z2367 106) 112),(R u112 Z3302 112)⟩,⟨(R u91 Z926 91),(R u91 Z1567 91),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3550⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3934,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),Z1832,Z2824⟩,⟨⟨Z578,Z4011,Z578,Z578⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u112 Z2039 112),(R Z3104 u122 122)⟩,⟨⟨(R u112 Z775 112),(R Z4103 u107 107),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1494,(R u112 Z2418 112),Z3324⟩,⟨(R (R Z973 u52 52) u148 148),(R (R Z1610 u64 64) u160 160),Z2680,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
