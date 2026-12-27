import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1720444884832075838) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 12483338298) (lf 55528088969251) (lf 55528088969251)) (lf 6644392003) (lf 123709890928797)) (node (node (lf 647185) (lf 3375385) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 13422362641) (lf 32438747504683) (lf 32438747504683)) (lf 1477220814650114056) (lf 6778806339)) (node (node (lf 10671546515) (lf 3195205) (lf 10671546515) (lf 10671546515)) (node (lf 3288719401) (lf 14631256122) (lf 3288719401) (lf 3288719401)) (lf 5302214727) (lf 131407546245291)) (node (node (lf 10805813403) (lf 3539303) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 188022327394326) (lf 1144045712696983726))) (node (node (node (lf 1089541) (lf 141304358969569) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042054213) (lf 69825364418591)) (node (node (lf 139273) (lf 3391779) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 88520954929301) (lf 3293515) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996881045) (lf 138551887888456) (lf 103915996881045) (lf 103915996881045)) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 139100906021045) (lf 136903762043081) (lf 811059))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 12482723847) (lf 11745419427) (lf 11745419427)) (lf 8412670170696942895236) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3522857) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 128653061865496) (lf 12684992683) (lf 12684992683)) (lf 129206509461699) (lf 131407277777063)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825541145) (lf 136353804124246) (lf 3825541145) (lf 3825541145)) (lf 1761493) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 9150562459341049888920) (lf 1153058409375531192))) (node (node (node (lf 368669) (lf 3211535) (lf 368669) (lf 368669)) (node (lf 10920724719606218145800) (lf 15704342535) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 118211393167559) (lf 12986944728738600452128)) (node (node (lf 117110136316053) (lf 3162431) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 100344827939109294114947140) (lf 136904835670185)) (node (node (lf 102815008776339) (lf 3440993) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (lf 1531274456545656852) (lf 69826438324327)) (node (node (lf 1008894837821472912) (lf 3539327) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228259873) (lf 68725718556749) (lf 14020088513050138345532)))) (node (node (node (node (lf 548899) (lf 14093884496544365527102) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 14228168788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1614019) (lf 139103053717661)) (node (node (lf 9961593105864873607174) (lf 3490073) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 14362001425) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119310502125765) (lf 6913024035)) (node (node (lf 1253401) (lf 3211591) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 128655343566906) (lf 3288703017) (lf 3288703017)) (lf 7449731143) (lf 130857723322538)) (node (node (lf 10805813397) (lf 3457387) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 14564384919) (lf 7449976913))) (node (node (node (lf 565253) (lf 141304291852512) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 16912523388) (lf 25841275035683) (lf 25841275035683)) (lf 97926681115943859833552900) (lf 123710025195727)) (node (node (lf 1187977) (lf 3309861) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 17046683665) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769480) (lf 129757943210148)) (node (node (lf 88520954929289) (lf 3178833) (lf 88520954929289) (lf 88520954929289)) (node (lf 103366241058964) (lf 123159530176596) (lf 103366241058964) (lf 103366241058964)) (lf 6510223439) (lf 7315693613)) (node (node (lf 6375858207) (lf 3391859) (lf 6375858207) (lf 6375858207)) (lf 139100905971869) (lf 136904298930389) (lf 25233924152))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 14227767303) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47833655337027) (lf 8265145767599913156766)) (node (node (lf 1269907) (lf 3309867) (lf 1269907) (lf 1269907)) (node (lf 15906250925) (lf 12080971816) (lf 15906250925) (lf 15906250925)) (lf 1053955576194228418) (lf 127558852591782)) (node (node (lf 1269787) (lf 3539287) (lf 1269787) (lf 1269787)) (node (lf 1405189058262794264) (lf 15302606948) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1794263) (lf 1135037413930401964)) (node (node (lf 53328528793625) (lf 3391869) (lf 53328528793625) (lf 53328528793625)) (lf 12819325087) (lf 14832853147) (lf 8523833451))) (node (node (node (lf 1286289) (lf 3326223) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 16912449543) (lf 128105521160359) (lf 128105521160359)) (lf 127008023044291) (lf 123710025179297)) (node (node (lf 7822230218758660702340) (lf 3375425) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702699) (lf 14362771542) (lf 11879702699) (lf 11879702699)) (lf 15906480331) (lf 1117020816129196200)) (node (node (lf 837756402579759250) (lf 3539297) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 67624059232283) (lf 139653278580836) (lf 67624059232283) (lf 67624059232283)) (lf 14832803989) (lf 69826438324271)) (node (node (lf 2885984291) (lf 1106053) (lf 2885984291) (lf 2885984291)) (lf 11806195463340117327904) (lf 12839492374438441746460) (lf 141304224653501)))) (node (node (node (node (lf 1597573) (lf 140203773386943) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1785989) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 15033171985) (lf 102815948431523) (lf 102815948431523)) (lf 119310502125705) (lf 55531981545509)) (node (node (lf 18143619768329) (lf 3408201) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318457376912) (lf 116561655005256) (lf 97318457376912) (lf 97318457376912)) (lf 14966989007) (lf 1941613)) (node (node (lf 14832345237) (lf 3162479) (lf 14832345237) (lf 14832345237)) (lf 8389107771) (lf 999917878962077846) (lf 202317522370640))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 1105937) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125907840311491) (lf 140202833862871)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 102264782405656) (lf 4094042157) (lf 4094042157)) (lf 1486246156383649867) (lf 1892455)) (node (node (lf 119309428007063) (lf 3342673) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416508055) (lf 136353669906516) (lf 12416508055) (lf 12416508055)) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 1135011022429847708) (lf 136903762026649) (lf 141303956185305))) (node (node (node (lf 6198790635083801870468) (lf 3227913) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 1785863) (lf 22542605918217) (lf 22542605918217)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 46731190542357) (lf 3457327) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 117659019165736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241755211) (lf 128108608659657)) (node (node (lf 1270031589472165906) (lf 3342685) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12416524441) (lf 16913219708) (lf 12416524441) (lf 12416524441)) (lf 1794195) (lf 8523735147)) (node (node (lf 6509830169) (lf 3506557) (lf 6509830169) (lf 6509830169)) (lf 17114325167) (lf 14698504347) (lf 2072701))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 10200743953) (lf 128105521160357) (lf 128105521160357)) (lf 8486466154191170060422) (lf 9445746397716005191888)) (node (node (lf 47830433718291) (lf 3506497) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 15436513382) (lf 11745452199) (lf 11745452199)) (lf 15906480325) (lf 59930565173291)) (node (node (lf 4093878299) (lf 3457381) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550665754) (lf 139653412798566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 3422904355) (lf 1187973) (lf 3422904355) (lf 3422904355)) (lf 1441185969377509408) (lf 139103322218715) (lf 140754468831420)))) (node (node (node (node (lf 1335443) (lf 1153061708313116862) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 15301910628) (lf 125905692598437) (lf 125905692598437)) (lf 55530505150531) (lf 53332690001951)) (node (node (lf 1695903) (lf 3211553) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 15435874321) (lf 129204361715875) (lf 129204361715875)) (lf 128107668906181) (lf 1603336999258325028)) (node (node (lf 10330428900450345598996) (lf 3539273) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1378133375235407890) (lf 125357748158536) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 16040714443) (lf 7315742765)) (node (node (lf 2214846491) (lf 3375473) (lf 2214846491) (lf 2214846491)) (lf 8389107741) (lf 119311441764505) (lf 202317522141232))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 11274616839) (lf 127004935774371) (lf 127004935774371)) (lf 125908377215173) (lf 122610245099727)) (node (node (lf 1812127763) (lf 3408169) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 14630977560) (lf 7315365933) (lf 7315365933)) (lf 120410282221763) (lf 1612345298024710182)) (node (node (lf 119309428007061) (lf 3473749) (lf 119309428007061) (lf 119309428007061)) (node (lf 12349390998) (lf 123159664394326) (lf 12349390998) (lf 12349390998)) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 136903761928345) (lf 140754200363224))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 15301640199) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98531217821735768159698950) (lf 53332689952801)) (node (node (lf 99516339626131) (lf 3391803) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 7315529805) (lf 128108608430249)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614280873) (lf 128657893703776) (lf 136901614280873) (lf 136901614280873)) (lf 186923151433796) (lf 7449927759)) (node (node (lf 123705863954585) (lf 3408255) (lf 123705863954585) (lf 123705863954585)) (lf 4228358193) (lf 68725987057749) (lf 68726792364093))) (node (node (node (lf 1679533) (lf 3162391) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 1474577) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453641) (lf 9445746397715736690848)) (node (node (lf 10256777031044682629126) (lf 3424579) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16040452263) (lf 17047126142) (lf 16040452263) (lf 16040452263)) (lf 5436465227) (lf 109412288176133265261412394)) (node (node (lf 6241394717) (lf 3408231) (lf 6241394717) (lf 6241394717)) (node (lf 105016045559979) (lf 138555109113976) (lf 105016045559979) (lf 105016045559979)) (lf 52232641372183) (lf 140203773485231)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 139103053766861) (lf 69827243663455))))) (node (node (node (node (node (lf 286725) (lf 1720444884831944766) (lf 286725) (lf 286725)) (node (lf 55528357404707) (lf 13422362629) (lf 55528357404707) (lf 55528357404707)) (lf 11880144576919061954627) (lf 139103322218701)) (node (node (lf 385055) (lf 3408153) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 13422960712) (lf 58827831877675) (lf 58827831877675)) (lf 1477224663142154248) (lf 6778806307)) (node (node (lf 14429642899) (lf 3227973) (lf 14429642899) (lf 14429642899)) (node (lf 3288719401) (lf 123157785346106) (lf 3288719401) (lf 3288719401)) (lf 6375989323) (lf 130307900137643)) (node (node (lf 10537361557) (lf 3359083) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 1540282755446259734) (lf 1076488969238724782))) (node (node (node (lf 73733) (lf 141304224751841) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 16643981317) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042086981) (lf 12913153249393488019486)) (node (node (lf 270353) (lf 3178789) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 84122774184073) (lf 3342667) (lf 84122774184073) (lf 84122774184073)) (node (lf 103366442524836) (lf 139651399532616) (lf 103366442524836) (lf 103366442524836)) (lf 1712209) (lf 68726792478765)) (node (node (lf 6375596059) (lf 3506545) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 119311441666201) (lf 203417839222834))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172895966150788) (lf 140202699579599)) (node (node (lf 1220755) (lf 3162411) (lf 1220755) (lf 1220755)) (node (lf 15906218155) (lf 136349643374616) (lf 15906218155) (lf 15906218155)) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8120639529) (lf 138552827412566) (lf 8120639529) (lf 8120639529)) (lf 1794261) (lf 1135037413930598604)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 14967087323) (lf 8523849851))) (node (node (node (lf 630813) (lf 3244303) (lf 630813) (lf 630813)) (node (lf 10920724719606218129416) (lf 15704580202) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127007486189767) (lf 1585320401457250336)) (node (node (lf 117110136348821) (lf 3277119) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 12483723322) (lf 7449468967) (lf 7449468967)) (lf 14027432139) (lf 1117020816129425608)) (node (node (lf 120407194820755) (lf 3473761) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399027) (lf 128658162139236) (lf 34638710399027) (lf 34638710399027)) (lf 14832836821) (lf 61030076833871)) (node (node (lf 1008894837687255184) (lf 57349) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4094107697) (lf 68725718556701) (lf 14020088513050138345532)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358887647) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 14362001413) (lf 95119098552483) (lf 95119098552483)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 1302673) (lf 3522841) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 14362484822) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128106595147973) (lf 7181459523)) (node (node (lf 18143619768341) (lf 3227975) (lf 18143619768341) (lf 18143619768341)) (node (lf 401453) (lf 136351925076026) (lf 401453) (lf 401453)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 12684894365) (lf 3506539) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 14967038103) (lf 7449976881))) (node (node (node (lf 1122437) (lf 141304157634784) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 17046683653) (lf 56627600613411) (lf 56627600613411)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 1319057) (lf 3326245) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 17046839422) (lf 4094009387) (lf 4094009387)) (lf 8560262142083443753096) (lf 127558718357668)) (node (node (lf 101715631349911) (lf 3211601) (lf 101715631349911) (lf 101715631349911)) (node (lf 846777897163456660) (lf 125358553464916) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448841) (lf 8389501005)) (node (node (lf 86441664369572614550798358) (lf 3424627) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 851282596235411612) (lf 123709622493337) (lf 25233924152))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 14228185172) (lf 1384489) (lf 1384489)) (lf 47834058006599) (lf 9371954918371161194654)) (node (node (lf 1220629) (lf 3391789) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 102265856147496) (lf 12684992677) (lf 12684992677)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 32437539397651) (lf 3178845) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622761) (lf 15436824678) (lf 12416622761) (lf 12416622761)) (lf 1761475) (lf 1135037413527748780)) (node (node (lf 6509830175) (lf 3416479) (lf 6509830175) (lf 6509830175)) (lf 17114325179) (lf 121510733373595) (lf 8523833403))) (node (node (node (lf 1417361) (lf 3424531) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 16912539772) (lf 128104447402121) (lf 128104447402121)) (lf 127008023109831) (lf 123710025113761)) (node (node (lf 7822230220957683957892) (lf 3408193) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 1786036) (lf 11879702695) (lf 11879702695)) (lf 14027432133) (lf 1117020815994978472)) (node (node (lf 981871590655615122) (lf 3375461) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576115755) (lf 128658296356966) (lf 34638576115755) (lf 34638576115755)) (lf 14295802005) (lf 69826438291535)) (node (node (lf 3422855203) (lf 139269) (lf 3422855203) (lf 3422855203)) (lf 1441185969646010416) (lf 12839492372788570325020) (lf 141304224522429)))) (node (node (node (node (lf 1204359) (lf 140754603065566) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (lf 46734143692867) (lf 1826911)) (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 15033573472) (lf 129204227498147) (lf 129204227498147)) (lf 128106595147913) (lf 59930162274341)) (node (node (lf 31338296188951) (lf 3424585) (lf 31338296188951) (lf 31338296188951)) (node (lf 97318323159184) (lf 117661166649416) (lf 97318323159184) (lf 97318323159184)) (lf 16040730831) (lf 7315742821)) (node (node (lf 14832607389) (lf 3211631) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 123709622509781) (lf 202317522370608))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 1187975) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125908377182403) (lf 123710025162911)) (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 109961363914776) (lf 7315267629) (lf 7315267629)) (lf 1486246156383641666) (lf 61029808136231)) (node (node (lf 101715631349909) (lf 3375445) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819161239) (lf 138552693194836) (lf 12819161239) (lf 12819161239)) (lf 114912858317001) (lf 110016824868412175078228012)) (node (node (lf 14966595743) (lf 3375481) (lf 14966595743) (lf 14966595743)) (lf 1135011022027194524) (lf 136904298930377) (lf 141303956185273))) (node (node (node (lf 7379382255801213173892) (lf 3178765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061863) (lf 1785991) (lf 31339370061863) (lf 31339370061863)) (lf 56630687948871) (lf 1843297)) (node (node (lf 10182728842672787832836) (lf 3309875) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1433647) (lf 14631108648) (lf 1433647) (lf 1433647)) (lf 7315497035) (lf 128108608659625)) (node (node (lf 1270046982769180699) (lf 3162463) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16711622825) (lf 17047437438) (lf 16711622825) (lf 16711622825)) (lf 981902380739608722) (lf 7449960527)) (node (node (lf 87046200935750735069642768) (lf 3539325) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 17114325151) (lf 999920078253801626) (lf 68727732019293))) (node (node (node (lf 1679493) (lf 3195157) (lf 1679493) (lf 1679493)) (node (lf 128104447385737) (lf 10201735192) (lf 128104447385737) (lf 128104447385737)) (lf 8486466157489704943750) (lf 8302034753247350751392)) (node (node (lf 47830836387863) (lf 3522881) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 15704948842) (lf 12819226795) (lf 12819226795)) (lf 15906611405) (lf 109412288176133265261609034)) (node (node (lf 6241361947) (lf 3506533) (lf 6241361947) (lf 6241361947)) (node (lf 94905178124558541550600218) (lf 136355146301546) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 6644129827) (lf 10200743941) (lf 6644129827) (lf 6644129827)) (lf 1441184869865881632) (lf 123709890977949) (lf 140754468700348)))) (node (node (node (node (lf 1597587) (lf 140203706269886) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 15435874309) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021443) (lf 69825498701903)) (node (node (lf 1695919) (lf 3244321) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 15436226662) (lf 129205167055019) (lf 129205167055019)) (lf 119310502109321) (lf 13134568224772871192612)) (node (node (lf 10330428896601853558792) (lf 3162443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447589) (lf 126457259802696) (lf 103916265447589) (lf 103916265447589)) (lf 14966972615) (lf 68726792478821)) (node (node (lf 2214846487) (lf 3408241) (lf 2214846487) (lf 2214846487)) (lf 11658900734477227884572) (lf 123709622509769) (lf 202317387923504))) (node (node (node (lf 581639) (lf 3293443) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 11275395112) (lf 11745435815) (lf 11745435815)) (lf 125908377247941) (lf 140202699612375)) (node (node (lf 3422740499) (lf 3424553) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 123155503644696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129206375243971) (lf 1612349146650951718)) (node (node (lf 119309428072601) (lf 3490133) (lf 119309428072601) (lf 119309428072601)) (node (lf 104465954029718) (lf 125358687682646) (lf 104465954029718) (lf 104465954029718)) (lf 941365585509941392) (lf 139104127639757)) (node (node (lf 12819095703) (lf 3473785) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 9150593986187843240136) (lf 140754200363192))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 10920724719606218145828) (lf 15301927012) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 113812943986883) (lf 53332555735073)) (node (node (lf 117110136283283) (lf 3178813) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 6241755205) (lf 136904835899593)) (node (node (lf 102814874558611) (lf 3342687) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614280857) (lf 136354475212896) (lf 136901614280857) (lf 136901614280857)) (lf 186923151433748) (lf 7449927727)) (node (node (lf 123705863938201) (lf 3441023) (lf 123705863938201) (lf 123705863938201)) (lf 4228358177) (lf 53332555767837) (lf 1711436586065690716))) (node (node (node (lf 918828892453732484) (lf 3211543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 1474705) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120437257) (lf 9445746396616225063072)) (node (node (lf 10268893331) (lf 3457347) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 109963645616186) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 109412288167125515646877738)) (node (node (lf 4093878293) (lf 3424615) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559963) (lf 139654620758136) (lf 105016045559963) (lf 105016045559963)) (lf 188022797295686) (lf 140203773452495)) (node (node (lf 11476983971) (lf 1474565) (lf 11476983971) (lf 11476983971)) (lf 6644342851) (lf 139103053766813) (lf 69827243663423))))) (node (node (node (node (node (lf 548869) (lf 14093884496544365527102) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 13422862408) (lf 55528357437477) (lf 55528357437477)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 647199) (lf 3424537) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 14227767313) (lf 58827831894059) (lf 58827831894059)) (lf 1477224663142137864) (lf 7181492323)) (node (node (lf 14429708439) (lf 3342661) (lf 14429708439) (lf 14429708439)) (node (lf 401455) (lf 125356808634426) (lf 401455) (lf 401455)) (lf 7449731147) (lf 131407411765419)) (node (node (lf 12684861595) (lf 3391851) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 14967054551) (lf 1144045712696787118))) (node (node (node (lf 172037) (lf 141304291885304) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 16644087928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 97926090784102505085681668) (lf 12913288357932668928030)) (node (node (lf 401425) (lf 3195173) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 16912449553) (lf 1417261) (lf 1417261)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 101715094462613) (lf 3391821) (lf 101715094462613) (lf 101715094462613)) (node (lf 103366442524820) (lf 117661971955796) (lf 103366442524820) (lf 103366442524820)) (lf 53331750412361) (lf 8389501029)) (node (node (lf 4228112407) (lf 3539313) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 136903762043033) (lf 2039929))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 13422362631) (lf 15503515811) (lf 15503515811)) (lf 8412670172896167501956) (lf 140202699579551)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (lf 129207314768067) (lf 130857454854342)) (node (node (lf 7969822190145161576584) (lf 3473751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639513) (lf 139652339056726) (lf 8120639513) (lf 8120639513)) (lf 1745091) (lf 1135037413930598572)) (node (node (lf 2214846493) (lf 3277179) (lf 2214846493) (lf 2214846493)) (lf 11732696719070832476190) (lf 122610379350219) (lf 8389615723))) (node (node (node (lf 630829) (lf 3260687) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 16643981319) (lf 101716168335525) (lf 101716168335525)) (lf 127008023060679) (lf 1585320401323032608)) (node (node (lf 6641530511650192507012) (lf 3309887) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 13423247432) (lf 7449600047) (lf 7449600047)) (lf 13758980293) (lf 1117020816129425576)) (node (node (lf 120409073901723) (lf 3490145) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638710399019) (lf 136354743648356) (lf 34638710399019) (lf 34638710399019)) (lf 14564368581) (lf 61030076833839)) (node (node (lf 1335331) (lf 1105925) (lf 1335331) (lf 1335331)) (lf 4094107681) (lf 12839366271999003951132) (lf 1711436585126035516)))) (node (node (node (node (lf 1204357) (lf 141304358887615) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 1630403) (lf 9298167940976811278492)) (node (node (lf 1433745) (lf 3162395) (lf 1433745) (lf 1433745)) (node (lf 10994736881380184383522) (lf 1785873) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 128107132035271) (lf 1876069)) (node (node (lf 13745439023113) (lf 3342663) (lf 13745439023113) (lf 13745439023113)) (node (lf 401449) (lf 138550948364346) (lf 401449) (lf 401449)) (lf 14027448523) (lf 129758144315562)) (node (node (lf 14832378013) (lf 3309933) (lf 14832378013) (lf 14832378013)) (lf 4094124077) (lf 14430036119) (lf 7449747505))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 17046741118) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 92369177608216) (lf 7315234859) (lf 7315234859)) (lf 1663051) (lf 129757741613220)) (node (node (lf 119307817394327) (lf 3244369) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819308711) (lf 126458065109076) (lf 12819308711) (lf 12819308711)) (lf 6510223437) (lf 8389500973)) (node (node (lf 10805829787) (lf 3473779) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913260) (lf 136903762026697) (lf 25233924152))) (node (node (node (lf 79791760605864921497911300) (lf 3178761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 14362001415) (lf 26940786663461) (lf 26940786663461)) (lf 56630151028807) (lf 9371954918371161129118)) (node (node (lf 46730922074131) (lf 3457325) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (lf 5436448843) (lf 130857387475110)) (node (node (lf 32437673615379) (lf 3195229) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622745) (lf 15705260138) (lf 12416622745) (lf 12416622745)) (lf 1761427) (lf 1957999)) (node (node (lf 2214830105) (lf 3441021) (lf 2214830105) (lf 2214830105)) (lf 140200551866543) (lf 14967070923) (lf 8255266875))) (node (node (node (lf 1679505) (lf 3490067) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 17046683655) (lf 128104984289445) (lf 128104984289445)) (lf 7896134315035445444742) (lf 141302345490593)) (node (node (lf 7822230220957885309060) (lf 3440961) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 15033860192) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 1925227)) (node (node (lf 1286173) (lf 3391845) (lf 1286173) (lf 1286173)) (node (lf 67624193450027) (lf 136354877866086) (lf 67624193450027) (lf 67624193450027)) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 2886000675) (lf 1187845) (lf 2886000675) (lf 2886000675)) (lf 1441185969646010400) (lf 123709890978005) (lf 139104127525053)))) (node (node (node (node (lf 1335431) (lf 140754603065534) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 15033475168) (lf 125906229436579) (lf 125906229436579)) (lf 55530236715075) (lf 53332690001999)) (node (node (lf 1695879) (lf 3440927) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 15301640209) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013061) (lf 1603340847750594628)) (node (node (lf 18143619751945) (lf 3457353) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840803) (lf 14631370824) (lf 3959840803) (lf 3959840803)) (lf 13893198023) (lf 8389501035)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 119311441764553) (lf 1657385143260282928))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 10200743943) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 140202833862863)) (node (node (lf 1812111379) (lf 3326247) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 116558433779736) (lf 4094009381) (lf 4094009381)) (lf 120410416455883) (lf 1612349146651181126)) (node (node (lf 101715094446217) (lf 3391829) (lf 101715094446217) (lf 101715094446217)) (node (lf 12752191654) (lf 139652204838996) (lf 12752191654) (lf 12752191654)) (lf 123709085573325) (lf 139104127639781)) (node (node (lf 10671579287) (lf 3408249) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 123709622395033) (lf 141303956054201))) (node (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 15033171975) (lf 26940786663433) (lf 26940786663433)) (lf 98530627489893313900199942) (lf 53332690051153)) (node (node (lf 10182981046450943836164) (lf 3227961) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (lf 5436448837) (lf 136904835915977)) (node (node (lf 87421711769747) (lf 3211615) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622809) (lf 125359358771296) (lf 16711622809) (lf 16711622809)) (lf 1744981) (lf 7449960495)) (node (node (lf 88521357631641) (lf 3359103) (lf 88521357631641) (lf 88521357631641)) (lf 1144019321196232862) (lf 1810525) (lf 68727732019261))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 11274616849) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 47830836371475) (lf 3547567) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 16644472952) (lf 16040452267) (lf 16040452267)) (lf 8707854109071898132676) (lf 109412288176133265261609002)) (node (node (lf 2214830101) (lf 3539301) (lf 2214830101) (lf 2214830101)) (node (lf 94905178115550791936065562) (lf 138554169589866) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 87650737709102135901454371) (lf 10201636888) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1597507) (lf 139103053766869) (lf 139104060407996)))) (node (node (node (node (lf 1597603) (lf 141304359002361) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 15436128358) (lf 125906229502117) (lf 125906229502117)) (lf 46734412161093) (lf 69825498701855)) (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 15704342545) (lf 129205167022243) (lf 129205167022243)) (lf 128106595131529) (lf 1603340847750348836)) (node (node (lf 10330428900450345598984) (lf 3195211) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916265447573) (lf 128656283091016) (lf 103916265447573) (lf 103916265447573)) (lf 16040714439) (lf 59930565189709)) (node (node (lf 4228128799) (lf 3441009) (lf 4228128799) (lf 4228128799)) (lf 103916399665325) (lf 136904298930391) (lf 1007715))) (node (node (node (lf 1122439) (lf 3326211) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 1474567) (lf 127005338443943) (lf 127005338443943)) (lf 7822338331541218279556) (lf 122610245099679)) (node (node (lf 10109040946669330530323) (lf 3457321) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 11879686315) (lf 125354526933016) (lf 11879686315) (lf 11879686315)) (lf 129207314784459) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3539285) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752044182) (lf 126458199326806) (lf 12752044182) (lf 12752044182)) (lf 1008921229322190992) (lf 139104127639725)) (node (node (lf 14966579351) (lf 3506553) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 8265118743802991411352) (lf 140754200232120))) (node (node (node (lf 237573) (lf 3326221) (lf 237573) (lf 237573)) (node (lf 10920688686960707141640) (lf 15435874311) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 118210990497987) (lf 1585320401457348688)) (node (node (lf 99516339658901) (lf 3195197) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 136350717116456) (lf 3154468903) (lf 3154468903)) (lf 7315497029) (lf 136904835899561)) (node (node (lf 120407060603027) (lf 3375457) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614182553) (lf 138553498501216) (lf 136901614182553) (lf 136901614182553)) (lf 186922681532436) (lf 8523735119)) (node (node (lf 725166411895472272) (lf 3473791) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228325425) (lf 68725987057741) (lf 1711436586065690684))) (node (node (node (lf 253969) (lf 3227927) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 12482723857) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142154308) (lf 6913040483)) (node (node (lf 10671562903) (lf 3490115) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 116560715481146) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376005711) (lf 109412288176132714901618730)) (node (node (lf 6241361941) (lf 3457383) (lf 6241361941) (lf 6241361941)) (node (lf 103916399583387) (lf 139654889193596) (lf 103916399583387) (lf 103916399583387)) (lf 1540282755446259734) (lf 140203773452463)) (node (node (lf 93469629776035) (lf 1474693) (lf 93469629776035) (lf 93469629776035)) (lf 5033746499) (lf 123709890928845) (lf 69826438225983))))) (node (node (node (node (node (lf 286739) (lf 1720444884026638398) (lf 286739) (lf 286739)) (node (lf 10773096719422698307588) (lf 14227767301) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 647215) (lf 3473689) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 114912455614661) (lf 6913024067)) (node (node (lf 7895918115861830975622) (lf 3162439) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288703017) (lf 126456320278586) (lf 3288703017) (lf 3288703017)) (lf 6375989319) (lf 130857723322570)) (node (node (lf 14832345243) (lf 3441003) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 14564384967) (lf 1144045712428351662))) (node (node (node (lf 303109) (lf 141304291885280) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (lf 97926681079912863791333380) (lf 123710025195735)) (node (node (lf 663569) (lf 3227941) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 16912621692) (lf 3288703019) (lf 3288703019)) (lf 8560262138234951729288) (lf 129757943210180)) (node (node (lf 119307280507029) (lf 3457357) (lf 119307280507029) (lf 119307280507029)) (node (lf 101167217803412) (lf 14631469140) (lf 101167217803412) (lf 101167217803412)) (lf 5436465225) (lf 7315693645)) (node (node (lf 6375596055) (lf 3359091) (lf 6375596055) (lf 6375596055)) (lf 139100905971885) (lf 123709622493385) (lf 3080313))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503581351) (lf 13422878792) (lf 15503581351) (lf 15503581351)) (lf 1630279) (lf 9371954918371161194702)) (node (node (lf 1237139) (lf 3260715) (lf 1237139) (lf 1237139)) (node (lf 12685025453) (lf 139648178307096) (lf 12685025453) (lf 12685025453)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 7969822190145161560200) (lf 3490135) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279021593) (lf 15034171488) (lf 66524279021593) (lf 66524279021593)) (lf 1745043) (lf 1067481769849749676)) (node (node (lf 2214846489) (lf 3375485) (lf 2214846489) (lf 2214846489)) (lf 12819325103) (lf 14832853195) (lf 8389615675))) (node (node (node (lf 9887797121271134814212) (lf 3293455) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 16644104312) (lf 128104447402149) (lf 128104447402149)) (lf 127007486173379) (lf 141302345490649)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91277957943850287122169894) (lf 14228553812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832738507) (lf 1049465172316979368)) (node (node (lf 120409073868947) (lf 3514795) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064487979) (lf 138553766936676) (lf 33539064487979) (lf 33539064487979)) (lf 14564368533) (lf 69826438324303)) (node (node (lf 2617548835) (lf 1089543) (lf 2617548835) (lf 2617548835)) (lf 4094042145) (lf 12839492374438441811996) (lf 141304224653533)))) (node (node (node (node (lf 1335429) (lf 141304358756543) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 1785861) (lf 125905424130211) (lf 125905424130211)) (lf 1663171) (lf 9298154428528259072156)) (node (node (lf 1695889) (lf 3195163) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 1786001) (lf 129204361732267) (lf 129204361732267)) (lf 128107668906183) (lf 59930162520133)) (node (node (lf 31337759301653) (lf 3375433) (lf 31337759301653) (lf 31337759301653)) (node (lf 97318457409680) (lf 139650460008506) (lf 97318457409680) (lf 97318457409680)) (lf 14027448519) (lf 130857655943338)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 4094124061) (lf 122609976533143) (lf 7315529777))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 1187847) (lf 56628003266595) (lf 56628003266595)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 12080840728) (lf 3288703013) (lf 3288703013)) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 101715094462601) (lf 3260753) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819308695) (lf 128657088397396) (lf 12819308695) (lf 12819308695)) (lf 6510223433) (lf 68726792429645)) (node (node (lf 10805829783) (lf 3506547) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913244) (lf 119311307448473) (lf 25233924152))) (node (node (node (lf 110512261243017) (lf 3211529) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174565) (lf 14362402902) (lf 31338833174565) (lf 31338833174565)) (lf 56630687899719) (lf 9371954918370892693662)) (node (node (lf 46731190509587) (lf 3440943) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (lf 5167996997) (lf 136904835916005)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622837) (lf 16644784248) (lf 16711622837) (lf 16711622837)) (lf 1794243) (lf 7449960551)) (node (node (lf 6509830173) (lf 3473789) (lf 6509830173) (lf 6509830173)) (lf 140200551866527) (lf 14967070875) (lf 13946306041455445884986))) (node (node (node (lf 1286277) (lf 3522835) (lf 1286277) (lf 1286277)) (node (lf 101716168319113) (lf 17046757502) (lf 101716168319113) (lf 101716168319113)) (lf 8486430125394151096454) (lf 141302345474265)) (node (node (lf 1237015) (lf 3473729) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 15302295652) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 61030211084363)) (node (node (lf 2214830107) (lf 3424613) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124558541550665770) (lf 138553901154406) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 121510599237781) (lf 110621361574202983892762670)) (node (node (lf 3422871587) (lf 1089553) (lf 3422871587) (lf 3422871587)) (lf 1441185969645944864) (lf 123709890977997) (lf 140754468831452)))) (node (node (node (node (lf 1597575) (lf 140754602934462) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 15301640197) (lf 99517413531813) (lf 99517413531813)) (lf 46734412128323) (lf 69825498701911)) (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 15302008932) (lf 102816082649251) (lf 102816082649251)) (lf 128107132035269) (lf 1603340847750594596)) (node (node (lf 31338296188949) (lf 3490121) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959840787) (lf 123158724870216) (lf 3959840787) (lf 3959840787)) (lf 14966972619) (lf 7315742797)) (node (node (lf 1302559) (lf 3342703) (lf 1302559) (lf 1302559)) (lf 8389107757) (lf 136903762043093) (lf 1657385143260282928))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 10201653272) (lf 11342766243) (lf 11342766243)) (lf 125907840344261) (lf 140202833862815)) (node (node (lf 3422724115) (lf 3375401) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 117657945423896) (lf 7315234853) (lf 7315234853)) (lf 129206509478091) (lf 1612349146651181094)) (node (node (lf 119307280490633) (lf 3424597) (lf 119307280490633) (lf 119307280490633)) (node (lf 12752191638) (lf 14631485526) (lf 12752191638) (lf 12752191638)) (lf 123709085573321) (lf 130307900350669)) (node (node (lf 12819095707) (lf 3424633) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 136904298930329) (lf 136904835801273))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 15033491552) (lf 26940786647049) (lf 26940786647049)) (lf 98531217785703672605851654) (lf 53332690051105)) (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 6241787981) (lf 136904835915945)) (node (node (lf 102815008792731) (lf 3277151) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973658265) (lf 126458870415456) (lf 101716973658265) (lf 101716973658265)) (lf 51132995510293) (lf 8523735143)) (node (node (lf 123705863954589) (lf 3383707) (lf 123705863954589) (lf 123705863954589)) (lf 4228358201) (lf 53332555767885) (lf 68727731888189))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453701) (lf 9445746397716005126304)) (node (node (lf 10256524826167014998022) (lf 3391811) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819226791) (lf 16912908412) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 109411845445267746617638954)) (node (node (lf 4093911069) (lf 3359079) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124557991190806554) (lf 139653681234026) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1761367) (lf 140203773485263)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 121510733455517) (lf 2089087)))) (node (node (node (node (lf 873787397950718084) (lf 141304359002337) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 1187857) (lf 3326241) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 15704662122) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668971721) (lf 130307766132933)) (node (node (lf 10330428900450345582600) (lf 3244363) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101716973625493) (lf 136352864600136) (lf 101716973625493) (lf 101716973625493)) (lf 16040845519) (lf 59930565189677)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (lf 103916399665309) (lf 123709622509721) (lf 1007667))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 1474695) (lf 15503532199) (lf 15503532199)) (lf 8412634141899923931268) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3506473) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515577) (lf 128657222615126) (lf 1515577) (lf 1515577)) (lf 1008921229322158224) (lf 139104127590605)) (node (node (lf 14966841503) (lf 3539321) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 9150593986187843240088) (lf 136904768684216))) (node (node (node (lf 368645) (lf 3162383) (lf 368645) (lf 368645)) (node (lf 10920724715757726105608) (lf 15436144742) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 127007083520195) (lf 1585320401457348640)) (node (node (lf 117108525703317) (lf 3277117) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 7315628109) (lf 128108474212521)) (node (node (lf 120409073885339) (lf 3408225) (lf 120409073885339) (lf 120409073885339)) (node (lf 1116994424494424216) (lf 139653010145376) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1531274456545656852) (lf 8523735087)) (node (node (lf 1008894837821505680) (lf 3506559) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228325409) (lf 68725987057693) (lf 1711436586065559612))) (node (node (node (lf 385041) (lf 3277079) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 12483436602) (lf 1400875) (lf 1400875)) (lf 12101424440460528091144) (lf 7181475939)) (node (node (lf 14429659287) (lf 3178821) (lf 14429659287) (lf 14429659287)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (lf 7449747535) (lf 131407546245323)) (node (node (lf 6241624093) (lf 3506535) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 188022797295638) (lf 1144045712696983758)) (node (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 6644359235) (lf 139103322218709) (lf 1720444884832075870))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x24d442088b91222097c654c48113ee113c11f8a1a994f208c4f689e5005200941e883d3013a18d4409877b0eee144c50d8a1f0cf219dc34285a90b6617545038a030ac2113c49d86b9108e25fa652c635103e204c3a6877b0eee286c50f87ab0d0a26ec5f186b6994703bc64c8ca19446327e64d89fa993b0e0c4ff4c9b869e0cda64cc113192f00a401287ab136a210449a855d141e150c5034c9587221f7a649c8451179307e1a58c1e990b32144fb4c918e8201ea647c25f13ed32362ec8560991726d4644c9cb1391321e42089c90fbd32161a583369907165c3df4c818b2e1ef263fc027004631ec12f8be997d2275263ec23f067131ee3ab880098f316843dc4c1f93ee009c0118c1f04bd311e62388bc98eb1d343634c1981de306463a4c7786a60ce263ac9f7044e31bc4fd4c73926a2104638c9b50f5531be1a5833898db211c49d4c6b8aba31a64b889a11271319e4888c65939624d2631c52f0eae12144008c59121d31861ac87be98bf1d5c3d78c5d9002316e4d98c5993ae275262bc725142d315635a8c53982a26ca628cbe50f59313e4db89b91339313622686b4989719f434c4c49922a311e4d089ba988b27fc3e38a26988331044ea4c43936222c260cc22701de30645118c1d13f530d642588d69833044c01380231832098c60fcc351179306608981c30342052407789ed13ca01744f5800113c60b5c60f89ff029e223c419886110f622bc3d78089136613dc4258977183207445078a1f142630ac1c4829b013a18b40e04c2b93da27941e483c70139307e16b8227034203bc4f689e500ba27ac00089e3183e1f2c5158151111e20cc19e886107a60f4404484f70139307e16b8c2d183e044c0d0805d13d600044f18c29034230ac1f083e70f5e26cc42588d7127e25dc1b787a1185d31064258c3f93661eb2615c2d7185530b60d0805d0002278c6164c3d887212aa61dc917117d30a60448c2910c130e636787b8986f120448bc847122d30d642289bb0f5d30ce39a87f0986316b43dc4c2f88a615ec28586b4985b03e4614887a98570174001800113c608cc4578c299066223c0a84c27928626e44ed4c2588ca1b22485c9b11215307e0d0805d0002307c0a84c239406113c2404c2188a615ea60fc2dd044e044c077805f13d6000c4f1888f112620cc41c886110f622bc4638089051627ec60c8977109626cc60e87af144530761a7833898371b543644c19800600044f180f90466305e22986850ec61ad260ac9d712ed304e277807a9823108434c4c0f8cfa1a5a606c1930c1a139c279870c981720842db87bc97df139c5f74c0985aa0a22603c3f9099e12bc2138c059236270447f4c038d561aa4278843c977f14745df4c018efa147404e4bff853a1c3a5fec67f0e261bd25fdc2390dae1b225fcc0cb17ef07fc1944bf58cfe1c6c3794bcf938e260e4eb8982977f0bec04e44cd977e2d643e48b5f179e13345f9c3cb10352fc611381fc979f2d1c2e78bbf16b21f245af8a5715262d1c5e783cd142a2f0c5f6c29707112fae3a78b5697d3275c45b4be7867a0cd41aa8106899b2efc5ac87c916be13345a3881114ae2a4c5e782f51727173c1c444cd97ce2efc5ac87c916be1f145ae8b471526295c266880d17d214642e9837b0fe513363a68be7177e2d643e48b5f0f8a2d745a3879d152628545488beb09ee150c3bd851916522d5c2e9854902be205c59c881d172626cc42589770d6a11445f687f5070209fc16184cd00f61cfc5aa4bed977e2d643e28bed16b92fbe27487ee97d72efc5ac87c516ba2fac5f6c3a115d92fae5a38a9314ae0e041c182f502ca02725f4c3cf079a02725f3cbbf16b21f145ae8b470bf22a4c50a85fb00f60e8c5f38ba18b920e0a266c713136626d44db884b1082210c4c1896d133a1bdc34a8791099a12bc2108ba097cf2efc5ac87c907962d7a5f2c96d139626d25f1c9a112f92e3e5c7800a97c30f2c1c14bdf8196156a5dfcbbf053a295c50a8bc3168d2f76223852097b7106c34a4bd9908a25c25ebc4210ab12f562bf855b17a72f2c49f4bd189e61c1a5e7c6410c7e02725e5c84b12652f0e2a8854f003d2f062fc807a977f295c5498bc316be2f2c5df870f17822d1c261809d179b0f341c44bcb97862d7c5e083cf07112f261d28b9497872f045498a150f862d745e483870f862d741d28bc297931c345ca83a5070d2f065498a57142a2f040c28b4702ca2f1c5df8b5f0f862f0c5ae8b950e192f1e384870f059e13a403d4bc19782285452b8a93070206dc5e387090e1e13a45e4801f168e057c261807b013a0b3417b81fc979313145a34bc7836e2a4c52b8a1505f602743bb851916be1c343e18b5d168e057c5ca4bc583fe07f25e1ca93142a1f0c5ae8b47074612f403d4bc182ce2d1a5dfc7790eee02725dec8611777019c419885497731d3c35b4bb7905a002a5dac4c50e192ece0058bb180ce20b45d7c9c110a52eb60058929138220b25d5c81d10252e765ce885e9753207440a4ba7927e2e964258ba393661e9a5d0c531173f246c5cec9c112512e6e223857a973325dc35a4b9787960e025cac73d0e7601ea5c9c7a716b52e462108b16971f022441889c310c12e36430808897171f6c5c4c84313992e1e4d389d713652e162038706970708fc3644b81841a0c9a5bfc0e1064d) (ReplayFast.packedGroup 6 0x212c66bc93f0af532ce3ed8caf98b2271a655c6db0daa33da653c7110f2d329611383389947185c64e8c97984e15ea647c9b9128532364eb893e98ff14bc49b8cdd0cb931ee1138c1c98c70c34131493b982a25aa000c00114460d1449d4c4590ca26544714c378a6a13d246ec9c311b9255e3428953889e1ad249dc001192e288a46bc4fd19ad21a64e08952907f00a40128c8c9073022441f88688c47219441c89570c4500060778ca7000227ec46b8c37183a089c01280231956284c49d8845110e33e249dc8bd122a323a46bc9fb13ca008464d8c1d069e3294513881d14561f2c4ff8a0f07420c8c463c1f7178509661f8878d0cc50006653800101de096461b88c713f523462978662918f231c64d8c1d044e0ed41a089f7047e286c4688a13104216a45158a0718f62f2c65848d1876a2344513881d1456327463189d51406212c2d68933029d23461da88d113fe0e4449d8a070b5a280c2278c451096235c4bb83710f421ae2622c02900463112468c3b50052008c1e58a2b193a2754425890f126632c44688a06918f231c4fd49eb82261ffa463c33f0f7e3074463834113ed231e014802319761b5c50189eb1435223e4bb89d7121d09660778ca704b2223c0e88a1319d627ea447c0250046047c4438845117a24546764259804e008c67e8a131046289c44789fb193630741a788c7076a089c2d48a07195e32c41c583e7126a24e41918841108a22e44b88259194627da463c8211456208c5138029004e008c64d8c1d069e1efc1da8227196627dc12f8c7f1172286c42086cf12da231a447c0250046047c4418885110e21044218845126a23b445e89fb111e33ea67eccfd0f6a07440118025023e221442188ed1102212c4ea8337076a0fb464e8a2b103a0f2c513839113fd33f60e88023004a047c4438845117a221442188ed13f633ee0138023193630741a783b5044e1efc1f6838b04be0c8c13389f699f3074408f4cf7943633d450b4cc1926a272c4af4c638052008c6314ca79982282a64fc34f0f7d31164878480985b0e843fa4c2982ce0e22460c849118122ee3b587fe911b26e445d411398b225aa02ec1bf05ee0f52000c0ef004a008c0d08113185230b40008c9f14450006653888d105e236c02e8341186e27ec4fb8c1d193608fc1138a1b000228ac1e5881d188900061da87cb0f860004513882314260da63ab8617100d01760a4805f00ba0094011811f110a210c47689fb19360ed41f6838b06d227fc1cd8be10f8628aa668cc6b182130a60898c2919a2288a67ac029004e312a679c4390d4d33460128023193f0d146684c2981de30a41da8c9e985330b408981a101de30a261bc33f0052008c1a089fb13ee307411f87bb14361b8450189eb93d6113c61b897e985330a44f28021068227ec4fb8c1d046e2f0c507493b8bb224ec6584cf1971224da677c44f18571d5c611c67d0d6927ae113823f0dc21b7450d8a03142e113c4f1c67d0d7123462d68c22918f285c392869c911f16a40a7ccb1140d000e33e87570d6d00064ea884b11d201744f5800113c627fc0a78c2b111a223c44984f7105e20cc41c88db10c2231c044876d00060c141f7428d889e15ea001c9dd108a23444ea884b12d627ec19f805f00ba00a4013800307160f8c1cd832305ce086c1468a170d0a1c6c34d4c29804a008c08f8881110a221c4258843108a275447688bd122a30a4676cc8f13f532a611f86c6991f00a40138023183a0d3c11387bb191e097c6548a0299d730741138caa993b185c4014c2982920fb41f88c29145620745138c9d07220f2c4ff4c2980ba27ac00089e31006200430f82db185133a63218ce78ef6204a672c4650d89338e11f8c6e99c331644ae4cdf85ee027266ec84312c124ee49d87df108e27425e5cbcb13a9336e1a787bc99b3186c3318cd789fe1ffa647c02700461b846474cd598821ffa669c9cb12d933463d5811f199f26f4666c9671111332e232859099930e2c1c14cc7908626da662c9c11119330e4db89b911d933062a48a0e997f23b465ec843136e1ea265dc6e118c132e6401850b100132de1f685d507161fca64ec38b07223272656c9c3111d329e02e800102a1328e013823f0436286c50b8c998e4a303a642c7ab18b6200a60fc57b0a121ffa60cc75d0ffd044e6168c190226070c0a480ef03a2284c6428c991446328c60f4c99993e32b46538c991455328e6518cad944e32963e387c313fe0f2c5154ca393da279464c8a2b07a20f4c652809c99331f2c3e489ff141e287c61585f10c52130c2e94c1f93f6307c19b4c859832044c0778c9907c23212650c3a1070532161da8c850f563282642c3b5004e008c4dd8845117a096464289fa9933328c0e88a13185a306408981a101de32645118cad144e32dc65589fa996f284c4fd88211456052402e89eb0002278c60e834f195e0e2c1c883e713fe053c6158387111e13dc13f883310c202243af880105ce27744d088d0995f20845158027004632bc6588a070b521efc65989f704be0c3465ac8bd07d621144774cb3904228ac11f86dd0dc2286c50b8a0318f6113c33e89dd17c61ae2658c029004a1572657c933126a24dc42588411086275447589cd10020fac3c587dc995b03bc4fd8823195700a40138025004630741a787bd0b5216cc5038a030aba)) (q (ReplayFast.packedGroup 6 0x29ec1c5833f0f5a26ec4228915136e210c4768201040a25b433f8d9b154e0e8453f87cd1b3e2ec433f8a2f13da027c0e881cd1526169c54180470e392ec618683f2917b1adc54d4833869a29ea416ca7b03fe20cc194471d882a002c416882f10a6019c38e8889883e1a5220ac41508921202419c5670b2920c653d81ff0646165407c8d91154635dc53b89c913522a7c1c58d9d10622a9c3e2871b0fc520c60ff8a7b0aee2dfc53983470f5a26f442388891376211448a88bd040219fc51789ed013e022c51983a114fe1f346cf8da31526169c5418047064e032c06d811f0236041c0cd8bb10892112c0058831067220cc113886104c20c040444bb1808e120424184d51761368e0ff8dac9b3b0e2c6bb8a7714f616546c88aa3139226a44b68a9f0cfe36741d08a7f06861f343d689bd108e22246cf8d8514f607fc26d8327019603845d88a729b3f0c5c3d14d9d9b3a2a7a5d8c3470402081451789ed013e369c54985a71506011c20a811f001607345d845959b222a8c07c8d7714ee29ec1008205135225b449a81ff153e01a44f88a871b5216545498db31b460c9c191842101960e2c541855b0b6a29cc073834701621eb44db89bd1086211c47688891b3d36ce54f89351aee29dc102820114f625b454381ff00d227c41a68a731b6a36cc6ae83289b6b36a42ac855b0836364a6d9ca9f03fe24d44b689c91aee29dc102820114f6364455180f90cfe26a45438da90b2a0cfc6d98aa7074229fc3e687a3062e0e2c1a68a730f5a26f44238889136e210c4768d851b3f08041028a2f13da027c20d8557001620b4417885300ce07346cf4db395262a1c6d4867f145e27b404f806913e21f1438d86951a9e106c54185b514e6364c2ad85e300ce214c417882d001602c407383291b2b0e2c6cc4595950e15dc0ff86530b7e16542ad80cb0b330d3419345958cfe28bc4f6809f0bb2176c553806710a620bc416834d1b460c8c20d83a1001629fc18b8d9481f329ec5458599069a2a2c2cc8d911aee27244b681ff153e19fc2ca8a8701f22a9c3e2871b1a9e2a0c2cd8daf952617643ed40f983fe35dc6c88a8b0b32165403489f101f2357606180e6906f17543fa40f992da36446bb81ff151616642ca8a87106e03e45494d558a922a3a41bca9f0cfe357207cca9f12da36445518d7714ee07fc1028a8b0b3216545438da914e60cfc53d8a2f13da027c6aa89b7137a210c42388ed11120ca41c58da7074203340688a7f03a2019c1f683f310a60ee412b882f023a21e407c459594e62a2c53b8aa30aaa16542c98a83152635544db89bd1086211c4768961111220da6d5c7110fe920de023833f14f628bc4f6809f03a2047c08e80cb01660ca41c583ed07e6069418080f910f221f4417883710e2218c06a808902fa14943324599926a36ac53985a30b322a0c54384211b5e36c6065855c9b5f02ac05480ff027936ae6bb8a771b222a8c53d896d03fe2a7c6d5859315260c8c6d6cda11b4f0e2c6d34dab94f607fc33f8a8706460e2c6d08da7152635762cd8d5c9b5319fc38e84230d29369e1a381d10f5e26dc4de8843108e23b44448d9f87e6095c08f4d9192da36446cf4da58baa15626d1c55d1b43032c1934d9f9b0a2a7a6cecaa71b371f146ccc71b0fb936466bb8a7714f60804102893503fe28bc4f6809f00d227c46c88a830b5a16cc2dc8a87152629cc211841b1b26156c2ed806710a620bc416800b0162039c6cbc34f064d36563e687a29b2728bc4f6809f019a03445d94d9194f607fc2108a87069e159c1934d8f8bbe1f6a6c6c38b0645362e40e87ee9b131fbc5534d878b42165c5418421150d361633f8d798e261a526bbcd79153607fc05680a9047e35da6c1c3b5067936064e188309aff07441f94d7d839e2ef65de8088975f019c5d788ac9af70ad415783f29af32a7c33f87130e9e25b40ff80ad01521a546b38aa30f4e26cc42589770d6e089c6bbc275069629ea6b3cd671506108454385970b522a2c5498b99889e14bc3c8899913ae2e626b3c0ad01521b846b348b18112218c41b88b1046135d637e86f509a612ba6b9ca8f1ae3150c5434d6f86b209f26b4c2271ad135b65438d6b8bea2a3a6b4c6b7174b2e944bb4d6786a609f26b2c74d1ac7089c35b4d618be22a3a6afc57f151535765418d5b8e26353a6acc23f0679355e42980669aab0cfc3d64d539a7a1f7a5c5cb8b136d354636c834714ed353e21086949a9b347434a4d4b876a0e026a4cc6b0d29351e2bd855d088e10442524d439a8619da6a2caab1a8718ac5474bb7905e2eda6a0c627151d34fe4de8c6d0ab534f665e89cc9a771a545c5896e9a731f1438a87db1a6f344c4e44d35894a2a0a699c4210d2a34c663485589a5f103c69385c70fdd20161dd88049237270448d43af880e139422143ad875e01d41d64d2d83ee0cc41934d2b847e09ea694c4ed09d61a9a693cbef098d3496277843c9a4713bc2214d21808e047a5e0c5fb1781347e23186c49a3b2f943d34d1b846e0ce268cca070052009468bc55d1a2b24d4689c8411a2326d43d34d0f900634364ed8d0b998e1e9a684c9a11229317662e87a69a0f26ec3d34d058e221a9a681c2450671340663289b499ff281c639cc73196133f6165807a84bb089c12e4cfb86aa1ef267cc35b0f7933b61ad87ba99d7) (ReplayFast.packedGroup 6 0x38763ab8e1b9a1a1ffa70cc65f0fbe385e644895e9c2b02ac05480ff1c270d540a24e118e9e1a1435a4e0f87161c443f84847908e2592705c3b51c161e4a6b6c81d0f361e64388874d0e9e35b454f4e0d876a382e3a6881487b70f6c32f4e098822128a6dfc7c91b7d381e36787869c0b1c4434a4e039bee380666e87a69bff02bc05484650daa16842544dfd8b421efa6fdc7a9154537e61ad8ddb14e537de297865c9beb276c6f9c9b912f537c6065855e9bdf0e0c53f4ded889e212e297857b127e212c4ae865c908f245442389a29bd725044e589a897a715ec5e985589bd305145394de7867e032c69fcd3f0f5537961a281d10f56197c66eccdd136d378e1c587de9bc3111c2514ddf86aa29ca6eec95f1bb7074432f4dd9991a26ca6ebc0cb064a29ea6e8c5c3151d370604580691b5f03240b54da389522a0a6ccc08b1466031c0834d9580d227c406180ea9b1f212c49f857e9adb023c69787069a8f29ec1ac888394ee21161868792908702bc05588210b6619dc54185d517ad03b607680f9153e19fc05780ab15561f244418a930b6616a45418a870842304453d896b12de25c44258843108a24fc4ea89cd127215642ea87511a8e184c33b87b510460c946ca8aa69a8f20242bf8d43876a27ae0778c9a91072aac54f87c901f227aa420c0f9153e220c55587c910822a4c4f5c61713d5210642087b101f22a7c33f868d00da01ac2d985a915062a1c2108c1112e2211449c85590e8e17543f7484191062aac54f87c90f6203e433f80af01562a9c38d869712d625b44b7884b1082210c4ea899b139a368c54987510ffe1f6c30985d50ced220e07c8a9f0cfe220c55387c50e361a5c4b78843139a350c54185ad0b6636bc5434d43953e19fc07c8883154e1c6c34b8971108a24e43d880af0156351c54384210ab217542ec8d43152535ae31586769a8f1ec454f867f01f22a9c38d869712de210c4e6896d1082266c4af87c50b6216a45398a931b1e36643ed85dd1ba1220e07c8a9f0cfe220c4b8884512721ec4346806d00d61d1c3f785d51a8e2a4c2d985a915062f5c5434d478f6201ac346806d0e8e1fbc3298d6d0baa25c442289390f62023c046806d00d215542ac860b08422a0c36a87830b86204a34dc0f9153e19fc346806d00d635ac2d685b3150e2a4c34d87b11b811a6e6b585b914e62a7c6a38dd7103a2a9c38d869a9baf35ac2d68a870b662a4c07c8a9f0cfe1a34036806b1b831c4c34b8971108a24e42ad85d50bb237045534dd5815a02a41a98d2a9a8f35ac2d98a930b5a2a1c54f8aab0f92185c6a38dbf8ea21ffa6a3c0af015227544ed884b108624cc4a18d469ad735ac54149eb8cfe1c4c3a889eb0d2d35ae54f80f91b7e2a1c2d48a930cfe1a34036806b0e8e1c4c34b896b12da212c42089d51336368c54f87130b6229cc34d881d1ad61fba6d1caab0f92368a6e6c6130e9a204a6dfc67f1ba903b607c8a9f0cfe032c0768a731b9a2a1c6df85b9150637562108cd09ba734746084dbf9b7e2a8a6d9c67f1b65373633f85b1154636ce3d389b5108225b4441c7130d2d214e1c587f481db032c07c8db301da373434d8aa2905f0d643dd469b953e19fc07c869b15262a9c3e2869712da25bc42088431106257c4cd89cd1b321f6c0bf85d90bba2a1c2d68a83145e27b404f852f122a1e4416d82b10ea6019c429882f10be07441f180890232069c3314dd1953e28bc4f6809f0a5e24543c882db05621d343a9875100ce2aac429882f1026217c30980890392198a6e7c0ad01520cfc6954dcd953e19fc6e5cd1d0d2d37263d78be50d2d2e1e3d18b870f59371e12286cc9b8b09143644dc38be21fca2b7c1d111a103b607681090d1a01b4035806913e21d1c2b787f49b7f34746dccdb301f22a7c6dac67f0d2d36ce3898a9e81db2a7c38980ec9abb156c54340ed81da2a8c07c8a9f0cfe1a5c4b68841136a31ae1a287ac91e7353c2108c6a81db042403489f101da2a2c2cb8d5c81db2a7c38980ec8adf15bc6ae40ed819603e454f867f01da1a6c54940ed82120e2c6d980ed1b69212642488f281db2a7c03489f10f9a29fc1d0856701d936d61c58db3021203e454f867f1b7236d44ea884b12d61a5a6dcc653071636cc2bb868d00da01ac6dc8dbf0b7a15bc6e0c7470fdd36fe3db808d146601a44f885ad0dc21b540738019017e092419c4db99b721eea6dec7610d6936e618e8a7a9b6b207455587511b3936ce07c8a9f0cfe2a9c38d8d9b139a210c4b786969b3b185c3ff47e38bb21f8c2ad469b8b6616a45418a87084231ac34d40f9953e03e44208883117223ac4bc8831154636cc6ce47e399e21f8a6cec67f03fe367453d8db5019636e453985b10b722a1c54184210aba24e442289711af136e653b8db5019607fc1a08da701de0c8c1c58c1d066e089c1da8db9022236ee18682609b730d0408f825707d136de1a0811e9b6b07fc1934db390622a8c6d6c34f14f5369e08d8119008e074454185b31525368e38987510f221ffc2978617150616845454d9f849a1e4a6cec0ad015209d413e82270dae2ee454d4b89971225ba6c8c34f064535de5498d138a5e1e4248ac52f0f3520c668980f8905b113c35c471d815a02a411f82748b2b1d8435b40f9953e26a44e48d7714ee364455180f90b2a20c4416883314e6))) (q (q (ReplayFast.packedGroup 6 0x3a7e3e187da8c1b2a3c2a1860c9c6b1c44714c30d0f35370634a896d13962f9e4cd8844908702bc0548447089e38d2337c67d1c8118365538ea501da2a6c6e880af015601a403685d5150e184430686790b6e16cc5398a83089e19bc54b8843118e1aec35a82270f3a1a1c3448be7139625042c080ef183a29ea69ac3b506752f9e49a89c90ab2156c3ed841d0e5a364a463c74d0eae204c5554843811a28cc4bc897d1396268449a89450ab6160406580ef14f630741a787bb064e1b7410a82488cdf10842ac8939134225c4747460d9d4a03b454d8577015e02a4519808f0baa19bc4108aab0f86183454187e1152e19f43928e9f0fb6111c4e684a3137210444b786948fc31b6c25584a9085e11ca306c0ed15362aac3ab87c31d4a2a3c2ea844f1d3e2a5c30689d71266271c2ac87db08221c4435385c71c51183649f897713aa160435d880101de089c6c140ed81da37446e0860d01da2a3c6e089f114662f0c2e385c91d5229fc46385f500da153c221855110862a4c75287e10aee022c2ea8aab0c2e1f2c69a8803076a09145f34d35815e02a44ed89d51372275c4a1895d0af637dc2238d349d530a7438687ed070d37064218a8f00d201b46e048c781da1f844218a93151e3a944f88a330baa3aa455385f50e6a2a1c35386a90822156449989d7127e3aac3b88aab0c2e15ec22388c70d913aae46386c69d53210c547806900da1f446e04e718b5a39c2421c7e101da2a3c6e880af015227c403685d50be217b45538a8710862aac3e18eab150616cc25484ab08be10442218cf11d513aae6e880ed151e210c55585f1154e1f0c2f68a870fc217547538eab152d3aa64f88a331d513aae3e189f114663aac49b89b9139a3aa63ed87110d523aa453d4eab93e228cc2ac84111d5629ea753c725084239b63ed8cf199e215626d1c9b9126d210e4108e908fc32a3c2ea86cf0daa2a5c54187e1154e1c944218a930bda2a1c6bfc4210ab224dc49c89b9134227344b8869511071e743ed48438fc201b454780690ca63702420c7c31cd91f8636a8a830d9e2a5c0768ea5151e37442ea85f10bea2a4c54384210ab224d44e5895f0ac6183640e8e908ac72aac30b8df681db2a3c2ea8a9f01da1b3c36a8a97150619fc38985630bea34cc543456d98d21a522b1c7130cfe2a9c3e28a8f0baa1f6c4e689b912de1a542108d7081db03b43dc8a9f01da158c55387150f8a3a9454785d50ada2a1c2f68a930f7e0cfc420860d14fe0e443f089c9139623ac6ea835514ee29cc1868d7e90832a4c55387150f8a2aac30b8cb31b7d15b654f80ed0ac62a9c38a806d0f8a01a42ea85550c221f6c41089cf155626843a8899f1baa220a2b1cea5151e02bc05485d50be22a4c3dc881d15561d443e486170ffe276c4ea89b913ae250c4ae857b1bee111c6d140ed9d4a2104753806900da03b433785630c2103b67538a9f1ba201ac03687bb0e9203b44098a8f154e3744035806913e228cc036856d150e18442d98843152e1a9c354843d1d520074202821f04ca1b22421cdb918d2210a2b6c5d50ada1a9c54b8e43171236e2756c9b912dd03b6036806b1d4e1d24752808d00d2023c3c286c51d5a18442b680ec9d5b3a942bb8a33011e16cc236840501db1a9c0768a969d4f3a9454788410be22a4c54f808d011e3a9c40e8aab0f0a185c3a887c90d8a1ffc2238c969d4f3a944208ea69d571aac754c21517853a9e6d687ba90831b3c4208a969d4b2a3c2a48a8a9d4726e44424e999d322772750c30d07e13a7e3e18725185638c43ed49139372244a74ec1770cbd3a6e1948a7a9d332f8c35a4e9784361ab274ac7c910013a4e3c683f09d231dc44094e8f8cfa1c946a74e8d88421582736c9cb1cd93a2e2108a969cef39dc54d4e898d6a3a1e3a78a9e9d0b14bc0e886649d0715ec35a8e8197c6251273fce6711dd39f619f83ed07d607441868a7306ba29da73dcc2b1bea200a73ccdf50ffd39de3ab86b49ceb0ed419a4e738d9e1b1a738c6db187939be7288a9a9cdb27243ed4def876a0eec6f74e6b9bb21eba61ec0af015230f2734c7991ccf26844cf4e65889e398e297847c9a5f01ac034808f103a1fc440b8cdb07560de4697870c9cc3023404787e70e6a30e43c14e5f828e29ca72ec7a71a0334042ac4e5b9c6e15ea72cc21b0da61aaa72bc3bb10013956409874d1b722a6c729c44f184536e63b88db89ca31d5c2278e4f992e1ffa726c019003a154a707cdd110260234035808f019629ec1a78325064e1eec3f682150d9e34bc14f870d0f0536d670783ea90632a7c38988311b69218e43180889c97113c2c04c5598aa1e9a724cce10cbd373e1a38dcf14ed391e3328e4592ce2592306c3cb0c19390e3e287150fb538d62518a829b83150c3084bcf979e1bd2306c60d070617246e0460f99161f92306c7eb0c1a20845518e3500da01a43078aa70baa28cc4f88bc30b920e2414e8d39153d390639286948c1b01a403687eb0c22150c3064e3f815602a41ad85b11c4d38f62a18a8e992b1f1c64a4e3b81de15fa71cc3cb102938de646895c9c6b17b45474e338f522e2e3928b8a9c6330544e34e2f8f2238b64ea8e2b93ae2662714c08f011a1c443928715152e2a7c36787870e0d389e07081469c4b32bc3ef4e238fb632bc3ff4e2197161ea270fc39114fd) (ReplayFast.packedGroup 6 0x206a774c74d10353b9e76787a69dcb14e43394ee38ec21ffa5cecb9d01113b8614e83809dbf1c545974edd8d2e1e4c35b81ff1db70bfc11382749db31b743dd4ed78f861c943ee4ed58e4a3b32715c79112ef38ac4bb4ed38dc237f2768c6e10f7d3b3e6c789b29d9b1e4c3ee8ecb9912266a764c4370d4d3b1e1c48381030a2f1a762c08910be2132761c7110f351d1639a87088e871d0c03c87449d831f145fe49079382241a75fc6970d3a1a042124ebd847e0cd24bdc9b912f61ada75dc24506793ae603b80750e8d3ade23186c89d6b113c3d38dd90b053a764e689610bbe3a743ef4eb38c42200a74cc79f0f423a644004eaf861a0eec1f54daf87020e1c1e48dae9d570f245df4e7d8c12181c03d4e618c06181403d4e5b8c2a198c72ac4fb0af5383e03b8079075537e60df83d49bd714bc3a787150f21369e3d48c530d7135b61938323031e039a6b3c3911611300e60180310d5534ce33e8d32935326a43d14d2f9a5e1a526a3c20f0d51337e0208cde9a5f108458a4cd794a602725e1ca6701392e9e3228ba187a6205a5c5c5d3081e13224dbc67d0cfe2daa42fc9c110bd264620384c892fb2d3c2d68b1492771ad449d869492e31e8c6f5857a92df150c5a84935953624d4555810b154e03b45518a971ba2175442a87c70f8a29fc54f896d8ee22fca4b2c82b102524fe3e18854926b042c55387c301da2a8c54b85d510ab2e2c3d347e193822642085ca970fc237440768aa3151e17c45498a9b1d4a17d45438577015e02a42ea87a71cba21544da89b7136610442108a730b7e272c4dc89d71506128c255893511da24fc22386bf0db2156c2c0857b14ee042c08786171556206c43fc3b51d41215654d8ea5151e17d454380ed0be22a4c55180af015602a42ea87a71cba26d44db89b30822108420d89cb1372275c541896d126a258449f855b019621fc30b8aab10aa128c09f8447110921fe0848a2f13da15ec2bf865d0cbe02cc27d817508ae24244e1887301a5215654780ed15463744418877110261f9c2e387068fc33a9454785f5150e15dc07685f115262a8c54b8a2f013e175433e87e10b7e042442a87a7136a26ec4d989cb1342275c49a897d127e156c35a8c2f0d7216042bd82e301661864430c08901ee21944ca887e90ab03b45518ba70baa3a940768a8f0be22a4c2fa8577150e374455187e10b7e16ec2238a971cba108c05480af082212943d389b5139624d42ad8965155626ec4d0897d08a619f435886e512de15fc30c88550d6e089c05680a913e228cc53d835704ea08345e1485581961e9c4db89b912c223b44dd89a1133e26d44e5896d145e027c4f6874d0eb6022443089c310aa25c433287890f1a303c0ff8ba100ce05ec1f98a7b067e0c9a5d0c2b507de27561da881a92e3027c4f68659039e019c394830b0f3525be06580ab015203bc1a8813c92cb032c35880ab0152185c2bf80ef027a0d4437249438ab231a434c47e1952e1f84543488581de16023f0c6b10aee02bc0548a33011e397420884211506128c2a784728c1b0f2c19e456393ae210c66b40ed81da2a6c2b18a970cfa22147528a8f0c1a17d454385f1152602344f8808f00da175453d87e115561e1c30b87571d0627544218dbf08862a7c5c287e719b51f8640e8cda8ac722147528a8f0c1a17c454980ed153615dc05780a91466023c2ea87e11506113c4a18aab0ac6185c72d4943910a18340768dd1011a023c5d587831cc234ba463c42108fa319c2ac48858c1a2e8440e8a8f1ba2205c1da80ed1536231c2ea8ea50be22a4c2fa8a871d5622144bc897712f6272c4eb89b912da24d44cc88e91ada2a5c33e855908422a0c2dc8a7314f637e41c587f10e22351c34b893783fe0c8a442ca8f0c1a17c45498ba1103a374440b83b501da2a6c46385d51d4a17d45438eab110a24d449b8939139626e44d088eb133635b44b88a970cfa395454185b914e637e41c587f10e221a5c34a879303fe0c346b38a76910b2a3c30685f115262e8440e8dd1102e0ed40768a9b118e175475285f5150e3aac6d389b912de250c442857b089e2a0c2dc8a7303a2197c4b2896711e237e41c587f114f61c4439a834f06462a5c6ebc1ff181d369e40e80af015223b46b68a970cfa1ad42ac855b088e113c2088a830b72129453987b71bf20e2c6eb4d6d933a23b440e87350fe20e2c73e87bb0db61b745418a770a5e0c346b64885951e18342ea85f5150e15642088a8f0c1a17c45498dd11d4a03b454d85f5150e17547558ba1103a231c7578a830b7229cc0e8888512de02bc0548e0f088e11442bc84a50db61b8454b8a770cfa108c1a08da70d6e047411582511b263ac639486969c1f374454780ed1536183440e88c7102e17d454385d50d6a19f42ad8a970796383a757c94312de207440b806b00d2113c72a85810d762a5c07782270e6a1fc41e58c1d075537e60e88e7d07da1eec1a086e114ed2e8653d8ea501da2a6c3068a8f0bea2a1c55585f11526185c3ab85d513aa1ffc40387cb076a29fc1d08ba093ab02ac05489db13aa26e44eb8937128625742ad857f0cbe37e4065810b01de04f45394eab953602340478a9f0f061d3c5d58aab0f92185c3ff89db13aa26e44eb8937128625742bf85630cbe2a0c2dc8a730216156a754c7c50e361f6a6cec7c31b39)) (q (ReplayFast.packedGroup 6 0x21cc0694f7786862b227bac9b318b23dce1dd88029ee31f2c5804f6f96a62d1c7b6c617166d3dae147870a9ed3144428d84a89ecf0e441f54f65853a3b1a7b1c52d0a522ef27b0c1b902d53d7e1a3804704c53d7621d86ac9eb70bd417c81fc9eb3090c3664f578136145c38789c3053d3d563e387c516113d4e288853e9ea3146c2394f4f8f8a2d322cac6850b292fae5f58b770e362da2786cb7716e23bf63a786f297d72ddc5338b6894df26dc38d869494d70e446cd4a678cfe1a52531c52f008e120a52fc51f0f0e296e04b864e8c9700bc01683268c8f192c04c864694af0254048864e94a71f1c3e18b0e949f06f40834a4b97d62d6202ac0a900a9291e38a872516c5290e3e38b00947f03840a049e9803227a251dc7c70fb61c945774a378d8e1b3424786ea946700fc020833a946301dc0b44a298086010436649f98e0e270c3a549b983f226e24f8c355155d27a606d89e5864e0c94165822093af16b44e5c6d50f7d271636d87be93871c1c161870e938307441a083f293730afc10f49b1840a303a4d7c8211e19007e506801e935b28244d649ab945226aa4d4ca151351269e51289a6934328b44d04995944226524b3ca0512cd25664fe8958929b27d44a64947943a251a497ca19125d249e4fc8926924b280449249219422248204ec9f1013924764f8891c91fb27bc47e403d805600f2019c9e70065239e01088e685d300bc77e42bd85d20af202ac02b00a90146015805080a700ac029404b8142012a024c0a100910136050804c809700d40254049806a0122026c035009902764f4809c802f005c04e4015802a0272009c0130139007e527801e935b292c00f49ab94d6007a4d4ca57003d269e533801e934329bc00f499594c6007a4b3ca47003d256651f801e929b28dc00f494794be007a497ca5b003d249e51d801e924b290c00f492194a6007a48eca33003d23f6518801e8127024c00f40918122007a021c043003d0106020801e807b00f400f40338066007a473c9e5003d025604a801e807f00fc00f406791ce019a005c8e70015227e473889e9157239c45548b591ce22d2044c959011120ee4ac883a91f725644904859932a216241ec995107923e64ca892e906b26c441a48d593622352453c9b1114d21f64d8887c90eb26c443a48519362214247bc9c3129923d64e1891c918b270c46248a593862292439c9c310e523864e088e09187270446148ad938222b243cc9c110f123364dc88cc90db26e443640bd937202f246cc9cb135122564e5889490df272c43748679396219a0fac9cb03e9234e4e588d89197275c465486591ea2192445c8f5111521ae4b3886a90bb259c42e48cf92ce251a270c9a109c1100e4d084028577268415d47cf938a1f3a3d1c9af0f4523364d587a29197269c3d148a1935a1e8a270c92709c1225649284e0880723ec201486f91ee100a436c8f9080521ae47e84028633234c18c42e7919e0b9a15dc8cd0575219e46582ba83eb22840fa41ab912a06aa05ec86b0179219643780bc90bb21b405e408990ce022242cc8650111019e42e806690af215c033483d90b2019a005c83d001520ee41d800a906b20d4005493b8cfa24ea6d3c67d1b4d20163e588049e9b1d3c4ab47c186ba1f02755c0431d553ade3688eb69ddf0d747774c01808630020e9c0a303a5035601280d48413009c1044207804e081a07bc03701ed08c601c8230846700e411944558076115222cc03b08b1115e01d8456884f00a42134c078052301a212c029084910a601484288a63029c298404b8046012a024c02300910136011804c81a700940694f4b8f8620025fac7c517e93d2636d8dfc9dfb0afc77e42bd815a0af270ac5a51c2934960188d249bab1b5c6ea4d238062348a29fc0af0a7d11ce021847288db010c2364471808611c2237c04308dd1106018844080ab00f402a453d815e14f229dc0af0a75039601680e481d300b407440e7805a039a075c02d01d50c460568310862702b418941dd815607720f0c0ab03c1014601e805083c702ac0f14053807a014a604c2a718112efe0218bbe820f00fc083443d806210f2187c0ad061d0896017822483bf02ac0ef424980820922221c031088510fe018843e888b00c42224223805e088a110c02f0441087e017821e932313944c843af80620eba7a3c6dd0f7d0af615e830e9e8b064c3088f4380f20eca7a0c4c30e193cfe23586cc9e7b38b44004f3b89861c1a79cc4770f213cde26187730e0d3cd626185209e6710143644989934226224e4c9c90f553cc602781469e5f089c22386c89e5b1c043544f2b84321aa24c2c9cb13093ca621b86ae939327244da4f2783720e0a792cb950fe13c8e14a838090bf217c0444f2185860a8278fc5230cc53c7630e88028c47188c044485b80ce256442d4f1b8f263c66685899c9e2f1c443564f158f8a3c4e38a87dc9e2314bc7178d9c933f198c4cf89a112c53c3e64489409e1b16743de4f0b87163b32784ccaf1c853c1e3e187dc988b31140444d819b02002a481c9b112053c163a687929e0724ac480c9c312013c0637087ba9dff1c4c59747c18dc216e43e04efd83f2088a77dc04f02793be60fd83809def1d3422386c49deb3674779ce2d0f253bc632d879a9ddf013c2dc81449393272c4e487dc9ddb0afc1c04eeb8ee2) (q (ReplayFast.packedGroup 6 0x21143cc824f0e52312c1fb90ef03960fbc1c78d57176e43c618b88cca1df14a41168f631fae0e3c0a5831706e1427e1dd87cb1006278442489dd1cce2b241868a79147a27ec1f583f1071e0e340e5909f0a5e24543cc87110e9a1d7c3a887570eba2bcc5788b8d0e122eec4dc872715de1b3c354509f87761f2c40189e110922b2418683f103960fac1c6838f21d62abc4ee8e6713b6223453c8a3d13f62b9484f87990a5a3d8c5dd884f0096098411689f113962bc284fca79147a27ec3af875d213e2e3485d8aef177643b6393879aa1d70d040e883f0a1d32ba4873c54915d543963948792a1c71a2411586b6a13f1d343a8875715e62bc439a86d1213e1c22870c3bb20d9437e3688cf2a1bb0a2c1b750dba18a2cd286cc44f08f9435e4288856a1ab0edc1dc8b8ea1a742e423e50d18cba067c33250cf8a5a13743c84cb7905232da866c68b1069432e0e7817d0cbd4326224857aa18f19f45b850c58a862d4a848d09103a51bc60f986f0a18716e44e250c18d521ab436d843ca07340e4528507ba0f62a3285fc3090e5a1e4a85ec0a50f3142ee0538f62a173323448750b78b2e42d636787bea1671cc45dd50b18daa3392857c0ff0b4a05124e5c5b91395384e07f85a51c2542b62dc86d521570d543df43ff87fe115a854c52f0f31429e287853c816b02d41bb50a58a922d0a851c6ad214326e4386509f93721aa284ec52d0cb9426e5b9867f16c942662978df702f2198a843c543210d425e29587170f2142561c58daaa127011c240509190b22272847c66309ae197a846c2470d99422e1208334a1131b145b050878a823dba842c6d119c9420e341868109be2eca840c7350fe941fe7bb87aaa0fb3f945c6507b8a922a2283cc7350d5941de12a86baa0eb09fc3844f738f963dca81cc549149932de5758cb706c2294c57c90391de13e763af8f9ca0e70f0c1e08b8ca0e31cc44d85069877641ba0a8c36f06e60c5c0a8503995d62bb41dd90692072271a837c39120db07441f6506b94f6004c00b801512b141a657685d91929419e3d59065936a322464a50639fae1ada830c5d9164d417e4e68cc720bb1eac5a7505b8eae2cb20d0c1a10172054282cc1a5033a047282bc1a90c2a2e322f2c5e5107a253a82ac015124d414e00a89a6a0a32744722865e90f321e407b504f97121f72826c0b30afd412e3b08b6c8a4b149433146f18de20a2a824c0250046000408d50478a862a12822c485150140ee05c857ea06f2f8c4504c1f8c3e307a7d6c5090af5325e30f8c97117532de5758af9196e3bc62a18ae6996f2bdc3e58aed159240ec57a83bb1f5a2bbc65b833f06822abc7f187bd15d216e464e8ae513b627744f084211b46399c4248ef10ab136d63f987ef1c1e0b3c3a34cb78f9640dc40189df13c239144248db515d23f8c55781d1196e197a6dac7cb206e200c4ed89dd1cce278442489df1c8a323c4468a79147a27ec2bd84471b6a4114102830d0ebe0fac1f8838f03963bc47b1865ca08b1d34186875704b62bc411386cca087108c5de4db5861a36d442250418eae2bc281fc75115e54016068811e9f5b1f2c53d89fd15da40f41c58fad206e401440150378c2e40da7d6caed06822abc7c38fe315d2185c64e8fad192d40f63f987f10e822f0281dc7cb15da0eec3d389b32073316464e90378a922ba281ac1d1155d40ce257903191ea2e32817c6830d023602816c6170afd40ae3a88b58a0533e8c2348c02882f217c5c68863106a355c7f28416a04f07ec14f50098b724022812c4c30e1d408e210855ca04302840528262a03f08cc12d501d85b60b8c12d501b90be2e346ab8fe50846158220bc4170ab140662a48b40a02f1044356501592be37da809ca731c2a2a2a808c4210d39403e2a48b3aa01b286439a87511441402e3a88b62a0131b6c3dc5007844e1652802c9e1200721247e650018b723e427ffc1cb07d93ff62ed81cf0cbd3fee00b801300813fe602382609fef1bd426986fc9feb02d40a84ff3918a2e327f8c7390d593fbe02384849fdb1c9c29687909fd71cd46df8a9e997b3ddc65e4fe98a862cd27f3c75716ad3f962ed85d717753f8e2d28cfa9fc307e43564fdf8a5e3efa7eec52f0ea21e427edca9914ba2ef27ecc68511b13f5e116822b171d3f5642f88fe9fa71e9c5a74fd188223f3e35586a7059a087a7e6c30d07d53f2e07f83369f93098c13081e704653f1e18689c09f8b26647df4d278e6a349c73e87ee9f8714bc4ee8fc19cce3efe18687989f7b14bc58e4d278e821fc416582c10d5a1c2438684330a32349a7ddc91b1aad3bde2bd8ef70ffd3ee667589b29f6f391432e4fb5882207fc3554fb38326182a7d8ce5116953ebe42489e09f5b1b3c36d8af1089e2b927d5c6851f53113c7414fa78d9e1b6c58d4fa58a3a11b27d1c6cf0d893e865918f9f861a24527cec3030f310aee1e183c117790a0e102838d060e0a0c15d4ef18baa1fcc3f7838b0e220c3477883ee9f3716c467d4f9981de0cda7cbcd811f2b21ec07b4f9390ea215a7c8c6d50f713e3e05380a30cc53e3617d877707a6335e5478cd69f17109c00589049f1316e467d471f8cfa19fc5a5877116990aee38f82ba9f0f0d543dd4f858f962d4a7c1c22704c13e0601d850108ae002c4864f7f8bae3df621185589ef720d448f4f79971a) (ReplayFast.packedGroup 6 0x1be037800d0b9e3d828fec2270679238e018802f1e2e0044007800d23e6249c8fb87a9137e21244dd8e67136a322418689ef13ce47ac3c983f307d61d3c3ab87590eb606744ca885921ea238c4d583c50f8e1f728fdc7c50fbd47e619a833d01fe0d7a8fbc33f0c9547d6008800f001a1f243e1899521ea26aa8f9c00f001a00444ac802d005e47c61a58326a3df22bc11851ed85c247b25d7cbaf046147b616b83eaa3d727f4016802f22c547a63c783f2a3cf00b401791e587420ca27ecc7c51fb1027631a809ca3c727bc4f380210d721adc2848b8d1776108c34a91e189be15628efc3cd0701477615783eaa3b70a6c1c451d9a1ae01228ebc5070d6947561788708a01b00c4017900c979b0a6c5e651d385420e1a8e8c7ab19860fb28e7c61f089615ea8e6c7511d29420e4f789e70042156434e90830d31472e41e894f0bd1472636b87bea327464c40151bd8022003c00691bc8a4b185429251c785ea0e228e2c7250fc91d9e3b3885ea387107c26b847c9bb337642c051c18022003c0068a15237b46f449051b7a36e26b246fc83d11bd46fe2f087daa37b0044007800d0bb2150c4d651bb85ba217a282c50523730fe425751b78a862482877c7c721dd192e32589fca36b232c5d151b38c26206a8d8c75d0c3e201a8d7c3f102ee0faa8d6c81f102546ae26a84d70ab146a68d383ed02f205d42ad51a782fe46960bd855aa34742541f5500d9432403435651a18eba186c3ff519f8e9a201a727c61f1c9d46763158816a33734dc3ee519985c60adc5de519785361c228cac011001e00343158920a32732e43114e578f96395a8c8cc890fb6319446c868f0ab1027631b809ca31f07441f688ed198e31aa8c6c6810d062eda8c5c27904fa0bac18751899cce1e4a8c3c5a5230b0d743de5183861a096a8c0c30d22ff1f0c3ab8ecca2fb1a043418bb2a2f7070c8bcc6770f6219ca8bbc78f04c545d60a38143035e077a8b9c6c70d9a1b542364e179c2e1f928b8c3d1102945be211841b176519a646589c683c7078c0ee86690362205a8b6c1b303bd45ae39883970fc945a639c873700f5459e1ad916581c20c928b1c38b065145862c08e810d71457e22780470d72223e4478482a2bb10348adc50f08e545662288453171d455e1d383a900f5304e3f887ef074e0ea46094cfd8fe21fbc354819319f945561da8382a2a30b2c8a85153880a11ca8a8c1850765453e1c182c1071145363c8914b989e1ea28a4c2dd03da0a228a3c383070e0bcc790514584361aa26e0c67f0ea237028a1ccd3133545061cc81cd07e544fe3ee87db07320e5c26b909ea27b20147168844a27719c433d81b303b944e61a78c1d066a02fc1e48106a26f133c212513584361ce439b8323064e063c03d51338f8e44b62668b029e732a4c00a8013135132de3e187250cfa1d5c65b88011e721ad44bc8df3191226743ee83d90f253ce63ab87c3196e200489683b50ffe19f43928f39133a266c7568df3198e3224607869519ea000c3ed87dd044e136c0bf82b5225e1e9c5508a7922630d3c19a512f807644c279cc7c30eae32dc3ff85071e7200ec400912d035219f439290bd0f22217c41c8929121a44bc34a8bd9139e1f6c26b86550a6144be28383f709aa115430b8530996f1d5c33e87c30e4a276c4ec89dd1d5a37cc6448e67181e1a5467a8003196e1f6c3ee90bd056a079c26d817f20f7216c45482069e731d5c33e87c30e4a41ec3ff89db13ba3ab47338f390d2941ee227907b0eae1f0c39291330f2644bc67a896b17b231644e7880107b21f72899c03b0eae19f43e18725133a266c4cc8ead19123164607869519ea1f6c3ee8801056a107c0bf912d22632eec893512f80761d5c33e87c30e4a1e443c9852b08ee1a544b58bd918b2273c40087db0fba44b4893817f05622eea896c7570e4a0b8416c8003225725dc3c951298ef6206a893c507224b06a45c6512388921602890c23f06a609e288fc6df009e129a5dcc6851771447635086a309e9446e00a8017007d28462f88a8f1421411605380a1208928465088e60a23317fc2f68b50a22f07a4154828a9c9f1d742258e4ea22b43fc4e74e6b9cd615fa889cc8f0b014446392879aa21f178c2f082ba9f733ee43d4510d860a0faa885c18b059e0eaa884c40b0a2a11b2883c7ff1b7e1d5c5b55105925214c2881cd85022636fa880c4111b6143fe7338790a17b029c85e50fd8f960f0487dc75f1001324639f8c90a1f310846c250f7883a11f287ac735005e00c43564dd1a1ea02ac0578dd10cf543d605580af0cf143ce01d80370b01427e29880671261198657c8aed0cc2427c1dd87cb15da200c4ec8c89192a1764573854315d543be85790e91aae177439587daa1d3177c1ca87dea15f0e4c6cfc72d0fb932de00187251b3e303a330caf915da2bdc65b8661213f185c8744e7b955e27c4861466195920c341dd87cb14f228f4576880313b627644ee89df13c2323c4698e671c8a21248758aaf213e0cfc73d84750a5e015448a87990e221d343af87510eba2bcc384827f0cc2070c0e583e5215e218c1b78ae910fa0c5c07b857e8cc319841f785d510a539ee19f8aed07760c343e5880313c221248758aaf13ba399c4ec88d313b637cc7568a79147a27ec57289cb21862bc4577875721c639ec33e8fed0006))))) (q (q (q (ReplayFast.packedGroup 6 0x192e102806f84022eca010c5b31f2100460828336801f19ac251400d8022003c006864b004242cc4fa402d8eea465a010c021143a192c8fb806f14320044007800d13fa0d3c1a589a7124e1ebc4df8849005a47ac43581d1142a279c4f78a2d103e0c3438983eb132a0ed4500c771102927be32589fd005a479c50091eb23ee0044007800d069e269c1a589270f5e26fc4248eae93cf192c4fe802d23ce28048f591f70022003c006834f134e0d2c49387af137e21244f38eaf1459279e32589fd10d6074450a802d23d647dc008800f001a0d3c4d3834b124e1ebc4df88491376399c40f830d108a38341f5486b8c9627f48f591f70022003c006834f134e0d2c493809d8f5e26fc4248bb0805f13fc298402d93fa00b40179163001a003c00889ab23ee192c4fe834f134e01bc50c87af136a32240108a1d1b36265439287dd10d61f0c04e486b8022003c00687dd0fca1f0c3e391bd145a249450a83cb232a206a20cc7dd0f3a1a5a018c1b5020d00ae3a682270d8d00860068011001e192c010834b12b10086008800d001e192c010834f12b100868ff8a0d0d620044007800d134e1e9c4d98c8d005628548f1894d004215ec1468447083100860158a150022003c00689a723fe2834358864b005a00bc084835f06520e2c01881c7039a0084223844f0833259c90c85a710d62822010c06f14320044007800d124e19f48ff8a0d0f4e26ec5f189b3191a30bc4df8849136a334c8fb89ef13ce00846d38581044e08b407780f1171a0cf47eb83b507d60c1c1268bbb0832312a018c02d005e192c084835f06520e2c0378a190022003c00689a70f4e26fc42489b3191a47fc50691f707da0ed40188da71e3f1604269c22704ab03bc19e403180de2864008800f001a269c3d389bf109247dc016802f0c9604241af832907160fb40d483f300562854493867d23fe28344dd8be31366323461789bd199a324c4da8c6519a61ac4223844f0af2259c08e921904aa169c35b9083141100ae0378a190022003c00689270cfa47fc50689a70f4e26ec5f189b3191a30bc4df8849137a33344da8c6519a6192c8fb802d005e00ac30c89210a8628248f1894d06be074426983290af20e2c08c811d13820344066904280570044007800d236e0044006800f134e1e9c4d98c8d23fe283414689670af6111c32989bd1c8a00c4015855523c625342df81d11e3e128a622cc450789478e008800f001a192c859c34d12b121ae8ff8a0d00de28643298011001e0034493867d0c9647dc4a6921f069e269c3d389bb19262f8c26990b30d6e478c3ad886b0402460a8f1c06f143247dc008800f001a249c325921f069e269c3d389bb1926194c4a690b3244247fc506867d17c61adc26989b3191a30bc4df8849137a33344da8c6519a615fc90a9083039a1d6c8f15221860e081412d5083a3fe28340378a190022003c006892723ee27bc4f380210232047406880cd20860fc412d82e504024562821c06f143227bc4f38021060e0c0412b9043210548560e381a923d60fb2859c4d323fe28340378a190022003c00689270cfa1e9c4dd8be31366323461789bf109226f46668c93136a319466991f7045a08ac435857f2166071c0d4811d04aa0fc2859c22d045621ac0378a1913de279c0108b8d22b223dc066855b0aba488408c842304a207342f490b3181d21ae4f789e700424852269d1ff141a01bc50c8011001e0034493867d0f4e26ec5f189b3191a30bc4da8cd3137a47dc4f789e7004216046d386b501e603c41168fd7171a106c43588f50d2a134c37784b0a43301bc018802b243148860378a190aba106c33e89ef13ce008408d811f01e603c40e68fd704be0984102830123c5487e008800d001e256290ec44f0842424a90dd1fd0d6d486637284a6a42f041419e521581e603c48ac52138c3e22ea908cc8f2059475612482f923a9483e3b08e94a41b0f1c40d520b81de3292904c7d31cb9481e6a7879d0fb948166d189cd2389480e0e58bbca4030c1485d51ff8022003c00691f98a9224828fac5a910421ef28f9c3bf177947062ec8558a2431b5c89050f58eee18fc40d500d833a067c4014e1785da0c3a512c097020d288617b824880df003c006801100de28944ac802d005e365a502c3eb0fba238e64488ea80df01bc1da91eb0022003c00691f3124e47dc039c7af200626fa037c031005e1ab43888011001e00348f9892700de1d34039409d8ee228b2039d1f700e31ebc4dd8e67108901be018802f11c6287435686ab0da201c4008800f00e600340378e17013a0a7c4d58749201a1c3c516881b1eae1734263409d91c6287401780310d561b4470b806f14021ab43888a050022003c00691f3124e47dc87a8a210f5e26ec4d98e6718b2470440d809d1f3e28528e0cf611459385e008809b048e1b3419e858d08d901be0378031005e238c50e86ad0d561b448f987a500e20044007807307120e0c70b874905420e8404d82f10d9a47e42364e1780de0e248f58031005e238c50e86ad0e221aac3688a050022003c00690f5053626ac8068a2d1036184c04e8a152382385c6fb500da3d600c401786ad0e2247dc8fa89c89ec31d4472b406f801e0034008802f23d600c4356871123e6249c8fb868d00de206c51691f50f5226d44dd8c891cce1f744d5900d1089) (ReplayFast.packedGroup 6 0x10440778e5f150602ac054806d228a29dc71e8a87087a157420280cb027e29cc023825f044e1b2272fc0ab0152418a61ec7a7187a2a1c72f8563011a022c04789b51d9e3194644861724ae335c54985d5126a17c42ac8aa708221f0c92f52618822497e68287da987b30f454785ed1526185c7734e5f811a022c0478e5f18262a1a72fc5631536397c3698a7707ea2a0c517809f011a022c4f6808f0f4e26d44dd89b318ca32247338c8d0afe16044f3902d0c42495c66b8a930baa17c472e8aa7083a11dc3e187df0fb60ae48d38bbb1f3a2e32923c5d5151e17b454986171c05397e2b18935187b495c77343f58ac630f449a92570f4e26cc646857f0ac62a6c61e8e5f0f4e26cc6468c591376324c4da8c6519a61b6453b80ab015203bc1fa8de9867e0d1c6f443f581de0fd453980a9015620cc0a2442d869a41aa1fac0ef15361b6453b893524ae2a5c23a8a2f015e02a404f89ed00da03cc0788b9b094610442168a87088615642bd855d07ea05f4923879d0d2a1a64393864aa48f2a6c517809f13da1ffc401874d0eba1b341139246885b10b4245925f100e0ed475d925ca4bf1d34366824524bb151c48e4e5f8ac630f449a9257153602bc054806d095212ac22384050886397c7dc5257815e02ac30986170ce62a4a72fc0ab01520234045808f067e373c539814701c241aa61ec563153602bc05580a90da230f425484ab150e111c208924f1282233c63289bd0aba1eac065833f1b9e397a927c563153602bc05580a90af61604309861701de2a4c33985d50ab231944da87ab20c70cfc0a28dcf14e5158e51780af0152027c4f692570f4e26d44dd89b318ca2f8c62c8c8d249e496c5418563150e15fc2bd844708a2114c42184a908221b7c2ae8a77209a1d5c3ff88070f3a0694831525b991a0a322b1c4390ac5495e3d389b3182a316430b8a93011602340478cd70156184c05786730bda2a1c2f88aa70f86175430f8621145e027c4f687a71cba26d42088c651912210c2ad8e9f0fbe05ec26e82b917762e343b686bb05c23d2a927ca97249e2a4c30b9256a4b30d4453b524fa49e374292bc7a71366323471e806d0af6210c92ac4090885493e3d387a5249e1fdc41252538a86110a928c47308161c1a927c9bb17c626d4669867d015e02a40018c2b088e113c4218a83082212a434c81e7136631644dd8be30d621a3451780af0156027c08586730dca184c3ab80031856092c40389fd08a60ef4458524d86a61eea925c3a10701492638986f2a48f115c484890d1b0220e410082d904b549164f0884907d5490e19c8a21066d490600d80e6a47f0a743865237864e0c8c0c79236a47b0c8c91dc39d073e01ea91cc32706461aa4355818f09e248de167807aa46b20e44cb52338c2e1ffc2bd850908ad43ee16c90faa4631b5c630411787d60fbc0ba811703a548be3ed87df0e560e546ab522d86b20d6c028522b89e6064c03d5229972a0ea43f9423d847a1b1a913c72f1111489669e87df2447195c8e8521f900232e480682db1719486601480270d39485636386c508be091402151ff8f522f946c251f781b6038c0b551f5818e293a8f5c52d0bae27d28f3c335067206ec083515d8956457425340e9818603a28f1cae515d2113c74191bd8e9e2bca8cbc817149e0cf22c2c4991a49154e11386dd152e1b5c54d86e115061edc8cb80ed0f6201ac03686dd0e8e1d2c3f982670f6e2eac40a85530acf01ac03483cb0755154e046806b074208dc14f83270e1e103c06185670b9a16142a951978e2219f43a69196a36f0c9c0618d6ca32f1adc6bbc9791be6334c4ce869508422a1c8fa8d769ad7207c6b551958d1a042c1a281d10f5e26fc424885390a60fb28c7c30b177945a62a2891ca2af0fdc2bd4c138a86335a006c00d182544d60069156a237003488d4c91801a3242892c00d22d13c960068f24a167003489a4cfd801a33f281ec00d20793fee0068ffa9a4f00346934f65801a3d92049c00d0125295e0068a5681230034048403f801a00fa519c00d146502560068094808300340204043801a010a514c00d145139f60068e7c9cc300347304ec7801a3b1a6b6c00d1ad92f060068bc080f7003403d4bc7801a2f1a5cac00d17292f260068bc8a107335c6b5c0af015635aa821cba51e993c863a78faa9c1b13942634da7858e0c3a6a5c345231d312e0c28168945b1d343664a1d857e0a7a506c18702d5282627e9124929b28240068a15134e24745ca83a9143a1ebc006891d0e7a283400689bf109224745ca83a90fe6207c4d4800d008200fc637833d0672249c1da834d061a43ac4a64a09801a24745ca83a9142a269c50e8041008626843d48a090e9a1d5c3668946943b0cfc1a2832501ba2532504c9a1136631645044a19864a0ca41ac8220942b003401f8041183928365e089209413003448e8e57124a0e8450487350e7a2e5450688070c2624840af83870e062f042e94a0d801a0e84020803f076a32840c1833b06520d2c1104a09801a024c4ca8f211a963a524fec621077e201a4fac6170cb927be40f87ee93cf1604283857e80df303c4d8806e90d703cc2bf819f023119ae34b8205040219ac3cd8257023e046c0bc80f1176519ae33581790232047c0788257106a1e4c496802e8cd7019c42b8931106a14c407884fb0b01)) (q (ReplayFast.packedGroup 6 0x142c0558d61015e184c3398a970f4e26fc42489bb1a1226d46328653145e027c1c592890212167c2da85ab15162a0c543862110fa108442f83430aba213444b8049022e1e3424252899ac22a5c3d389b519a626fc42489b318b228bc04f89ed14e60d1493b83eb07da0c2c186921f039a22945dd8543150e4a1621186950d3a49ae34182069bdf02ac6b080af0222184c3398aab24d62a7c3a892890e221fa43d38a9f0f920234045806b136a26cc4c28c591002395c1da8def14fe059c1c0827f05421bd477c8685250a2a6a944ca9f0ea23584046808b011e1fd43d389b318b24a1e72b928314fd49ae6b08735015602bc309867315560234045926b14fe0f541dd87cb18ba0234045806b0e9a1d5c3848a9b053e409c00c92859d76152419a8131020d49ae6b09081011a022c047928290fb187c3108a2f013e1ff43af83ed23524242088caab1ac20234045808f02222a5c43e83b5077629fc9358dbf250a2a7a935cd61011a022c047926b250b4204941c3a120d549ae4ee8e6715560234045806b00d22a7c3a88a7b0742492c65082a1003208540b583230be20d2c3fa8a7719df1c44422487d9556044454b80ad01520234035808f10fa276c6f98cc70f520cfc1a18a7714f6086c38e832304ea2a6c3c387e90742089c81385950e122a7a43ec08d0116023c6df8803100e2a7c3e5874d0e6a29fc66b87070e12131414e85511239044693587a7137e21244d98c8d18b226ec64989b518ca1a34517809f1aaa2a2c08883bd077e33bc08485b50b562a0c5438e5f0afe1084431855d10fa413407b4cef876a2a2c3d389bb17c61e949418a830b824a146778a9aa50b35746cc8ebaa50729cc1dd83bf077a1e9c4d98c8d18b226ec5f18a2f013e27b423a857f0af603bc07892830ffe1d5c3ae8b8d10720224817890d1196115c0048318a5070eec53f83b50f3a1fec53983450d1a042c3d2833d066e089c35b8a9b047e29dc1af80711b570e846d541118f4a201c3a687570af615fc54d84470d8a1b34113823f14ee1bac1a1830d0b6a0fc4130811114e54a062a48cd6a4d71a3408580af01560234045808f0ce608a49358a8aa3d347a4331527f864e02fc6b6527d8f160fba93dc2b307d549e640f87f2a4ef1c443c587f507160faa93ac33d04d20cda939c7a717ca1a62832d0650f4d49c60b383869a2b34542ad526f8e361a5a936c7a7154521063d385d9108226d2935c62719ad49a664a8a7e951f0234045808f0bb22a3c5494d3b8e4a34ea736c7151cd9499e4118821154e32dc55552659bd617644cd92639912390a92ec52f08421e448a18694a48f37d440050c98bb234ca841c5a90b663a945438a83089e10842bd869519a6250277bca8f102537a66b58cd69ae703b48414c3d8e9a1dc43c98715153d2a3e3158cd68ac7175469f43f58bb235ca12fc0ad015208fc1a8827a8453158c54d83f5150630f4077825f151e1b4c53b8de90f5e26f44678229248e4322114c25f187a03bc2b18a9b151e1b4c53b8de90f5e26ec64983f515060234045808f24c608a26aec54524b908a61fa8a830ac62a6c12f8a8f187a03bc3698a771bd21ebc4d98d5d248e397c05480ab019604fc539804701e602cc4dd8c93145e027c43182291ded491e3fb808d0116023c3d2861724ae335c5498dd10be220926aec25f187a03bc2b18a9b151e1b4c53b8de90f5e26cc4da8c6507ea2a0c6ae825f187a03bc2b18a9b151e1b4c53b8de90f5e26ec64983f515060234045808f248e498e8358c4301de28bc4f6925f14e603c4023883504520c347e4524787ea2a0c2b18a9b04be2a3c72f8c59187a03bc3698a771bd21ebc4dd8c93145e027c9238ef714f6497c53980f3008e218c114c3030452098292fc0ab01520d340a25247945e027c07a886320c71d7c1de88069def30f407785631536097c54786d314ee37a451789ed1b0221ec77b4de9815602a46f44ef787ea2a0c2b18a9b04be2a3c72f8c590da629dc61e8a2f013e1ebc4dd89bf1926212477b80f3008e218c3af8303100e0b841304ef781ee06940cd8ea09abb495c2ea92471ab9397e64691ce951f158c54d8a970f4e26cc62c893524ae0fd44da8cd3150630f463289bb192634246468d7301de02ac0548421239e15642ae80cb02fa29ec09f8a73021e03cc086848509ae2a3c3ce87c30f9630445538a7f03fe4792547ca2f013e27b440187ff076a0b9419e8b8d044e08fc5dd922114ed097e1fa8a830ac62a6c61e80ef1cbe1eac4d98c8d1376342464989b518ca2a3c54b893524ae35cc0778a2f015602a404f89ed084215ec2ac855d088e1124065817d209a04fc539810d090a135c3648227047e29dc325825e951f158c54d8c3d01de397c3d589b318b232348318aa70f862a3c92b8ef6a49f11b43624a8fa0c62a9c3e183f51506158c54d8c3d01de397c3d589b318b226d46448c65145e027c4f685d50fb61f7c15c8a8f10061ffc0d282e50eba491c3958b8d150e469c5dd4a8fa0c62a9c3e18563153630f40778e5f0f5626cc4da8c890baa1f6c3888a8f191a185c2bc8a930bda2a1c92784110d4d418e2b18a9b187a03bc72f87ab13663164046808b011e418c39a8a9f1b7e185c92b8cd70be22a4a831c3f50ac62a6c61e80ef1cbe1eac4dd8c93136a3194046808b011e41ac35481ff0d4e) (ReplayFast.packedGroup 6 0x1c943ee89d310920fac1da92949cef044455385550d9e1efc2d98a83008e39dc76687dd0e9a2734363888d1f054a460888aa7021e2a8c4108aab1d36022c046808f19ae3a942bb85550d621d5c65b8787152e4a4453b830d25260d3c94b8ecd1d130e2c7445297954e01ac03487110e2a2a7c3848e8907620de494acd99066d4a4605680a9011a022c04783530dba09f4947c21b20d54a2605680a9067e0d0453b8a7b1baa2a6c65b8a9704361b7413e410f94e60d14087528790724a064ad8624a4cf0f2c19b5257872e1cb44e4524587d6387e1e58e1ea2ef03cc310857e821f3a943d589b3191a26ec5f18e6714f6043c4f380ef1f5a45dc2bd84fd1f7e29dc6378227047e1aec54d517788a613ec54d8fbf19c629da7d6c50b1f59307e6468c59183d043e08887a5021e2092841ca2f013e0ef41df8b8c821f04445538a7b1d36022c046808f19ae15540358069021e29fc1d8839113921c9454b8feb8aa2153c073891d1ad70854194410f8aaa1e9475285770156043c2ea80af011602340478111154e335c31586730b8211d43d589b51d3626ec7338c890ca6027c4f683cb10361d346b58a9f0e2a3dd689f87909ad715442a78d99123a0cf414e8ef907120e2c2e88d6b0e193a6e045808d011e0444553810f19ae17842f185d51d4a29cc2bb85550ca602bc055809f13da1e743e187c70f8a1f4c5558a7f153e18ac4108673154617046358475137626cc7338be3191a0f2c40d874d0ee22a6c61787930f220c2c84f410f9d4a29cc0888aa7011a022c0478cd7021e1e743e187c70f8a2aac53f8a9f0c5620845518c6b13762f8c1e5857710361d343b88a9b0d6e089c6cc833c97a728bc04f9213171a0ef43b68f4a821f29cc0878bd315562084705cc6b15452f4e0878e0b15062f4c3d38aa30db61b5454b926715352f4e75280af01521e9c55180ed0b66495c25584a90822111c5e94e0b821e022c046808f19ae3a945398111154e155423a87a71d4e2a8c54b8e0b1cee1f6c4e68da3111a15642088a7b0d56086c0ff8a7718c7011c1a08c629cef01b438886a71cdf153c21e4e0b81da1ec436792571cdd043e7528a730aee04445538555013e27b44da89bb136631946448c931a122f8c646855b0ab21f7c3ed80d10822137453d82b90e221c940338a97120a1ab435381ff043629dc7058aab1cee11d4087844f15361b3c55185c10451043e02385810906043c8bb4e77952e2a0c21386d107f60fdc73b4e0b90422a8c1a0830d1ebe098c213810d07ee16026f7c9db13b2368c64492610ab134162088d049bd34a045454d6b8e2204444e48aa69ac31f1c1c887dc8ff3153407383288cd7086c1914593872e0faa08bc4fd0a161e42088c08d0116023c6b58823103e2a8c0888a971bde335a088cd6b10462a8c40f8aab0156358405781110c2619cc08b8a8b0b3e29cc63589bf109226cc62c89b518ca334c2cd8a830b262a1c1a28653145e027c33587f9071629ec1d08a7f0f960eec87e8cb907da067c311466b88421c443f48de8822f0234045808f19ae35c46b588231546207c088808b011a023c5558cd71bde1e9c4d98c590cd61fe408b92868cd735ac0558d61015e208c551881f0222184c339808b011a023c66b8def152e1c443f48e0b0b6a19ac2aa808d0116023c8358e8980d20c942a880e68cd735ac4118aa301563584057881f0222184c339808b011a023c66b8def152e1c443f48e0b0b6a29cc1a287a71376324c4da8cd30cd6303c54d906b15460d2c53b8071061a1d3412d8227146d19ae6b58823154602ac6b080af103e044430986730ca6022c046808f19ae37bc54b87110fd2382c2da8a73068a11d43d389b519a626f466689b3191a26ec7338c65145e027c4f681ff1d1215742ad842308361a443358a77069641aa744c0cb1d35382e55187a7136a334c6328a83084237a6811869d019607fc74d4d6b9ac202bc0558dd10cee184c9448d6b154637a45558e0b067e0d14539859f0b6a16ac5458a83150e1e9c05580a9136a26cc6328c59191a15fc077813d0196408c7f58a969c1702bc0558d610cee37a43f98d6b15462aac3098a7b074229fc3d587cb1ee92e0e3698b829b5b382c1f54d6ba5121c4405780ab1ac219dc3098dd10b3a16a42d985b715162a0c9228d6b0fe64a3c6d68a9b051a25145f18e8921062a5a744c44f0e6a3a226d6ca83252636b454b86cf25221eea6d6ca870e221a34210869512e636b46368dd50aba032c72689e4a5270234045808f20d54a3e5418a8b0e220234045808f251e2a5c39a8a9f0d0a2a6c36787bb20d64a4618d86ab0812300a947ca870d1a108433f867d153e2a6c5008771251e25ac4b98dad191a31b43dd857b0aba1b5c22380cb0d9a159c12289e4a51f1a740ff8a7b251b0d3c8db52459ba216a4543859d151616dc53985b315064a2438880af0156358433b8613015a02a4045808f155619446e1928d152e10846d6928f0d2a1a7433e924503fe2a6c53b86d704f94a3e046808b12d632342bf80ef14f60e841ea8c9aa48b0234045808f0f3a41ac1c583a114fe0eec1868341248a200a946caab15062a2c046808f0e6a1e1454f87511f562a6c7d1928b8a9e11b26f4cd61011a022c0478de8a51335843f7487d811a022c0478cd68ff335843fa41179ac21fd43af87fd0ff2))) (q (q (ReplayFast.packedGroup 6 0x2a8c6dcc7a7136631646dc4e159a1a3d2a705ce0b13ba399c70a8aa70e4a211277bc009152601ac0348323044207dc14e83391b5e03bc2a4902d15153a5e38d867f1b363a2e34b838b126d387e0fb82209c2b1a3470589db198e043c55189dd1cce1ac449a808d0116023c70a8a7f250633bc3fa4e15811602343fb836107aa0024549824b1c2a382c4ed89e11092323c64d80ef061a43ac81690129c2b00243304e0b80122a4c046808b011e36e640386171bd1367e3948d569b2b276c647857e9ae31d446afcf3d108935462a8854f123911be205846e951f35446e7487d82f20fb2216c547042a45a2198c08f00da150c2a38545098e2ffc48e425f803205a2004c87d001235c2088c803034a15fa004c111154e097c55587c300122a3c2da8a83085a26d46448d4118ca30f41984d418732178c3ef4331885a0024547859f1516097c5558111154e1f0c4d98c1f18b20cc4517809f13da357c6a08bbb10be420c3af8f4a885b10b49364d41872e1f0c6a04d5f84be2aac2168aa302222a9c04f89ed1aae0e5c3e187a71a8326d46448d9e987b178420e855897a7209433b4a8f84be2aac2168aa304523a92216c25f155600242aa80af015602a4045808f01da16dc3398a8f06b6051c06b842d076a0eec53f8e15066a19442e7854f071207ec48e433184be2aac1df8111154e1f0c2168aa30662343a216c0ab001216dc0548111154e155412f8aab01da02bc3398613151e0d6c0a280ef0f86200c4ed8c8f085a357a547c355015602a40348147028a02fc075442d815603b405780090b6e3504339433184be2aac3108ea484bf00240848111154e02bc0558bd310422a8c75283310baa178c2f08a8f0ce61e9c4da89bb136626fc6698e67191a21242168a9b04be15fc2c089e7088e36540d4819f187a0c3453b823f0d921b343698db9152d30f661e83ef1c3e206a6cac7f702222a9c3298e0b0c4a30f4434881b076a3a2a12fc42d15362f4c0888aa700123a944108aa301560cc42ea80af151e19cc2da8a830f4e26fc42489b3191a26d46448cd30bc2178c3fb81090ca6027c4f6825f0e9a3eb440d83b51b2a382c74588690c4a15ec22386c51d2e20f444e81d31c3e0fba74bc3970e5a481c1f58a9706861b4c53b4e8b82222a9c329809f13da225c6ab81d3072e0fba705ca2f013e27b46e8c305231d36561da819b079629fc3e3839124fa1f7212fc42d15362f4c0888aa700123a944108aa301560cc42ea80af151e19cc2da8a830f4e26fc42489b3191a26ec6848e67136a334c2f085e30fee0424329809f13da199c6ab8857107a21a4428889d1b2a15ec223844b1ba206940cd8e0b061a29dc12f86d3047e2a5c6dc86cc9c171e4c3ec83ee9ba304445538653145e027c0e9885f060a30f43c9881b0fb20ed41f74d95834e15e4312852709063efc02446678e5a0c2c3c9442d97a6044455380091d4a208455180ab066217540578a8f0ce616d454187a7136632344dd8be31a1226d463287f70ca628bc4f6844f051a16040d386670d6a10b434486870aba11f405984fd00164a02216c44f0f4e26cc646858101de26d46698e8f152e26fc4248c890859199e517809f1f5a1d6c943442d8822022c046808f0cce29dc18683431b2a10b419b4d95876a4912333c0ab01520d4409e92670aaa29fc3e383910fba36543888e9686632f4c0048ea510422a8c0888aa71dee104433383311c162a6a198c33114ee097c36c86d31d162a0a198c0ab01520c341a187a71a7e26ec4d980cb1cce323409f8147187a03bc198858112db111c36646679dee2f4c4108aa302222a9c3338d390f4e2a7c4da8c89192a374453f896d15353e0e06981d3033e413277bcbd3104239745514dd197a620845518009082237447528e0b8f4e26cc64689b518ca02ac05488430ab6160406580ef027d37465e98821154600240888aa7145e02ac054809f13da167c2da87a715162a0c4da89bb1366113c20e841318ca2f8c646857b0b02156c07781a70166032c09e833f1ba230bc35c8fd724b137463d389b518ca28bc04f89ed0f3a1a243ef9257176e469c6ab4bd3801204445538dd11d4a16dc2da8aa315062f4c69c87a7153e26d44d98c89191a382c54d828d1a0b184c6824e9b8d4e1ab413886e89c170234045808f0ee23bda6cbc7110e0d35ce2108e5c97a7044455380af015617545478676821f0d0c3d6400994e62f4c70580091556043c046808b011e35ca6a2c6cf0f752f4e4da8c8900122aac0878111154e02bc0558bd30cee1754682c817079649a25e9c0091a890c662278ceb121d00260888aa70f863a940878dd114e615dc2aa80af0156027c4f68d97154617043d389b5136631946448c59191a307c8bb834524ae002430986770baa341474f87df15361cac1cc8bbb17a500268bb8475145e027c40187ff0afe15ec1dd83bd0e9a1d5c078844710c6022454d86c512161b4422b8a9700121a0418c88d89d131d7c3ff4d058d62175449a8e9f0ab21b446824d979d4a043c05780ab01da19dc047808b0aaa023483587f70aee365a73bcc8f13d615fa6cbc08f0116194403485510a9e3664073891d1b2e07dc60e410f81160234047906b021e2a8c9488a9b1baa29dc1868111154e29cc4108aab25123a6c045808d011e335c75285770aaa0d3c7448e77152e) (ReplayFast.packedGroup 6 0x16fc418846f0ff20024549838b0fd220541da906c88df0234035808f00da1fd4384870707420a7c00e846e88bb1e94346810b01f2042405780a9011a01ac38887130fea2a7c1d087090e0e0a7c1d7801903f212946b6834b0dc910fe0048a9301f22a6c3d389bb1a121e94346810b0cfa02b4054808d00d62a0c3718d5b1a9e30442978421153e1c440ff8fef0e121fd453b83a1204e09da198ca8701f22a6c3d389bb17c61e9433e808d0116023c22386b90d6a089c3a78a9f0662117421f906a88df1524263445d953619f40478a8308de365c6a7443f8d1a02bc054806d087e117437284430b0e12aa21fc58d18dd0cc6047840d08e503e608480f9150610fc1988aa3126a1b6453b83470f5626d466986bf151e35746ff4a8f81f22a0c49a86c3151d37fe00480af01521b342518dff0b7d49560fb8d6c9bff09146e7c54d0a9624726aec68d00da495235fc6c10d7e382249ac331154610fc07c8a8304522aac084868d015e02a46e789350ee22a7c3d589b519a620c49368d848663375407c8a83087e08a45558d5d0ee20cc40658a7b0d1a2a3c122834f13c9357607c8a8314f6375436a86c70d1a091490a834f0186279249ac009015e02a403686c519ca117c2df869b888612aa198c68d015e02a40368dff0daa2a2c34d8331095510fe07c8a83151e09146ae40f981f210fc55189351baa29da8e1c4210bb234ea49ac00915260744297809f13da0d04023830d248a098445f8c93111a333448b88ef133a047c7f78483138243ac3cd879902f6107c15c82e5225d214e8138708887f08a4555928100122a4c297868d0d6224d40e883450f5e26f44df8e451092198c309843f0e221c4c54f877110360ed4429443f80122a4c29781d1068a1ebc4de8e450cc6184c1148aab250226ec73387910e9a206c1da879b060a38a453b8665137e2124684868d00d601b411f86cd088e46548e1843f0e8d4a060048a930f4a14bc1148aab154e1c9441581d1068a1ebc4dd89bd1cce39143c892359b9a198a20cc3971af610626dcc68303ce1a5a43fd2350edd10fe3cd8aab0dda1ac40048a93013e27b40e8830b0cc61994309811710361dbc1da89931b720fb207cc00915264a04541868d0d6224d41148aab00da21fc5518dd514ee07441a0804725061d343b88a9f0a5e0c3433f8799133a3ab4751888d1ab6047c1318a87019603e421f5283a5022a0c43f8aa31baa29dc02382291556002454982270d9a111c29792450906184c4898bab133a2a9c3928e2890ff4a045419283008e0d140048a93044e07443d789bd137e3334424811d01de21fc19e5283811e02340458a7720d60d140048a93044e31bc1a580ef066a0ed43d581d1137a26fc666884902320fb4065838b06494a061138a8fa5022a8c547800915264a0455187ab136a26cc4df8cd3191a2124704927d01de0cf41da81d107e229ec1868c6f14ed38261148aab015e02a43668771153e20c47048d84a50308a4555800915260234045808f1baa1b5453b86c7061a1d343b88a9f0e261e4c4d2884921d60ed419a834f20d549f622384650b022a2a936c411095549a63898792a4cf34dc3ef52598186039a901c67f0e263c3e0ff8dca887f15d42a2843e9d4b37d440348bd8bb23a7a198c4a9080a110a114cea500122a4c30b833114e63c3c54192590452480c45e525994ee4916023834103a20c34297866312c2258c44689131cce098c7f786931229480e6ea92589e1f22f4114874d24b20234045808f0daa1b1c1228ef79aa2335a198c8bd04521d340048a930fee491454d8dd50ea22a7c1988a871dee2a9c3e187250bb23c3c753844715061b543624ef78fee002454988bd0452491454d8dd506aa1d4454f86170d1a023404589cb15064a4c901857f01de326c1ea83a11ded480e0048a93117a1d341149245153614bc3fb8dd50ea22a7c1988a8714ee0c343af875d0c2e28bc04f89ed128a323c7338961122a198c7fe91eb0e52480a198c0091c7e19841988a7e9e1f185c2ec857b1e1e3a7a92cc757153508a61148a9b248b1d5c45e516985660ae41f9508389be13643324f63869a0c8a114c2291d4936e60bf8bba845300245498aa3117a1d343d389bf109226f472289b3191a26d4669868d145e027c4f685770c2e08a43ae875f1b7245a408481d1068a37942df86630aaa14b43c6878907e60fc40bf83bf21063d8c48082b51d7d45a6541822900122a4c30b88bd0e9a1e9c4de8e45136632344dd8c93013e27b453985af150e3ff48f5857b088e1b1436686d9044e29dc1a1830d244209845dd884f009536e623a857b088e1b14366823f0dd522f66dc83b522d22a8c3d389bb17c626cc62c88bca31f19f435b48bd811a022c0478de900122a4c046808b011e185c77387ff01de1e7466b833d1aa2089c75d88bca2d300245498db9077629fc1da868d011a022c047916913b6323c752902d01de326c8355169811a022c0478de90fee0024549808d011601ac04786171b3a1ffc55387c919ae2a7c6a8829d0712492c2e88bff0f0e37541229013844a07f2705c355020d36e60048a931c162a6c33e8db9154635545458617100e276c6478df30d6e089c545800915260234045808f205a03bc79ecc1d20d536e60048a93011a022c0478db89c170024549808d0116023c7058a771baa)) (q (ReplayFast.packedGroup 6 0x234045808f1ded0c062a98a77150e00245498a2f013e27b46c3838b1b120c9c1ad8a7303a227042ad85590cca197c1f68301060e034426a8d93977628226c4cbdf150d361e034832306520d6c92c4d519afe002454992931c7a2a1c2ec806901f22a5c046808b011e1f9466b838b1b0e3544551835b1fd535461c580091526176407c8a971a7e032c6a883289b0f03e46c38a969aff002454992931c7a2a1c2ec80f9152e0234045808f067e35fc3f28cd70716361e1918d51842a35426bfc9cd1b460cfc07c8a97011a022c047855b01960c9c6b7c2151ded117636e845c8aa703e454b86dd015a02a42a94d058c3622ea429c47d0caa0a32419c0e110630d5c193458d86960c8a2a9c21b1add11762d8825786ba1efa114c2b50562096a085c99d1c5103e6046808b011e03e4539810b045238fc835422984522aac0858257103a2a9c2a9845d01f229cc0048a93150e4a4c1ad87bf0b1a29dc37086d71506432454d458d81f229cc085929306b608a45558257103a2a9c0048a93150e1764346806b00da1d2c22e808d0116023c2c68bd919a6273c4cd91c51d5221141c58a9f0e9a335c191870903f235422c6c10b252608a45558257103a2a9c07c8a7306b600245498a870bb211742c6899b19121f6c8e2879d1d15163608582291556095c186881d154e154c07c8a7306b61efc05580a9028a1a34035806d0e9611740048a93015e023c48a884515061d3436a8a9b0cfa1d3c34a8a9f0822128c2c6925084af023c046808b04ae41aa2a9c45d021603e45398009152616c42dc8a87150617646bf42578aa62a9c22e810b01f229cc0048a931c7e33b467c8a870b7217645418d3308422a6c54785590dae24444cd893914ee2f6448a852f2022095c2424553811e0234045906b0216117407c8a7300122a4c04f89ed06b638fc67c8a870b722a0c210852f0aa60c9c0ff901112e6334c6368917133615642428e29122a175c2ed80490616435a2a9c0091526042c07c8a7304522aac67c85b9150614bc71f8a87084203b41ad87ef0fe6117406583210aba154c49c8a770d7f399c714445d821603b4388845d0e4a362222ec10b04522aac40e8725154d042e045808d011e41ac1148aab10662a8c22e8d050f4e26cc64689b518ca334c07c8a73011a022c035808f02161fa41d086bf064e032c0708a870aba10442108a8319ae15245458d7724be0cdc19c8831101a214a6bbc0af015203bc0938de10b011afe08580f914e62a8c41987a7136632344da8cd30d1a002405780ab01520234045808f00da0c8409e814701de03fc545858119ae111c2a18d510a9e1afc2dd81f70886129470486e4821734141148aab01f229cc55188330f4e26cc64689b518ca334c346810b011a022c035808f00da0c943fa832322ca032c388874703fe2a1c8118c0f15062a6c66b87711aa2091419c86cd01de49f26aec1f9044120ce07c883314e5237e46f839a9ab73b140244d0588ba0024415471d81960caa22ecaa308ba2a9c38e929294ff0e2c8cd471d8e3a29dc1a187af01f229cc1a68725136a32246b08a7f13762f8c68287c5153e08a455583cb066a205450082270e9a463c54d471d8e4a03e453983570f4e26d44dd8c8917c635846828a7f0f3a3c3c38e4d0581f229cc0048a930fba1f6c1c585d922ca2a1a38ec0a9015a09d4113822915561c741e58a9b102a1d348c7445d9546023c046808b08ba41aa547cc650ab129ee11b833488bb1a3408580f914e60234045808f0fde1fcc388838b08ba29dc1ab8a7b064e083477b4a7b815a02a4046808b011e0c8413a82371ded1afe193820d1aa111761148aab06861e9c18689bb137e399c4248dac87eb452c71440f988ba2a9c39280f917b2273c35f8a7b07ea1f6a53dc38b08ba2a9c346808d011601ac047806d0f8a1f1c54f8cd714fe1d2c6a8829d247e17441c346bf88ba2a9c39280f917b2273c1fa87e488bb03e45ec89bb0f4e11722c3c34f0f750cc61a280d11a7d03e600480f915360cc45538c990b0e20ac0ff808d0116023c8358109069e0c9c0618e3d1ad9161e2c38aa300122a4c1988aa70f4e26d4644822915560fd46828de487eb00241fa8a928b0f0234045808f20d603e454d867d06622a9c3928695193207fc0048a9303a2161c53b907104020d3c35f4935909243aa35fc0f90d1a002454987bb0f7a1b9c2d68a870646108c20d85d90716364c902855a8b0f08a4555867d00122a4c05680a906b209d43dd87bd044e1b846c38a83151614bc22786b912fe35dc722923486630cc422ecaa308ba4a4a2a9c0ad01521eec3de855304e911761148aab0d1a042c40e87ef04522aac07c81090d1a0d3c66d87bb08ba30742a986e7248616b4237c01924a911762c48d9886630d1471e8330887f22b4118433180122a4c07c8a9b0f4e26ec73383310e9a3fb45f1867d0d6a463c54389bf109226f4722868d0216027c4f6843f0e221ca43fa838b03a247a48f6919507e644bc3c785db0cc910fe07c8a9b00122a4c3d389bb17c619f435a8447231e2a1c73387a5021202bc0548c0f1a9e1a543c887931b722a0c208841b0a520abc12682070946228c2df89070aee1152198ca87001203e454d87a7137e21243d2822915561a34085867d021202bc0548069066229ec21f845d181e1a540ff84110946) (q (ReplayFast.packedGroup 6 0x241d08f250fe60644192529792fe233c94ac61705194a4e30b8e509d033a042c152918a2a102c26344c1803a1304150528f8dae1b1a432cbbb1b02033c0a58864984b1b64612528982060cf2941c20f1eb54a0604b809b08da49f600d8106a4db1df440d4fdb836a3f6a92fc18903b9496638a8af2a4ab108423e5251819a40ba924c6d10d8d48d60af8386a40b1d8457951bd8eb635f28cac3d307a241aa8acc39706160faa89bc52b083e11f2893d1491186355a880c04f0b7d388e3e18e22a1d3198457150d7839642ea857ce57195e3582819c2470d8d2fd646c89d910110b562ec8ea9139e26247608bf51cce2734756871b0cfe1f1469d8da90f221e4c20d852905aa40ca842c1f1051541f66b09077995e3dca836ce810d6d40de262846ca053108449dc44f1275409e33487da9ff701d43084feb8e4a2c127edc0c502d1398e2108e629faf2b9c5788fc59d1e2b927cfc0090026446a7c0c67d0d293d5e8de8af09def41845a34ee78a1a138c29e4ec5a06e3842745c23b066907860ef81e10312013c0a14e8786a60e240fd82489c7f0f4471f4e718c8639b63bb88129c7f1de440a4e3d889e108429790d3051938d617d87829c13002400a8017002626aa6f4c4a7095213ac2214ddfa3862c6a6eac1bb177d373e0ff8c989b830be4421c009108536f6020803f0679366683087da9b131c4c6e047f98a821fe26b7c6cf1add29be3768a6e8f0300240c1807a8eff1dfc04d87809b0f1f14736464b804e192a6bec03b22b135de01c8fd69adf42148144d5594363f6a68fc67f249134063e390e899bf1f1c8574aab87fa3e02551c51f1ead2a6e3428dbc9413029c5044a978076449a549c7710d992a2e1fc91368de30ab43784a8785e2409a50ec1f914392a0e00480150026005c4a34a779a3e29ca018c0c5006129ce0048013002e0054514491d8012337a421c0151ff5023e2ec808d9a021eba045cb7d205a2d0a004c08f011a022c004906a8aa71e1490a442d911624f2180c355218503e63ce87fe815f104435740698d0e2eca004c00915562a8c0348d98815b03bc77340a9936631646ff406980120cfc0348a8301f22a5c05680a904361b7c13e40099556002407c8a9700d22a0c21c8aa3015e10b435640af81f22a5c0348a830872151c2a2891d042a1aac36f86d10f5e29dc54d89bb061a399c180400995562a8c54380f9152e01a454180af0dbe1b443d78a77153626d44dd89bf061a3194733884906023554004855322021ab2180c71106023a1c3c9400995162aac55187af137e21244d98c8d01f22a5c0348a830da22a6c36f8a77061a02343518215049200241a692431aee35ba004ca8b00122a4c53985bf21d6210c1da82550b0135be192833507160ed41f5455380122a4c1938329069a0e2c4e08a72815f0234045808f1bd22aac5518a8700122a4c3d589b3191a26ec73389b518ca15dc07c8a9700d22a0c05780a91ade0d341a585bf14ee12ac25485530822111c10a85590af61aa432a8e349adf2a1c55187ab136a319407c8a971b0e03e454b86ab22020c9a555c0f9152e01a45418e71069e430c2a98a9f803208546b649ed8a8610f2036c4090a8210f2034c06908ea01b471e89ec945f072c6be49ed881210f2035cf190f2101a607c8a9700d21aac0358a8b1b9e085494945678b4a042e1ad87be8157011c1a0826280d701a423a80f9152e0024549806b00da15dc0558a9b0d4e1c441808a9f0e9214bc0858a2f13da20742b387b919da16f2517c47500d215dc0558a9b01f22a5c355810b145e37547e74a2f811e00740fb846d0d9127b600489ed1525042e0048a9301f22a5c03486a70a5e02ac54d8475021527b655587511c5e37fa2b3c0f9152e1aac04785470a8a11b448e81f70d91042e55187110aee023c3d389bb1cce1e443a686c501db103423640ab80d203e454b800915261a9c3888301153e027e297874f1c563d32034c0f9152e35545458d8915461b743678a77153601a46b78009152614bc3888301153e3d346f9810a80d336245518d55151603e454b86dd14ee1b3c54d8e09155603b4046806b011e01b403486ad06021d243c1881d102a159c3f9406981f22a5c36e8a770d9e2a6c2278009152628bc04f806b13da1a844dc821f03ee01a460a8c8d1e9a15ec2c08a9f0c2a186407787090e9a1ad435d86871fae03c46ef833880d3002454980f9152e1b3c54d844f0dba29dc047808d01161a84035821f003226e429780ab015201a44878483008e29cc71f897f119e16040778cd70a8603ac09e87b7027d38fe0048a93089e14bc487848313323d3454f87090e9a41dc3cc4e09889e0024549852f0c2e1d5c6fdcceb1f8936266c48dfa885b03e42168a969b130234045808f1b1241aa6ffc6171b7d37ee6fd80f9152e1b4c53b86ad0e223c640048f9f152537ee6aa8a8b01f22a5c54d8dfb174630547a68a9f0d5a0c0607c8a970e221cd41804dfb811e023404580f9152e1e9423a928f0dd137861e583349adf0234045808f1ade1ab26d6d25b136536661a18a769b2f03fc1a6833881cb00640724d7f8eb641f2553cd6d24fe0064921430186022a9a6a8c5d91a7a3a7a180cd7f1aa227346638dfb252638f40048a93150e17646bf8d51139a368c4e88e4513a621241808d8981f22a5c6c3c2150aa7) (ReplayFast.packedGroup 6 0x749d8c54308861b6c96d8824a75f0e9403d53ad8c5a06c43394495892a4eae275843ca7530cfc19c53a7904a19c29d2c15f031e0e1a9d1ccb7125d48d691d9234a74306ec0da8388a73f051c7a38054a72f4e5c8c7539d930a25e20e4c1c90cbe069c08e4765845a1d9435b535b802a4d6a762c6851d894e6e3928dcaa7331c445b483af0e0e1c4c5bb539798a61eb29cac31711954e4e369820f18054e461a1830d27114e3e10b832aa3b3073c0e891d8a71b23941e2538ba1ae0fc29c4d14b12294e1e36986c6a70b0d0c7e65383875e12929c0c6450c86210a9bfc0fb06bd4df61e9863710354dee07e835ea6f31544048537796722c4c29787af189e3efa9b1c1b907123c9c16082a08b1f091c19e93630b1e3d629bac3330d994dce11d833ca6e30f441e98016a6df08ec19d536d86a24d9a9b5c6d925954da61e9810106794b2e3bd92caa6cf0f4c9b2c0fd06754d8e90b833d25123eac9af803ea42f0f4c90b4eab88d63aac1e383c914e54d769ac935ca6c33704364490b9216215a9afc4690d994d760df851f05f64d6e009801713414d6628f81bf05f60052802c1cd20092f1613f8bc4a6af1dd43b98f9ea6ab13147c6535386963af29a8c391269f1c549a6c30d1d994d2e0c581dca693005c0098015003d4d1e4dd93458e2a46229a1c38f21754d064158816997f32fc983533f97ca43e299ec27b04f20b14187533b8eee206a99cc34b1d154cde03b81890a7619ca99acd6d01ce4cce03a8220999f0d1c02387af199e046a998c50f08d94cbe10a8326a1ef091c1e883349f571dec3be8f9e9c93087491b86ac8ecf1da43b34dd9a35643da1f2c7611f550f7e6ec87a687af185c3e185d907be1f7c1eb87ab136626f462c8e4507b632721ebc61707ae0f947248c9c87bf17643e18617139a271c4e88cc718b239143d58c9d07be197a996c70f13862a1a995c54f265315444a3532799da33e42dc86e6a64b0d541a980509e470e8c79152798bfe49e2991c6e10b5a0d4c3df5321869648da98fc34515814c763e68b00a637479c11b8040a6331fc43f7860722694c5e0fe8323262b0b041515313922a3b2c6b0531187a249b2987c1d907a64c3607e81c0a617083c3554e798ec239e42ca53098eae2cf2983c30d21d54c1610683229f4b1b1c7d286c8a60737dc5895301842a1ab297fc9db13b2261446692fd86ce1bd297dc05109454be61f58305061a1e2c118828b0d6e4bde3d0836ea5eb0a6400a52f38bfe27ba978c2c30fe14bbe10883a706514bb63428b86a5d707ec151809b1eb64ba636686c70da211b2973c77d10293d7612282370dd115a62b483a707523d722b4c32925c215a464887f4a5cb15042a18b36a5c70e1c0db816aa5c3038c19452df913a074a96ec6d114ed4b6e3fa92d9874a0e8c03d52d78fe61fbc1d28c909ebb01ec6488f5ca5ab19fc6cd871b179d4b4e3bd881b0a361b32894c63522514b461a18ad0a4f70ae493d51dd856a4772967c7a92457316c72b4009801248aa916c009245948de0049236a47b002491e5229801248a291cc00924710036004800ca26b002489a511b8012446a648c0091921449600491249e4b002479250b3801242ca67ec00919f940f6004903c9a4f00246934f6580123d9200ac0090029004e0048012802f002400b4e7d801239f2755c0091d553b1e0048ec6978300245e04c0180123002028c00900a1014e0048052977f00245df407b801201ea5e3c009178d2e560048b94979300245e452cd870e0e04506c1b714194b2e23186caa59300244218013002e005402186caa58f15142a38327041a00fa962c18b22c949be33f926ea5870d447e552c1801244d43f892bf859a0ca2829c009002e414a5e1c0090c7e19045e152bd902a370419e52bb801239f43a452b98012086c8a286ab09e248da91dc00924754ade16592b583260ec2959c2cf059a0caa958d06911c63582957c5d91d5141460e5861920a14ab600486d5094a12842dc8050a55700245ca8708a55300241d283a306f601ec5e084bd0ba54156004801720a9375600483390d92375436352a784360c9a793c1bf1e4d434e86985808c0300242fe860100f53a963ab8ea500054a9694c85510a9e26ac3e189a0a5332d4c730c7c316a103de004929b253a398438887350fda2e5439e8187032203dc94c838706520cfc14e81ff14322d245a792a38f3a372294fc0090026005c4a640f781ee439694d929d16013986004929b0fe20e9c89a83a109ce39847c6c70d0e0e0bd414f4e618012398407b87f107424a6c94e8f71161e44d427383a71cfa1c3438382f50eee21cc40b86451c99398600480f70fe20e8494d929d1ee22c3c89a84e70e0e0bec3bb83d310e521ee18590e490e7002400a8013002e249207bc00925364a742ea8f85253e0e9c89a87ed1cfa39842738b27168e4a8c5a780f71f1a1c1a07bcf85102a3e143bc877719ae1e9c4da89b3137a31946468e450ab6205c0cb86130c8a37948658b370afe413407b80d310e621ea951c00925364a747c2929f074e1fb489a84e72546205c40a851f0ef2335c0de8c9aa54700241b0870d0e0e0bd4950877707a60052950c2f3053d4a7e004929b253a3c943f8819118662d24388879d06520c940ff834f1b962d3a94ec0090bf217ec89a8f24a537002491487eea533)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2c5bc830d1ecd50be52987cb161950b640188010eae2aca9f9c2fb05e61c22089c6392852122c24c801d0822110c1d7942700ee50940ff8079003200540b482fb0ba61c1c30994210a923d6432781130dc2089466d882327e626dc1da942b1006276c4ec8ead19121a645828b6316ce0e44789542ba7e62b845be8b6916e22c3c5bb830d0e9e0e4476a411382261fd4372820d1c1d044e0ff83b502264fce529904ba7e62df2089c9b7022649cc825411382262dea825d04b16d150a600e8441087a1a8c2729425a84a509e0df81b70ba5509600a891d28470bcc0fe542187a60f4400a5413a82619845878b05196e2c1aa0fc18302d14fa636e866115f62c3c57f8b0716124fa4581541d95e22ba45768af915ca4a5ca0254138cc22c3231cc5430c7120b65a28b71105a2c8aa03cb671b0a2dd24bbcf4d12ee37aaa02caf115d22bcc7a68ae48c7318e404d8099003a1044a0286a3280e12d426185190a1a145c860843d0932127436886df07aa0ed4a09867313de070c199934f28372bdca0d8b0b07225062a0dcf7715c60e448e8534f86460ca41a6925e86670e2c98a818b03fa0774199832d0286032ca0d8b2f165a2b3c599874f0f8a4d3aa0dcd1728332db456e8b0b16e62de43e6830d0e9e1c54766541392ca1fd489a931503fa089ca095417828605140c480eaa827504ca0ad07f15e9504e4dd8be315e22ee457954118d0a1adaa07cb2f0d0a2cb29e4c5d92791501e31c809b0132501c1ea4e79965e39e4596540b803a10f47ae940aa81b1f2c62f540b83fa01e41515409851a2cfaa03d4050d4618e404d8099003a00641da84110c7e500c0a4816900ee01d40c1818503021fd4860843d0652126424e848b092e1b4436f86730a421d343bb82a303fa089c199832d028a501c5bc8b5d15be2b147bb8cbea80f4f7c83f89b511a63d544dd8be315e21adc3d086851ace0dc458454058c72026c04c801d0032110c1d7807702d2500c1ea53d7a7ae2caaa01c63f0ba550064ed8802a7ff2d8c59d8b6116324ff62278a9aa7e71f0c3e48b7482272dcc5b28b6d16f2483c0898a6e97cb2f945f5504b936e4fcc9fd927320962dca9fdcb630ec22d829fccb7b27ef2df459a93dd16bd4fd63d38b6ca7e720044ed8ead198e1a649f2c7a716c94f6e5b78b5716da2cb41eb8b3ca76f0c8c194834d01cd18e62a18638a60b0d6498253b386b20c8a8b6cb7d1686185c5ae4fafa7b62cea559cb570c2e2cf231cd3b30796007400c83b508224f9436d86a30d9e1b7421e93b700aa01dc03c84e50c2618e4314923f156630b43fa87ef22da03ac1bc87b10f66051c0fe82271f5e4f9c3ab880713b637cc2ca86bb163a4fae2278b3ea7cf4fac5a24faf96e22d5c59e8ad916d62afc6ff8f219f5e4c1a559c6130db61b743678ab327ce1edc79093f196422df45a18b7516ba2dbc9f4d2971e993c869da86db0d9e0ed49e293e91e42200c4ed8c8f27df15fc0778338a7d34ed436786db076a089c790880313b6277c6478e450af64fa42278e7916394fa63678b57165a3e9c2ec8df69e432d7c5918b3516e217646f64ab38032039c9f4832915662c845a18b751e422dba559c3b5276a4f149f5880313b6278464788490af62bc42278b17159a4c1c55953eb96462ddc7908b70a7d30de40fe832d154e0eca9f2d3b3079600741da841108860ebc220807909d648fc24c848b0daa1b849ea86130c7218a44db93e527d230b43fa822506f207f41138af927d62d8c5b093ed8f9239e29f5cea515b236245b553e996fa2d0c5ba8b6716ba1c4c34a81131bfd4f963e893e4936f26dc5b1868516c14f9e4138cfaa7cb209c66d8af127832be465b8aeea76b1f0c3e28b76a767150c1e583b508224ecc31c851b0a2e18a428f923f27a2371c9f153b3a76a0f2c1da8411278215249db84990916125c36893d509864ecc9f1d3e316fa2de45a18b7516ba02a605487a6a7c74f149ef87a7136a26cc6328c5927c21f0c7a58c9d14954f865af91c116694f7e5b98b3127862d6a9eec5d91cb94f5691f877f0a414ede2a486a30796007421e93b709ca48fc2e9877f06fe1b040fe53b3a76619c29e7cb410c2e2d6a9dac543079600742088443075e110403b8079247e12742458549276a184c2e786290a3e4f3c9e8c8290fdd4f3e9e893cf013600645238dc70dca08dc9ee838703f24f4c9ea89b715dd4f761d98379041a4f3611b81fca76b10441e583af003a110422180790932152491f84eb2782174c9da837f06f61d343bf86d90d8207f40ff8225274e4f345bc93d996ea36cc5b353cd876a4f149e6896b27b2316459a8d9d16514f3652393cd17d61a749edc61716a94f664b98c6d27954f5e2ec8b54a7ab0c3c13a833f27aa2d945b48b3b07ae2d529eac69517b226ec57887af196e2dea9e9c32306520d5c07353cda79e4f349e5c55d0ab2032c2ec8325067e4f2a9e8cb7d16ea440c5b353cf96562cd48818b2ea79b24cc49c8c5917b22fac3e18802a7972d545ac91ff16b54f2672e8d8716e54f1e59d8d85167d4f1659c8b25167e4f0e2ec8d86a7834efc25a92daa77f174c1bd87f4a77b2bc45748af515e6410c57253bb95da2bdc57a8af315ce4ee62ec8d38a76f1a8c00e843d09ca13ac2e9852106fe11c436181fca76b150c221844109d6122c29053b3896a) (ReplayFast.packedGroup 6 0x4bbc57a455f9cba2ca45678ab506670d1465f418d89de43040c685f30666032ca2385d5076a10442a880eb01ce0d34191838b07ca1f7c4e689d31b4621242af8b31270a2b3a199c18d0baa10442a885c7066626ac4d68d8713290cce1e883d3076a5084290880d0cf2070c19983292835063627785d5082218440c8818d27be511c1da813f1cba524c57e839116653d061498f410029527e3e3867d1a75527664a8b04a937209c66d54978d9a26daa43c543290d5226a448d11065f18e419754938f4e26d464487df16ba352c562548996ca34ec5bc5487970a044a9aec09b07a938565958e5d16c9381e4b98bd918da26ec3d3855916612e162a78d2287cb2ccc72e8b78865f334c64487db1af1044e19783e5170a381c2a181129c0f42041d183a506f201ec272870c82272e1408983b5292e38542a88e070db610bc4d089ab0f865222703ce15037e0cbc5c293f3292e044c1da947b0e0e147c9ae80171c121f0c70394869c2b525c1978b8527e61a8c1f28113076a153c2a8949326f202544d089ab097a51ec86086d120a62a0c3ab8e14a93348ec1944b858a862e12a4bc3cb07c92e161f2832f02260ed41d794270aa2524c5c2870710224d7428f8017292e1c341bc87f4a92f184c220809513561f0ca4694958daa1e1a5c2c2fb170a024aa49c5d306fe1c32a43c01329110f962a183e4a8cb217c3958d5687cb0cbc1f293f302261044a4381bf1546005c51886db29263824a3287eea92706fc009801710e6184c1da87c7291a523e0099053002e26b431593dd1e71521e19783e527e6044c1da84110a9e28c424c84970dbe10dc36d93790aa2249c4d3948721020e2c89a907f19864e12a43c3b5135a26ac04a8925124e269c3d38e5d137e17644248f390ce6070c1c8834307d928c6a3d8a310879519640783d487cb044c197854307c94efe5b28b7b16f232dc5b643e5875e509c1f29455075e005c2218a3180f23e321f2c2fb0e0d0cbe0898a31065e5194a2094870fde1fd41d183a500f6139421b8431277e184c40783e4a90f150ca4354899342184ca445487822628c4a20832f290e1b3c36e8551291d52466fa920ea91f28842a79455007e3cf2895c30d0e9e1c548955487822628c4a439464a91b269c68789a0a913200c68689a6a90f1a8c1e5948720960cbc1da83c72912523436886df085e15444d389a1128e3ddc62f548d8c26153c1f2548ba7c22df2a44c3c70d460f2ca438613065e10442a783e50932125c21b923b104a4d3c33d93c287cb15242a8809528fe268400f899512ce0f944a35487865e10442a894630ba6153ca20945506f6269c4d68d1701960ca4835548596ee2c8c5b890431689520e3ef85d91e262cbaa40cb7716fa2cd45918b7124ca2d7aa3acb3116e651d45bc53b996fa2ddc59a8b7b27722d7aa3fc78514e551f681f8af8a8f71394203843ca8f31d5c583547798a62ee2a32c32f02265194a2083d4a8eb2c7c5ad926516d951ce93f8338a8e32dec5b98b1f16822db4824d20f089e37d454d49f3a09227caa37c715161151b638a8b76a8cb150c089841128ca203c31587ef2787153c2a889ab132a26b49e189a8a8d7153c2a89469935626b44d493dd134d0cbe04c8991284d04fe09f832f028d519e3308b0ea8cb28c4351811307a6153c2a88041007a00fca3183390ba6507c0b48077030a060421e90c10652126436f813f06bd28c62a18a30a8c726442038094a40b4814578546189165172a2fc3530f795176202846ca8b7031408350d992e62f6448b89bb0f5a2c7c5a090d916d9515e5848b0523fe2c2aa29c357064950e61d682d09463044c1d78a3128a64efc3f7880f2872208ca2d543994620ebca299439022610449df87ef101e184ca1388290c52515ca28545b8a9e516aa04cb1d28122daaa2dc5490aa2295aa29ca3102260f2ca29854f08821b542a8932b13564e8c4d05459807e490aa29c41128a5515e00b8013132a440c49754538aa2153ca25c03f134e01044ca892f06720cfc8ff5439878e28c2698cb7728722d145b88b2312d630547a64a31875e509c08994531a620f541d7942728aa28c4a2585d29a630ebca13942907aa0ebca2a8411146234c2a2ac54f0aa20252698d4030ba6005c009891d1c12204431589ad1e72265449786cd0bb234c45374a31802e004c5188442a3872da459a8b7716462df45af867f2385514e0899440a8a32dec68e944ca89f513c3e587c91611513e58787cd16ed51365b48d8516ed512e40787eea89307fc13a541f8182507aa23cf55161a1f345ba5445939e35829efd3df16f1510e0628107283e051aa20c54f0aa2024a6bccb671af22dd2a1fca470fb950f65c48d60a8773434a16543997d62df2222c49709d61112a18c07700f20ec2a14c48b080a110231cca4728622d9a089c5430c72007408994290d4650cca1b801502ca06fc2e98991097a0a7421e87090da21e1aa1bc2f7286b0a5c0fe5433879a0f3c00a5429822618e41d79429037e5092a18c71316e92f965be8be51ecd50a62e98165284b0f1c00a504ba76a412a9d6c10f15a13d9e0878ae0822718e4a1484970916126420881130d461b4436f86db284a26449f98015275a06fc9f9801503761644a1087870e1207ec0dd83b5067220a419f87ef27f250bca1689db13c2331c42487af15ba)) (q (ReplayFast.packedGroup 6 0x2b0c3e3830d1d9a0fcc39588ed11d6368c6f98c890aba1adc6a080cd00d105ce3d389bd137e333442489f32a3605cc5d88aca82e71e9c4d98c8d21e626fc42489bb17c6399c4da88d319121f1c4e487df09be42f40b9951d0d6e1aec3d0845306ea0dc47fa82df1fe554765d88ad89feb0dd41b882df051505ce0b985e51aae345c6628ff4aa372ec456855198f3a254aa8bc7050526174c0ac807aaa2b044ca78d47b29e21c32633c52f089e4704633847caa273424732551195ce53468e08aeca5d7190404b80990d46150c2a48551103602443c186d10d8210f40fe807925d5523e2a1948e9b5b36b43d3548fa7961a8c089948f0c56154440d95092a22174c28c8dc129a154460b48077030210f424c84970ce5523e08984110aa2523c87a93dd0ef25366a6c9440a7bb414c00a8f391c124f744d6548f8a92154420893410c2618fc9ef948f0f4e00544d98c8d2a2654445a15513a78a54462bf80ef2a1f090419e550da8222dd2a85cb5917722d5aa84cf5b2881540e7c78a90a9fb2ce42ec8b24a9ef51ec51893a30029523e31f948f13554f2e9e594b90a8615443f78443088211141d78077093253f4a7c882929fa4f2c2a183af2a061c34a5c811329ed541e93986950e5241eaa82cd1702fa3972a81d3cb297215442a18445075e110c03b8441093253f4a7c809127a2025c04c83af022619042e9881b036a3aec3c154ff861a2b5aa7ec543088601e403b83af0aa24f2ca5c94fd0e0e1c34a778f8ca9fb4f2c2a183af29721544221807702d2174ca1487f5022653f43148e0f29fe1b94a80c34b299553fe2a4855129f63704a6754fda79652e43f788292796150c1d794b90aa2110c03b81690ba6184c3fa87ef2852152408984110c7e202c70794fb0dca53f499c8bc2a9fb1b943d389b51366334c64693c70afe03bc93a54fb94e63d6451454f3817e00fa9e5c1132796150c2a88d230886110422283af00ee01e424c87070e1a4e8c7c681fb29de53cca7cc62d29c953ce04c94f30f0e53de32094f0a9eb17645ab54f38a921dc436c90e9299e53c6a6a85d2a9df05a497a851f0ba54e8e38382f50e19431e00993a29c832da48638e40a9db50bc66a53a39c122a0c00a93a326b519be68e866e9ed71de47b554eb846a07f2337c0131c122a0c00a866f125d53a610581fca9cf025c3c3428f8ef20a3c38453e59dd63cdc500864110162a4c38482f114e54f2e0898411288e18e42a185511a46110c2208445075e50a403b807909324f2c36c89b729125394309862b27c953962e98673035a05a2a44c63929114f2e2a885490a861b94a7293cb0c5618b4314947f28823d641218f5b299e08929e5c639288e4f2aa72c639288e174c0b481ad0ce64f2e9ef8e070f4e26d46698c651912501c3ee93d70716299c59793cb15e55316a62945b84760cd419e835128b5538e10b8322a9c3209433b81ad03b9537e192827106514f96a2894a70ffe276c7568cc70d2a4f92a44d3df29121e9c4da8cd31af21a549eb54dd8a322642a6dc62d2985536697a8708a9af0a4c38654d5836a058c19e81fb01214dfe19e833526fe00faa69d41f06515346009911b0679533e19e8335069a47d2a66cb3f16b252ec64e54cb866e0cd401f82411f3d5326133833a97cb2f945bd4df59bea2022a63c24706795316009911b10860cf2a61c499092e19c2a60c3bb160952fe1dd8b0ca97b1d8472b54bb87762c22a5cc5f51a4552de0098168a96b2d9459593d71cb952ce597808f16b152aea4e87df1d52359aa53c7570ea22daa089c54f022504fe31485208227044c277813f29561a8ca5354ab822613bc92951d3878e474a703ce0729562cac6c28b2ea957381c70a8e5d1b0a2dca9f1c2950e1904fe2a7813e9c832da47208b7c827f150c09f4f35a41e2aca2e1c63f0eee3cd209fc113027e13bc2ea84111a46349435186d10dbe170c9f185f300f652c42a894ab24764edaa58d3f3052a52be384870d295b130c3c354ab876a2bd47bb87a91366316472e8584a7c7348c20885490aa2171c9f193f3247e1c1c04a8786a7c70ed49f18bc107465296414903ca90f06ec7cf45c3879604fe08984ef290e1a8c2a794a7294a04fca4393f30d46044c27784110a86171c69287070e1a1b4436f878728aa0a4c03d85f30b8552a66ce8afea5df00f413a45c38baa4bbc0c688290b855296a4386a3022613bc2a794a5294f150c86054a58a9e150c09f93f30226175420885510b8e1c1c3bb83d3284237047cf9053275202344d645c3a53a184209fc1130b8604faa51c5f300f552865898b39167e499459e54938f4e2bd2a47c093291d04fe2a7813e8b0b2cbc2c28b34a873390c579541b939a271c6638c590f4e20045bd4cbf9cba2cca2c2d20f165906360c8818c827f150c09f455f96ea2c845a18f4d16dd04fea4386a3022613bc1da8d250b0a430424e848b092e1b4436f813f0abe17c42a48cbea5df2bd4330925f9cba2bf265fd44f1052003457c942d13b6331ca0a455f89de157c0c8861100f6209433c81b124be0f5417b82f305da0b441d680d703fa024a2afc54909de0ed420893e30be601ec4128679036207741ea859905e60bb4a1c418d83260ca209fc4ef218206342f885fb178213bc2ea841107a6077c2a8813f01d6039c89a8f62827f0ed409f855f134e) (ReplayFast.packedGroup 6 0x1044308828f031a2bd2147c5d50f4e32fc4da8c65031a5442047c06927961a8c08984110bda349436f808f0bda2cc45bc8b0b0baa33c464a408f89de17cc03d8411011e17542f68cbf0be60a3ca2382d110a632f44e642d18fbe1f6c38a8d66851f0a3c18882d1052647549bf88538aa24eda047c4ef0be601ec160838b0bda1754208808f288e1e9c72e89b5190e2cca047c5c70e1901a6034808f0fde20a49e5885300d227b404787f52a621f4408985430da60e2c351841128f610f403b84cb09d6383c44f8b0b16e62dec56e8751061a0eec72b89e110920fac19f8337064e0cd47ae94f2913f152432986b1289e227c4a88b0915962bf41a18d170ea2032c66a85990c2615442e094e492a31ac4329889f0f4e26cc62c85511cae3dcc3a686131452174c7ed8eba913f2c3c59a8ae116460d0c18687a71cba54144dd89bf0bd2324c424894b12a24e141f988ad113e0ee41db8a319f92011c0e9485380d227b49e5808f0fea54c44298b7b0a9253c2429c06913da4f2c04787f51462150ca2795310822214c2a487a71366316464694cd297a3cd457d8b07252a2bfa79ac3bb1e6a3dca429cb7116462d7c2a48b350f4e26cc64689bb1a122d1472e844f10a528c603489ed2796023c3fa953102261ba42a1877f28f610f42758e0f0a9211c409f834b0aa2540493a80fd263527b64f693cb00d2023c3fa9531146127b69e58069011e1fd4a9889ecaa6735dc35c55318da21b7c21b913515ea2be4820952f9eee1ea44d98c592a5b395c57154bd96ae52f4581552b9f962a9a092c335024a0cf2629cc5312a554a61dd8afaaa4f05e41f955258ba615440b45523936a26cc6328c590ffe54843b08b6f165a47045ab552196ea2d648e08b2ea96752cc5ba551b9006546ca5d551f90863e7c19d551b8ec2536a92dcb71166a2c8c5a2855d24b624ca975c7a718923fba70dc7150f2504ee1c5810181960ca2047c54900d2040404793cb02264bac09d86d30a8651ec21e84eb00ee502ca5384710efe511ca788e1b0c26174c2908fdb2a2b15444c7413ba796044c3518069011e0404975854302750316062803e82c7245c4d1413b8822209409d93df02c61e9a09dc43d09d601dca3d86e902763f6c2e9862928c251fc12395090d9904eea63947f0c5219c433b833702761702975c0690202023c9e586a30226104424c849708721b4436f92eaa9ef198458152eba88e209497586710cf6184c31494f7294e1ffc4ed8cc729264d3c0c5913b0b3204841a680d7067601041208842a8335064585839116f153dea238b0f16f62df4570946d07220d0c4e454f196160eeca3854ef961a2c0c2ec8afca9db0eec58554db87762c1a080c08f00d24f2c089854302013e565848afb1f2a2c1a31ec1bd0c7952a69e78b7a82c7511c4da89b3191231640b1948f961e2df4a368d60a9171c546b054859b3a2c0aa05d48516f518f60da85d282c753343a8941a8203025c35181010dbe502c9bc41018132264404b94470d461044a45940b0122058c08085d3066e184c316863d067e4f7c3d793b9136631646df94cca917209420886d129b61524975d2eb27bd506e72b8b0d29522c0a5e5c62d0ba606b433b408f9796023c518c1130a863cdca3d8a3129ee1c3475d94d5037a174a9f5c61715fd2f2e034808f13db150c7f9408f93da01a49e586a30822126424b84390da21b7c9f58bcb0cc22b9c57b8af51eee023c5814bcb86460cfc2a492eb16f64f3c5e553eb904a19ec338862d269e2bd47bb8af90c2653b43a685cd0e0d3fcea3d843d14621c1c38693a300ee0064a7780990f0d27b69e594311fe61b444f64ff3a86201a49e58ff313da104421c86df0a924bac5858b7916b62db45bd8b310f8e0eec3ab85d92836378a975c7a7136a3194a4587a713663164a1792eb285a0d0c1dd8aca97974bac5858b7916b62cc47b98bcb23814baea1787af13663164a1683bb161a2c0c57e83d715fd3fcea188069104a4f2c4f683ad0d46044c24c8497298619ec316862903160ec489d82c10b320d3438481211b820cea7cacf4d15fd05ce5b58b1d1f7a4fac23e409d96ae254c58b4069a79601a43f787f50226150c2a48551013a05cc62581d50c2618fc405946129f63e5421e86e92a02383a7cac6df086e44d457a907f136632344c780ef0afe2ba24c7c33d1086543c02041d5903653742e941738a864f2c351811321ea53dc36f8437226a05cc38385cd103505cea848dc1002a4dfa04ed3cb00d227bc2a18551022619049758091103653c42a4874d0dda150c3fa838b0fa21a3408984110dbe10dc89a95170e1a174457a819720fe3ddc4df884902e6042407e81c103860754a8d807b054a263c83f89bf109226cc64689bb1cce3ddc4fd809d17622b3a04ed0bd1a2e397404e8fe50afe41347ca498f97622b520b9c35f066e03bc5768ae920fe26f46668f7713e626fc42489b3191a26ec733857f02e6397404e865505671e64159879082e72ad47e38ace813b42f4a828e5d0bae19540338791131e1cca034d3cb0d46044c208948f012e065c32092eb0dda3bac2a185490aa2205c40d80910e9a079441586532a2a126424b86df086e19cc18895170386075c0d781d903fa01ec11382a505a20cdc1c5833f00d22de404e8ade80d305cc5118a6515422c2c56e8b6d1662))) (q (q (ReplayFast.packedGroup 6 0x30b40898f350aa21044372953f247e26dcaa4904b29115526106855127a620ac8948b93102d54fe4d38093012a19be048866eaa03532c19e834d2a79446e03481131e6a494c0b98441093a110c03c8077185a50a4222855108221b9488d953b247e1dfc09f9500a4a7059431685d2a2371544616862b0ba619cc0b2881b03ba0d5c88d9253041a527ea2094550f05494e4db863906ae1d34a848831061e032c13a822724a61a544b58bd9182a26ec8c793f4a4a72d9468b8b2aa237170c9d1923f2236414c4d681430196345a0b9c06902263cd42a886a324a61b3c36d90c100ee13ac69c949f185a10442a4953f02e544a61be829703aa500c894417399360d3c89880ef064e089c0658172aa8f2cb45b59545a4be361a0b9c17316de2d0c590954516b905ce9e28173165a2ca458895458a5e550e22790d282e715744998939182a3424a8585d91b0e05caa9fc551247e1c344d68967128e26ac4d4801f06fa17642e986131bd9527e2a8808f24b61524238808f0efe04fc2a8953f0c5a527aaa0d441054154fe047854908e21dfc09f85510ba619c40b287b3299551ae7188f12a787412c5be93b996e22b845bb946d0e9e4d32929c06902263cd4616841124a61b44369843d00f213aca3a939928d6104479a86d30da210f403c9475277215249e185cf071207eca6753b98da24ee42a886a3087a01dc27584110ba615249e1816527be1e9c4da89b318ca3164a9094612a7e148436181fd06fa0ca40658d170ea22ccc5948d9d164954fe36081fd06fa4edaa30c5490d465184a9553998d46209436985510a9219c45e586130c5251849cc952aa86b50d400a552ba9f65424a3f53998e0e4e8c3a690551c12414c9cc935aa8eb3c2c4158a01102a205c97393c30ef644a632080149e17154431591290ba63bac40d926d02ca1d3400a90551c122654150830d0f8a1c547858380a8d748fca355463802a0a5c12081fca7331f0c1a18cd4a4a701a461686a302263cd42a88411233a1ba421e807709d64f4c1c5939924a6496c2a4904b28ea4fc43d389b518ca32247899520a4b748fc04a93dca4a720942a486712276184c31488310196496c9ee94a720961ffc4ed89d91be632242af8f1324a54f7638393a30f0d4e6603481131e6a1544616919d0dd21a8c21e807727a60e2c27584110a9211c49cc93dd28ea1e9c4da89bb18ca322468495211e2a17b29eec5c3274648fc04893dca733044c79a86e90d4618ac2e9867302ca0774418812124e9494e5b98d17165d4676351843724760e0c0af93b69e6b13941d7923b0d460e041c1949902ce1e0414a829128c501a673c919d29721fd40348e0f24a501a62a1919d1cf252e403487f5075244d427283a70fde208c3d98f350226110437086d5193644c40778fdb044e387c2e9952b064e184c52f80cb265a513c4db9399294e441c4ed8c8f1be61adca85902d16794e662088b69166a4e646a4553d8c7a041a52dc09b14b554ee04980950122431aa72ccb7160946762a1919ca827091c19a53e9a9e6490a8cece791e6a01a422086e10daa4674a0980691cf2110424c844300ee0ebc2228d23022654dc19b863d1fb6174c3148551299546760348e790882126479a949b00d239e422086d50dc212642228f350226348c1d7844300f201dca188313233a08840fc81f700321c34a7c94e50efe18a417e90c69fe750c41914e798a864fa403486db0d9e1a8c79a811308224304692947b00ee01e47f987ef0fea1ecc1d58549064e032ca278c9b22623f6c11385d30c264f9ca538e790ffe276ca9ccda30ab94fa62a180690db61b3c3518f35022643046928ff327d154de3d9835522754fa627586db28f63494351807728624674367877f0db615242a893e908e204fca9b94e529f2527aa9bc7b10f6e2f2ca65549fa996263c1aa91f4a33b154469c4f3580d2467479a86cf0daa150c220519d80d220742a187ef0fe213bc6918bc10596430283bc7b310293cd62a1811300d210448ce844308820ebc37090771e6a2b8ca9b8b2b1666527c596553795ee1f1ca98ccf1113d3cd603c85511e6a08840fb9130a0ef023ca98907715cd54c604794ef00f2154479a81ff044207e43869447136e54c45958b3316521a641c88b89290554c64db863924be54c42ec8adf16ea35e4186874f19a654d64cd8792aa632d745aa8ad514960e44a7ac30d1da94676208811300d2023c36d86a3218215242a88f3518ce4674a7a4c6795f62c345818b0715fa319c57f54f5a9ea156457354f59272368c68489cd0bda1f1c44f54f1a4be2cb29e5d4fd1685467603486a32182044c2a88f35233a2b9a92fd4f516dd4676047907795da176457b4f3580ee50c469cc32906460d6c073408f90424672034d3cb00d2023c2fa85fb17821a8c2088d39197a2bd269cc5fb178217d465e85d51cba2b9a65ec3a710a5023e03493cb011e1b4465e4cbf9a72265265ec5431a490a3e83b8c94811f023c034828f16da2dec3ab8b79161617542b94c87961615ce64a8caf1cad0a3e04780690baa4f2c351828f1a4a1ba42b991f10f4e26d44d98c8918b225445868b7d16de27b63ab8e56851f17542088439051d2546529889e851f32fc832925e811f01a49e5808f0a860a3a44fc3110fbd17b65b78b4316ba3994590431187222b8a147c4ef0d46) (ReplayFast.packedGroup 6 0xcd413881fc94672dcc5bc953f16c919be7bb8cd48adb1f2466a449982ca0e22187cdbf0ea23bca136c51b0a3e1b32096d43504860052075c29103f901a603481130a86154418783af179e0c3c2a1844302e604b4220849d093201dc1d785510a92044c13687ef0f66208c88d80eb03be15b2222c551146509b62a1812d03aa09b4187844300f205cc22086e1044a01dca1483af088a154403481132a760ecc1c181651a9915b60a3866e84db04b42a1830f08821b84221807900ee07540348173022610446c5808f044a150c2a8826d0ad90c3e2a1812d0aa201a408986db28f60c3c5e7d23f1b790c3e09685430d46430403b85490db651ec2a8817302260c3c3f787b10f66208c0758bcf223718f419b4bcf83be4e7c337c107066d0c3e09685430d464304275807900ee15240ea86db08e251ec03481730226104411a866f0efe412c2a48543179e52049f893c5294e551c8ce830f225205941c183890716446a8cecb1d25262d62894cd4d0716150c2a493f12902529c18793b10b9e0e2488dc27f091535361c18ef90b9e4f54a1a4bcfa4a604fca31466f8d4609b613687b307663be46f0448b8f8a1c545e78f12861f503c342954516dd09b640b88150c7e3d6c3c142358aa236f20eac6cf0daa1102096c06903aa1fd43f7848b0a8604b41d78551046a1c1c386925b10164b4a11ac48b025a1b9403481d50a8650a41d784450aa205cc0898411289608d49e8877f24a604fc197801505d209b413382fc846b10442a8812d091601a40ea944b0dca1fd42a183af022644a411a81fd04e2378211ac2370dc907562458543025a110424e849928520ebc222855102e601a408984110dca0754a9d925b0efe446c929813f218e0cbc14b823504da0bf20eac543075e154420881d5247e4e8c2e1866f134d07562a1844300f201dc20881d51e1626dc2a1919d065e026c31f8af50c720c3c6a694b4861f19cc0ee83b3061e3be41a88274a33b0ba41d983809e1715444ac448b8a8604b4221807928520ebc22284410aa201a40b981130db2089424587f51e164f448ce923f26fd46769298551092a4ef4a954f0b8a86110c03c817308821b641129429075e1544034811327ca46744ac448b825a150c221807902e6110436c8225093250a41d784450aa201a4089841109163c2c91f89589e17154424a95492a56150c785911ba91252d2785c629274d12560498095012251fa245c12d02e6150c221807908821b641129429075e1544034811308224f94785919d135226b49e489aa825b15440898dbd22364f7c034854309161264a3d85490b76494c24a86a30aa2044c91f919d28c215242a185bb0c5217044128677025a3aea9ccc75116f9446e2a881131b7a122c24c911a891715440898dbd02e6122c9ef85430da210f4275947b0d4601a4089923f233a4e642a193baa78b4f145a152d386fa174a8cec1d5233a3be49699434a7bf05cc2a886d302264f7c9bfc04126fd4f7e03487f50a861b4421e84eb28f61a8c2a88113247e46749e8925328c24ef631485d306fa07f436186c1027d4676894838903fa173c360881a89171544089848b1b7a446e2a1947b00d248fc0b9854927792f964c286f49727259c5f2932a892f1e9c4dd8be32809122e2a18069086e4b6c35180690226122c24b86df1726154420894690a9210448ce93f927b6446c91f904b27be4ec43d386132a454ec62e993d502ca518a88dc41127f212b42e8911b07123d9413f904b27be529c3d389b52966261434286fca33b4d042e685cf247e0e0c8948388972715440898dbd086e1b7c24b86a302e601a4089919d276218a43168b92a763125c03493b10ce1467631586731036070c88d923f0ba6057c03d8291070207f41c58227233a2de45b78b7528ee1e9a8cecaf51eee1ea44da89bf1912212478a8bb197622b6a88dd4dd0ba23cd614e83889ddb48ec776949882e7150c034811302e613bc6918d2524760e0c0b3919c82e7044c0b98499088215243518f350b7616f43db8327024e326a79ac1730932110435185511e6a1edc2db8d6c9e6b044c0b9849908821a8c2a485c10b320d34093833697cb007c8218994865f005411a943482e701a40898f350aa230b4208817308861104222942900ee01e45f286e10daa446c2b6923f2a020e2c4db8639065e1a545ec8cd3139e266ca618adf16de2dd4a90c74f108954061c081f91a71530ea1f8d9b0fca1334a3ac5d9165d0cbe4db863916c22d9c56b8b6327ae1f143a7830d065e54d20eac1650c8207522b6c9ad128e24bc4d589a90cfa1c942b691c0a2371544616808f24a654ec91f877f027e431c14b8d518626090417e4be582e6110403481131e6a1544616841122361b64a6194752a0248fc31c8be51aa2522682593df29121e9c33f89b518ca54826a8cb6516ce2cac56b8b5506863542aa4c099012e05943c2838903f61b32a80c9a7135a24bc4d589a91342176449f547582e6110488d8069185a1b64221807902263cd42089474a98705cc220911b0db201a461681131e6a154492995012a921b64208882517ca530c3148b93124e26546c4892e9727005414b8b92aa93110c03c8f0aaa0301a40898f3524a615242a88f37247e0104a80553f94de2e246cd54b396e62b6c1a194b2a96b52d45b3511ba23605cc221807700d2)) (q (ReplayFast.packedGroup 6 0x104ca99469f8d3e01a253fd22b0f4d17de17e87110d422e4c39b91250e72057ca2d854914fe1b7c2fb93cf071648145b68b7b16f2460456e5205a0fe2be44dd8e67136a32247838b6f15be0c343ab87928bef057c2ea81930bee528c1c183b5282a2be44d98c59136a322474f93db22da43fe3ab880694ff1524a2d871121fe2bd4a2d8af9104a2bdc0af87110f8650ec3098a7f240950ee0af85d31bd61bfc38184c303163b1c29d8677076a50ea87fc15f032617dc1c183b528ea2db45bd8b79163e1d5c87f5475a9461e9c57c94c30eae4f6aa2dc15f247606349e7cdeb0c26481287fc5d529463a7c5ad89cf0a5e43fa902c5510a9e0e1c1c1829d076a4a94a464deb8ba61c0c1c34b9385fa1a8438892050a922e4c36f8deb00ee13a427984ed28b62dcc56e8b7b061a0c3c30994e1279d516e2a8854320964edc1c593c328b651d4a70d4e10ba5516e82587a7136a26cc6448c590fba45b48834deb8e9248eca4c923d00ea0b0c1a692710a86039a5c9c5490efe412c38886e928164c842c684e909e613b41c58551172637aca38945b076a153c5e789a697272e4c309910713b627646f98c890fba157a5c9c5510ba605942a7854908e214841978b929f77529c40044018df21bd42008685095e2a647dd42358a9e2f3c11a4deb8c262dec5b98dbf13b627746f98e671bd555be4c286f2aad72f8c5dc5205a0960bf490286df0a92502cab7874900ee13a427984ed076655aca2d86132aeb441cab9c9db2ae337cca02545b8aa21dfc2e981650a9e0dfca2d8471298a04fc6de556f85860b3cab5c5490702502c1da94a728e2530c3d35205a0961c443748af9294e48143a4807709d213cc2768af51eee335430985d30a9253848258f770f5233544da8c8922da4534a1c865515d9538641286710b6a5382902caf9240a0b0c1678380a96b01d48a7839d02ce4eda893cb2106272c442ec8b1685fb01a489382fd0d5a153c1898bc121020e9403d84bd0aa2496a189c2cb296252d484042fd86260bf4a52c6df0a92502a189c0690d5a55ac17e820f2ac50bf689380690d5a1dfc37482fd27a22f0416594a485fb557c4dc85f10fea0e941d1831300f6087c29c81f709ea12d417e942587925092ab5c0690d5a55ac107826704e2153c2a8803f067155ae89380690d5a557ca53877f0dd226e4ab5821303ee2f049e887f507160e947bb831300f61ea429c89b3137e13d462c8849096a0bf41da8e952adb4e1456d556b8d5a557c10f82cb2ad31fd481e85f11051559630c828c85fb0e2417e81650029557e616821d1781449e89395652ac6557c2a795678aa22682ab2d23f053a454425e84c30e12084c03d878702be4fcc79a55638a9e55862a889a6aabf449c034955f0d5a08542a785512656496c3d384bd0ba21d5c4d9923b18b20e0c1da92a51001557e89387a72abe153c2a892a524b60a7426185d12ac1557e893806913663164356854f0aa2496c26185d12abe0a74ab0cf350e124fcc3c3555f8a9e154492d84c3012600fc4a387870eae1c2440089b9076a49d28a8d23f053a07f4261870905f21e1a893d04b22a22df41b08b7b15f201a4356821b15c21e9c5bb8b710e9e1a14a368a2b155226d44dd8c89130a399c5f18e431e263c3437a90bf0d6e05fc2689126996732cc400555391f623228a8d15100d21ab4aa9955d8aa2548aaa9d4a72096554c10a955b8a9e08d2aa9c3b518b945468a886df294e412caa983b51002276c66387a72aaf1524a384deb96da2c7c5bc8b731e9a37ac5a0862716b551d63099474aaa74544aab954b041e5504aa955599c222dd2aabd15100d2555610c86acaaa70e241c0955182be546a8a8d151240b412c9028af4a2a3552c4dc838122a20e22aa7c8c5152d5536a51849eaa9701a4356554999123c4a24fc677093e19d2902c3b52409414e0099052aa8f153c9bc54c3936631644dd8be310023d2c3ce94c2a94717bca5155458e462eca25fc4bf002d3fee03c8ffaaa6b06349db5205a0fe26cc62c9204aa57474c1c155238d5a153c10a89a6a40b4814400551b85960ecaa80c21d0d5939e65b68a9b16e5321e59190a916bd044e72e8b2c80d301a427785430226153c22141138226153c73c4173990e2dea089c6a30a8601a42779501022601a40b994dd978239be2e4914e8c232ca42978b1082e7150c03484ef02261044737842f0dbe05cca8d952329ba1842a91c5f3296a01eaa8dc5d507ca2bd483f89b5191250e2737c54300d213bc73755018a9e4302a76d23b1a7153760af81930705534ea0886bb089e2c726dec77f08e214849ad801515063ce49a494a712ce26543428dbca9872d0c590895316dd52d69f185cb229d52ce1c88b0ea9130b043864cc199821562734ce6912c53a064ab844f1d0151de58e8b591bda2daaa3acd0d220d51a65c4926e80d3153c034546186aa54f2a25c84515bd50a6a23948316b2511c789537f8c724dfa9fcc51f0f094dfe5ba8b2116662d9c9bf8b5ca7cb51d45ac4d93a1f60ac46c953df86960c929eacc4b29a54f26a5d94db0b2a2f8c4dd907f29d94ef626f87dca777176414753b1aa361ffa9d3c71326ff19fc3a8925ca5a7310c118512996762c645b493ff252e2d5288dcb6b16ee2c7459f8b59294e36f694b89529b170df43864d4d95b21d8456d4bcf846e) (q (ReplayFast.packedGroup 6 0x55de3e1861b0c3a2e345dd85df07321f7aab7c22d0eda463a1f2cb3308460f94ab4c4df0d29559e14a807aaabb17bc27a487d937e21244da8c89073221f43ef55579912334c3978f8109b63a7a01cc03b00721ae2aaac76d2a9f0ef44004593897a13d2183c3070b2538566448c650f862cac52c8a95142e55242f08e1509ba1f6a702c4111c0a01a27ffcbbb11be3ffc5c64d5d857e35728f9cd4123e555263108b8d177654ce2f191a70fbd54be2a48b3ea94b108c3978694a8e33f94a1bc1cf0cc94f2628191b8a68b334c6448e96a5ff13c40345155835a06040ee4e4993b24bfcaa44d0b9cae0c349a289dc98a701e472445f7a64250c42c644458f520bf61a18345155908d611a85f70d3e111439a82fd0d5a0ab457c4c2187421632222c235294a08d45b88b770e9e2dec570830d088a30843888f1a984308d45b8874f15c20c346108b0f0dd211d43428b7b14da2aa42fb9569071644d426585f90fde20a432987a7137626fc7338be310923efc3b28e11270a13ec29883b91739308611a8b7b0bee0bf43888c910e7e1a843c99499133a03746638c6b158d111611a8af8855b0ab468542358bee1a7c61082350e6a1ab422287352ad20ab457a44458d3e17dc11a87350d5a153c6108c530436083c1388d0d208211143e58ae2888b20041da844498a71a7c2fb82350e6a1ab46108c529a1708745e0908098a71cd4ab482ad13721c243a6952e855b0b2c39a8215226a12f47c64235846a308458594a70776395c4ee89e11cce212457a82ad0dbe555a156c5f70d3e1ba456e830d0f261e6438885232ad20e2c89a83eb07de17e427a833f0682070c3f784b90d5a2b0c4148215064216d40a080fb134d08d62fb869f046a0ab410d858d0752324435642ad9a1a08d4a538c21289e17dc9d88fbb0c26536ca5d8685055a1c44648873f0d4217ec1d4923706520cfc0c185d30f5e12b4ab789b4855b3084a278fbb29764ec43748235294e17dc34f9569226a17e43f788290a7213d425682ac8cdf395c57e42ada9b61e9c34289b5137626145f186f30dfa2a6c2ca82ad05be07b446c836b14fa553c144444d96b23ef43c842358cde529c610944f1a16261c4ed8fbb089a0ed4a6d94bb0e221a1437a827f046911363378c21289e3eeca5d94db0d0a1b7ca9493b1294e17dc34f844d10521fbcaaa8bc0889b194c68381a91cce2f8c4a986b50d6e00ec22682e1217a188a337cc210bee1ba43378711294e41fc4dd89b31cce31643c98e57061a2b2a337c475294e513c7bb956915e641fc337838b137626cc4df8e6717c6316442490bd1f76395c0d493c929b60b845208acb0d0a1ad41868fbf0a0e1e4c1f984d910be19648824c218bee0bf4388873519221cfc35094a702be17ec1d2903d18a648f46509147070e0cfc1da943704fe20a475780150c524c842e984ad18422db45b987c9241e4f6c37c4c21a94e1ebc8aa89bb0f92399c6104eaf813218b45c54c538bee0bf464883a502be1cd4a538eaf0dbe15241c183b528e245543ce87c916d62c743d38c53167d455668691551f753abe2fb82fd19220e940af8735294e1c447578b6d16e61f243428387070609fc1da86f5241e4f6e4c489dc9d5f529c1c18f77076a1ea44dd89b31cce316474a8c21908a2b6a2fbc69f0bee3abc5bd8b0f16fa1f1c61093db04360d2c2c690b307162ddc69b8f12a7b73abc57c4c219d5e2df42fb8b0f0f8e2dec5b88a6d14562aa4570953315f230843a6875b0eb24f6c19f834d0f522b1c4da89bf07220c3464488490fba45041f592570e560ee45de53db8d3e524c9ed4c218a922d145708b0f0f8e2dc45368a2b1552557419f834d0f522b1c4da89bb136626fc1c8830d2456399c646884922820fac3cc872b19120edc1dc8cdf1aae2eec42f8a091841557634f94930a9e1ab410a9566aa672b845be8b0f0f8e2dc4a35cb7728da4d363a7922aa21f342c4c34f758bc617846ab4eaf8d3e4d34757910f069642ca757c5f71eea2c2c5bc8add28d627844249533067e0e4475755339eea2bd49a6869f29265572a35cf750bee2c2c4f68b6ca69b3dd45b68b790bee50bc5b9934d0dbe2c7c57a821b06960c8c1c5946b1e9a40629a6cf7516f217dca17934ca98703c46be534d96162b745b9871516da1d5c9154395991226141ca8f12a4570e449a650b3843642cc3564f759eea443c2fb922b0f4d52b6a568708a95f03ec01f543b95122934311522ba85e26cc62c943b24562dbc3ab94bf100148ae4da8c890d3e48aca57874d27b552be3888d60a7b71ab4384821527b550ee4d98c59294e395a7bac5f71eea1b7ca1d4f758bee2c34887942f0dd211d43d38b070eae29f44ff869f136a26ec4d98c891cce31642a48aff1b3a484ca5787111ee952be2a786ad042a4f3aa49c6a10e6e48daa46c0dd065551d634386b4a8b7045c283899d1be62a6aa0ac75718b9443e2fb8ae30a8615245738a3d13f629e457b942f29262ba44da89b3282a32241e083c3183e337c42f910f245d48168ea9205048252baa1dc24b285e2bec3d38b070eae29f452089bb13662f8c62c88010ffe06a42a48aff089e254c30f86bb0d120b844585415936631648208800a7b7510450e53cf8aa224927fbc1a71fed48160fd91d4a3030d1c5574ff7833e04721cac393072a0d947fb82ba9727) (ReplayFast.packedGroup 6 0xc4ac827f17e14f4673c8af1046a1b8c0078e7900d2573cae9931b27a1574e3d389b318b21fd496c87572a59573e73c800f046a1b94125867d0be21e9c4dd8be3007226cc62c8e67136a20a4ae68757000630ac85e95cf2b515746773853d0a261c1aae7c50715da2b8c30e87cb116157362fc92d90fe1572613f8bfcab8f1c4c57955c58bf21fbaad5c67d1b9555265ca87f49ea3000c5784f0f8a9224fa73cc2350dca3c3c73c8f510696003c5b9871316da1d5c33e954907422c2c72b89db1d5a1a5c2a181ff058d552611a86e50b1a08d437294bd841a558a7a8cf0f16da1d5c33e800f046a1b8c3728fe9105217c4a7080771bd6560c58587111cae276c75686971dbb07fc7a84e79846a1b8c372804f06ae3c3c5b687570cfa003c9f58b730e2652f473c83a11616395c4ed89dd1d5a37cc7338edc9cf32dcc389804f0fe61fd44148eb90b6a16345b6867d03fe085c34b807b12d614e42788c151cf2128aa5ec2350dca003c1ab85f9178244d4a7153eb9fd220a479894e09e1f003c11a86e50a923c3c4148fe9294e3fa4ad587f30742513c3d389b318b253349d88e5727d652f2787c00f0a9208d437186e51e1e0d2c49f52ff83fe163294fd3d30032059c8a34f5187521632134c54f00ee560c1d48323065209a406c8183129a174c38181fc9bd717c403b9583075201d40af93af246a37ac179829d0c5218b494f4f0f9e6253844db8f0f226a4bfc89a8539009e16d42f884a32a9213d43f495c50a9e3d42aa4c4b5097211ca787c5f10fea1c44787858ca9c317c45ca8069279b4f343fa4f318b6a0d5c06e81db1e614f362f8929b226a1fa498dc5390b254a763fa9453201f03745ca4fe9a53a4a6a089c29d2799003e0898af90226003c5af823516d22df45b893bf0dca403c7f451bd87161632807c7a7136a3224632867d273607fc2ec855b238a032c1c5834b0655072602681c89c0b2f7c195400f846a4efc3d3811315f2044c2a48b4516fa08d45b48b71136a334c64c81ff0cfa38144df8849137a33344d98c8d13762f8c7338c890ca61c945368a2b15524efc37184750dca092c4128d610a862c3c59a94a5185e003c56383450662403c2bf857b01e603c498d8667040646f298dcd571776217c495875b0a624532807c65308ea184c80782a51af6070caa643318bc60cc2807cd57177621a44278625009a3fda007c3570b6a013c80786130afe15ec0778447001e0512807c5b506ae571491e4e1599121f746a088d9072e34d642b81eb114e081a49fc54f0aa24c6a458c80111b20b840f788b08c4f0a740fe41138a86044a11dc5dd1d3d044e0898235277e1b9411d8aef046a1b949df811304765524313423b8476189e5b08b6f165a497c49f423b8476285c54a8a5916ce2d549eb87570f861e9c4da89bb136632247338c591d3e199c7a587ff0e560ef4abb423b996e1e9c5ae8757137626cc5f18c59191a000c1138549011645b40778807069634d2089c5430ca608d49df86e308ea1b9411d86130c4e18a431681131c2a1e9c4d98c592b8e403a089cb6116de044ca704e15a77e57245b38b3b0eae3852ae4d5c10f4e26ec4d98be318b232342bf834b01de403ca1787c30006382411383c70675403e3ab87fe847708ec5788235277e403c11d9548ab8f1f0c57b5549996e2bda11dc653046a4efc371847504762d845b78b2d0f8621542f0854929c31f0c3928b2d1436297454c87a7167a26d44dd89b318ca32247338c59183e55e4783913f0f221e6c3af83d92a92200a11dc235277e08ec80753a593da2c3211dd5c30cfa4e944128235277e1b8c37287a7136a0d2c63295c7093e572c11d94310a720c8ca7081ff097a18e46e5423bab96570cae3823b2b9201eaae5c18903160c92ae4c217058f15446b6423b8b6a013c0ed81d90ce201ec29b821706460b1c11d55c78baa528c2ad82171b414e9611a93bf274a403e5b38757201e38563e187a7136a26ec4d98e6718b2307c33387ff1e960ef470a53a58cfa08d49df86e50dc61e9c4da898519123194ae195c7274a0e2c91d839f0a72538425684bd209618e4a53943f0de62dd29d2c5510f4e26cc62c93a5209618e47dd8dcb076a07fc1c1815f27a54e962a8854f2a76083414e93d3274a0ca2ae3c5d50bde528c2ad923b042e0402ae2c5ef0a7219c2ae1ccb71665570665b8b429fab3f5421255bf9aae4e569ca8bb6ab3308840fc9598ab7b0ee45c655bb844e4e5aadcc2f3070556de03484f49e73005c79c55b58032039aad9ca8508424112ad8c0cb23e13b8e3e48ee2ab5f074406955ab978217e4ad555ad9626185c58b55aba26a568aad4cf7315c5569e05380a11512113c241423b84ea08ec4215581ab021cc41c98f06ab4b254c59f55a3842e163238ec1ff0e394d5600e9354ab433254583559f992a2beaacec4bd247d566e4d685d91351566691a9597897a1c3291ad23500f536963d389b518ca36929f1c5c727c5565601f804118dd39e62238e78a3e70ef48f955938ed6114c35a5591844e0cd2ac7c3c9078e414aac6c04b04c5562e18b8d7cab13028c05283f0ab0f004c82a558589f61ad29d7d57f1e464ebaac1d1350fe9560668082baaaff0e0c1c0815f2acd55f6211869509be3972896c7cb225955ee7918bc082272cb421185e1022555e639883971e0d))))) (q (q (q (ReplayFast.packedGroup 6 0x57ce6b08ae2a5fb582caf9800f25fa4fbe71a9340a5fb5844374960b288e57cc3a683e50d3e144c28e85490a86583c3d389b5137626cc5f18c8d25fa289c5528b6f161a2d7456f8b7516863844a0886850eca438c11388d9062e2bdc6be834d0c324fba97ec9851912511c3a6869f28aa584ca7794f12ba63c4c3428fd90e2a4bf2b09c7db0e221ab410a9438ac230f9436f960b288e15242a187a7136a26ec6448be30abe449c168560f8b7e4beab05c5432be6003c3bc87772c1658361e99340ac17005c00a8f0d80263c32b04c711224a1bfc3ed81590baa174ab02c2191fe157ce4b2800ea24f449c9e594f11e9a574aaf8c21501213bf63428efca8a3130c4e14bdda24a57821f2c00f0dca092c5ee854328a22dbc5b3867d10261e9c4da89bb19a626141f295f0a8a3003c3718bdd28a25814b0487a7136a322440b82fb26e20f4caf9560981321ddc28c94470c721e9c4da8c890fb6175424f94032c0f0604a925605801e2f74409545197ba1b94125800f28a22dbc5b38b5d0f4e26d44dd8cd3130a399c4b2874d1fda57c6a068b670cfa2f8c3a6918f09ee1ddca23863916ea501c21f8db90de608c4af891b8a81b205c17d940cabef1ddcaf7c4c313f151465ee800f102e204c17d85430f4e26d464495ef0eee4dc41e99450abdf32245354bdd8f4e57bc5b3800f10562f7437289bb17c62dbc33e95f50e9a203435b8227066a0d2c57b55f590364df41e88e08abdf003c4158bdd0dca5814afb94470c721e9c4db9605136a3224af782d1095a17542a485d30a9e57d471a8783012e5312afad37d2bea206ab02cb61160e1c94afecd371ac157de007882b0a862f7437295f7101a57f43d35603aa3e03f493a55fd8ef2194c3fb89b5137626cc6448be3191a1524afe8a17152a2c1459d8b2b293a1f1c66f8d410bc2019c2a7895b2be6065c93a80ef2c0315fcaffc9e70c4957f63bc874d231e089c2a795f3066a49d49b48271007e07f43828293294618f2afdcbc705820ec2afbc00f17ba57dc3d355f9836206ec0a255f7903626d4644854f07a657d61e895f390e657cc6b0559b8fb61f7c1c88feaa8a3004c00a88732be6566ca2855f380260054392892eabd72d8458394f10e4a51463e387da97a312f45e84bdd8dca092c27b95eb136e511c31c854317ba1d343d389b51376334c4c28be328a22dbc5b38b75280e2ee45fe843f07ca347c8dc81ed046257c645a8922a8a31b94af5800f17ba1464406809b01325144a2a952500ea0a8c5e74bdd801e1b8c41585372bd618e4a2389b717ba5144af8848f8a6e026429094032a4a123c0c0867297bb2dbc5b38b750f4e1d3c4da89bb130a2f8c68f8e11095a2f72af8c4ad0f4e26d464495ef0fba0e4458355ef991226143ee8efd1acd5146a2385d528a157ae00784c30eee0264af589f92bdb01dc2799524abd7130c00787770e0d57a61e99052abcf2cb492f95a0abcb0cf442182412881578e16586aca96f06b40c094b6abc34fccaefc709143a1ab2282ccd31912261428255dd87a2414aaedc3152b7d569e54c95a71501385626d82b502fe38542f255d9964a2ce49578b42abaf005400b892e94df54148e545058f8a3aa45378d9b0e3649bc01484db071605fc15a83811aae09fc48d86f50a0a1beaae7d5cf1631575630c8ffcaba74f945ba55cf96c20a3459d559f96c22c644a98b3aa9c32cb45928e531621514669b94aaa81b0f4c7044a6ba88e52aca7793d714d64f929f5c3cd1eca024a98dcb21224e567a94fc63b1025480e5a193cb192a2bfa868c80f26713c364d589252b36419276ec4bd0e0d37ae64a8b0297e30d34192443f97c6399c3ad918f05ae1e4a11ac75b0f1243445c6400f91622fc411a8b71001e1b9412588291bd62ddc3a78b690e262dec3d389bb1b66399c5f1879317720c1418581e7040e10fc4514deb9fd22be25f8c23511622da45b88b7b001e1b8c3728bf11bd62be42a18b7116d219f45bd8edd161e513c2a48b3516d22ddc3898b710cfa2dec5368a2b168a51443d38423083626d44dd89b31b66261446c8be3191a3c340f58317185e3dec2574edd9d722da45bb871307423b7456383451b9207fc94f4edd96ee2da41ab9203064537ae0348af916ee1d3c2f88c2d2b06513c29c84f5095a443c68f4bf191622be400782350dc622c45bd8bf1172a1c445b48b710cfa1b949f58ac7068a3b746e44bf18be201a498d8ba5ab062be2458c00f046a1b8c372824b17e22a5452c8b6116ca1d5c5d28b551bd626dc5b187c90f4e26d44dd89b317c631645dc8ee3234218744584deb97e208d437286e3001e2d945d28aef10523fa25d2cb611bd62d8c5d28abd15de0d143d489bb13662f8c62c8bb9044e0d2ca064ba595de0d5c5d28bb9044e3434a06ce75241d39e629c84a29bd72d8457794e11e6237ac55e8b0529820d14a064bf197e239e457a53d1972a17ec5e487f297e339e45788e7927a2529c33e8bf0a7a308d437286e3001e39e49e8871104962e540b6867d208229e44fd95cf15da1e9c6e589b51376334c7338be30f263fb400182af1b7241eaae7c9fb14f211d43298ef10cfa1e9c6e589b51376334c7338be31f021e4c3c88c2b08460abc27d909ea7a339e411a93d1136e2bc4a538bf195e61f243898dcb0f4e07fc4da89bb130a2f8c2a7855117fa) (ReplayFast.packedGroup 6 0x28cc245830b1d5a399c4c4828719321e4477e84d509f246e45e8c9230dc722ac10342698dca0324371854f0aa24d1c4d38af52ad208341348b948dc70324371800f091f204c415848f092d2f3e2e38bd113f1125e4b2937d2bba206a1f2c3050eb63b52064c3e51e16032434f84972be6527ca808bc1179e522c10a95090f052f3e1f2800f1e16032434f8497293e54045e0874d0a9e1e9c4dd8e672c4601dcb1285d3030a40f43fa880d0e221a84a8482a3179e58a2a80c74104261ab224bc5490a860f940078f0b178a032434f8813092e5404b1686e92c5e3244350873f0fd2584c19485d31716037477385152c1d58be2a8854f0fea1ab410a831b28b158b62a8854f262d54065e087e72a01125e007881b076a204c1f28f0b01921a7c3d389bb137e399c42484972c5a58bc3888ac915e25484579562f8fea0e2c9c28ac8ac5b15442a78bc10fce1ab410994552882024483544979e16152406486df092d58ae1b58b86ac5321145645627908a2b2a81ac30d2069589628c84c8ac271fd464886a12c25588e64887f50d5a0b2c1d5561383060ca2a24cb5903a22b0297ec21b23e12f1640f85f1235a57cc2a88dc3102e312ca248e3481931b9478583e5001e15442a1854f25fa03243a695f3178a527cacac20d2c25512628c85d2978b1e9c4da898515c62bcc3e68aef12b22ff46d98237178903262a1855125fa153c0649317a96e56541a5820d046e4c5a064c7a7136a26140648ae30ba612b4a2452fd849617545e085fb054a4bf410b83a727a54bf67038f570f4e26ec5f189b519a600a44d989b715c62bcc3e68aef15e228f4573918f083636cc38981e725fa4e5445156219b662c12b0fcb3b1a3e58763a78b3cab470e9cad141698ab62bf2064d30d0192312c0b48eb90fe952de1e8881aa8932bbc5798f570f9a347a986c3d3103549a65778f5724d140d61f8903515d93c2e1f2800f1e161b9439a930d0be227ba986c3e51e161b9439a800f0d3e1ab415689b90e1a12f43848779176a3cec3748ee70a8615242e885c708e642043f7960f0596203410f807b002a062c9864f0b87ca512434f87352c0a1ab49aa821b041e3c2aa24c3e5001e1b8ca24881f0be2127c8d687770ef252dc2e996178dfe27baa24c00f28921de43bb83e52c2e3fa44069618ac3712f4a9256198a920d2cb01893eac2f003c1f294490eee1de42a496170aa2153ca8bc7772a2e2e5437f85d302b20614a62880d0fe5545e3bc87770fde1fd44068e0f24ea3e7c01f9517179d585e2a185510a9e2f042fd85c70e7a1c34a6b8a1d058202449e9906aabb704147cf5449801e0f942a186e30a9e154440d9347289255a45ca894d041a09a2ab4cedd2b05545626d9568a8934d1c3d389b519a60ed42a885490a9e0f441e995150e222e5439e8e172bb62b8cb0b833f127e2bbc578804f0cfa5122b0bc16d0f4e26fc42489b518ca334c4d995892c2e1e8418a8aed15de28f457389fb0d2e1a547bf91dd083656fab0bc8d92c2b2bbc33e8af0abb71e9c4da8cd30aa215242a7824b0f3a576c19f893f009e512657789590d2e08dca2455db8f4e26d44fd816d137e21246328cd30aa2153cac48aef15da2b9c4ac92a31efe07948ee8857114e4bf2a8ac7f50e123cec97a82c1053d4d1e5e085c713854bf65778af1040e303a852c41b2bb541565e087eb2b450f9697e865320aa4294374847507ca289c5348aa516de2c3456f8b750e9e1a141a1830d0f5226ec4df8e6717c621247df87931c221d9426c871909f614c4494892b10be2eec1dc91aea0ff3efc56d43e5a68e0f9482a907f288e15442a4854f2be61e9c4da8c8905a21754a458e3529965454ab8c34d020d522e2a8851928aa174c10a93d4a0ff429482a944720fd4d1e8529055001e206c1da93470f4e26d44df8c891092522c6b3956ca68f2c1c5658b090e9e1e9c1869346a0ff2b8c1c8907f136a32247898af2a14b0f9482a86df214a41541f286df0d3e55c2b09d3d52a12174c28c8782aae31524aa69571043617dc35655718a92153c7859571041e3c5aaf9c099012e1e0a852cb6f16ea2c8482190a4aae355c44e68d60abc3083c0fe554d960e2bec57f9043161141561f292fd2bc2003caf986e9091e1de482a8e092bea1a7c3568a1d176a150c2a8954d042a26aa82ac00f2bc21de497e83e52be61ba424785430d3e41542a78551012257d435682152a9957d689286ff0be6585aaa6c54f0aa202443bc86ad143a084c0fb870d294612f42e8807b03ae553440683ad032a049407450559b82004c82a87a7137e21244398f9f067a0e441da9384abc3003c97e95f30dd2123c9be95f5001e4bf41f295f30dd2123c34f881b2bc22f7448e87110d4217cc2a796130aa2524c9ea833f0ba61ea438189b503fa32246b08924ac27582c83f448f8eee130ca2894a3091d3cee3bb8f3aabe70f9436f92fd0d3e003cb0294a30a9e584c2a495f316de2c845a187a7089e26ec5f195f50e9a1aec11385511356083c0fe87010d5957ce00792fd07ca1a7cb0294a30a9e584c2a895f30ef25854048820f0d5a449437f961782b2174ab0acdc11f3e31bc83555f3801e0f9434f881b2bc21a84af0873726421e9c4da8c892bc21c44af956138d3e026404d87770986577c2a885d30e221a849ea8af72c231e9cb05c9b51912)) (q (ReplayFast.packedGroup 6 0x53cc4f2493b88422c8a045c0c90116194c6bc8a27154a2d9c5998b4312762084409874d0416583c590493b96ce2a94513865301922df4a17875704162c843708adf1e2618e45ba94bf1ae1082e2108e53127625e4394872704153c4e5be875701922b7c9d289dd1cce58644224d79811635e43a1863900d24bec63d942b16d23c4c857560f8b66336a97dc0c9011e208440995f31c6a2efc28992fb06b2302c49f52fb8dce4c9c2d992faa85735e4064942b0dc232dc698cb3516461084698542b9af232dca154d79811603246bc8b2b2c1e2cec58287c701922da4b1686e1163258be22791bb9ca2393c3108757160a1f1c54a8a59142e53041c890af1cae15cc74c872d0e56276c4ec85e31be6234c6ab86bb23760dbab16cb690eae2c143e380c915ae48acb0cc71102d135e604580c91af2583e04788212bbb204c3bc87772699539657f902915f538c63928afd29c238c46b0534d87a637048b0cf9f183935e60648d790dc231ec76dc725196e2cd476d8b22a04b326c07791609af3022c06486e70b6635e44108cda9c8344543ed4d7f8f8e48ac5674d798192022c3738475175a31eea728b0e975b294c33e86530aa2153ca9d81e502d21c4465b8ae1145629b459a922b1ac21d644e689cf1d5a23347338e41294a0c5c714841b175a14c20b4d205183a44c40dd93f307a9022e0648169161a2d9c59985ed0dc22b7c045944716ea1d3c31c8b670cfa2a945348a27061a21144ce899b134a3ab46f988cd130a21246bc8da90d2e463c18b86f50836093c037836b235d17b65ae8b430cfa2a945348a2716421084227852f1c7a17b446386150c3224444878cd3182a304434a8e53056e35fa045c16916ce032404585510a9e26ac63380990eee130c79d95ed2bdd319e1a79421193644c4a6581f701fa2a9a045cb5d16fa45b4a1787570ffe276c6478df30116000c0778c7a82d305a4a23863918ce29f45848aff15fa29045828b0329de1d3c16a90510fb5319e0b480c918ce1b848128b1916562d8c9328b54a04b032463386e12049319e0b48639288e319c5b1934d15ad319e06481690c72511c1a78c672b8a575e56a8a4b2455319e597934d159d05a606481690dc2575c57e8afb160a108463355d786b2409458c8b2b16aa4f5c59d844f0a5e52744e689d11b46244c6478e450ab6120c2c0866501960114077810d038604f455e55618026575a812c359204a50f659c8b13164a1c9486450258f8e278c39295c5162e3b6ea1e8e8e93c72ca4588852f0e4a113c6b089cd139e3ab44898df31cce326424189e3122a07fc0228eda82d3558406495dd161e3faca778b0515960d3c2a8854f124a40947568da3193256540b45025933a273442291c50e9a0e2c40d8323284207e481255ddaac20324aee8b6916564f5cb04c34f0aa2153ca4e892f139a368c2ad80cb064e0c940fb8211286244c43a58f3b2841577606495612bba0d3cb02d6090a9e15443e387252b8a2b54b0289a8ab8b1764acd89cd1d5a368cae256098a9e15443e38acf135a1c94b02d22b0e9a206c5e783d32842130caf780772a4957763e38b3516be1c942ec87db139a3ab46d1834f2b8b32642ad959583fe3682ab0c0c91bda1b84ab04ded996e2c645aa93d71f5e37b459d4f0996c62d549eb8b3b1e1237faab0c7f7104e548e1a793270aa2153c55391e703ee54eaa74cab3051d52162db8cfaa83331946d84cd188420c9419180cb03fe33429fdc1f700814d562278ca2a62f2bfc4a98be313ba5212105cc65041615628b0d59122c1082e105855ca62b2d143b08b3e9e274fec5b44a33965e1d8459a495b813201dc2f78955896a5492247c73f2b89082e0be91ca81930324105848f16162dcc4aa895b0dbe2c7c2a48b790e2a2db43a787cd0d0a2d044ab844f12f232244c286f516f21f3478983671d89256e064848f28322556064820b001e123c34f85510a9e269ca808955103652dc1518af5042a548c0fe873f065a48da4aac20b0d3e153c0648551134e54045e0848f2be62554a458af492ab57cc34f950117821e0c7ad86a1042a1fd47078c4b1715123e105869f0192003c24787351e761ab415689550dd226e45da87090e1a1de425e854920a611cc1e98817103e150c2a895d1134e583c0fb80fd0679255639a86ad2c0a083c9aa9560891f082c34f80c9001e2de42a78551134e2554247874d0eee1de48298add16161f1c91583d30e221ab4a9181f7066a4dec19e448f891e2556064854f0aa2269c2a48b4116162de43e3820b0d3e2db400786df041e2c7c356844f12aa1d343bb87790e02414c0fe9609044e27346f986ba92ab082c34f80c90a9e15444d3820f0d5a44940b687110dbe2c7c2a48b410a862cc45858b6d001e1fdc409844f16f22a845328a23288a20ac6b08e670ca627346d18c8f187a0a342c081a7022e18944aa895b177620e43ad8666891f0324007848f0dd109a618a958a841709a4372824b01922c2c98b95f314661544a4f820b2b2a2bd2105c5510a862f04aee820b2a124bc611b94e9262a4bc2b09cbc10b8e1cf4a6b5317819209a400787790eee414c37283d32c322bd2134c0c904d21b94007854f0aa24c5c57a55dd978217ec3f5820b27a62bd29a3c7931e17260c4cc4a3396ca2dcc3898b6d0e9e1f3433e8b791ac20e4476a89cd139e) (q (ReplayFast.packedGroup 6 0x276c4ec89dd191e37cc4c28e670d6a1adc2238227183a03bc6558d4315aa40b45684d4381de0c3442287990e22148c03484a302460c943f5913509ea12b4389961f205a2d52655cb3f205a2d621cacbcf154e07fc1ca4bcf95fe2c3c5828acb16062c2430b830d0e260c3a1cac39515c22b5c56d8e570e26276c7568c0e872b513c1ca8b6929822d5455e8f211cad0e5635f83bb072a2d643898d708d7f2ddc38988452286303a1cac3bb1cae27744f08e6710922114983871315810d26064808b0a923fa43d980b99fd215442a78169129a1cec5ca87e9246e0c940fb80dd23cd022e2a1808b15e202e4064808b16de2c1c3e383490d3e1b7456c86bf011e2084409874d05f60e549a88b6a872b1ddc54195f507291afe04580c906921b7456c8fa716de2d5ca78852f179e2dac38a8e430d7e273a5e7c0c918160d221cac6ad042a4caa1a4c0c90172022c5b78b070f8e2d842a483490dc22c6c5e78821072a1d0c03492fa979f2cb45b794f11d4d0d260458b6f16c21c9405c80c9160e1f1c56c83491042204c3a6922a8693022c59680b916de2d8439280c9160e1f1ca7887db139a3ab46d1855b01960d245b5926f03fe23561a78599154d0d26a788b2d16de2d843928b070f8e1f6c4e68da30ab6032c1a789e5064a15442a78c67286257da05cc08b15e2022c5b78b71160e1f1c06480b916d6529c38a88d50dba0d2246ac0c901162c1c5b88b6f01722daca538715165a1f1c54c8a5d14362d844db88d50dc20d6458d93450842266c4ec953f1a76425c3c8817f0726149c15d880091ab022c5838b7116de02e45b594a70e2a1f1c1a4d22b15b102e60458b6f16e22cb458387c71532297450d80c90f4a3c4c5b087250a922cf405c8bcf04961b8458d94db08423a9c857907d1ac2178c2f08e4f0ebe18844e689d31aaa218c5c68ead1b4621248ac88d50d2a15749288348979f022c5b780c91e262d843928b71160e2b64a6d8391215e0c346b0874d139e274c5e78e67109238a41f7852322f502e65b78b070f8e57ac4e689c7191e31645ab8b71167a50b46a1902c8117150c0648cab01721b74045900715ee2084409874d29ca511ca734d7f9dbe35faa73cae315924d4457954e59042204c04794838eee4652803c08b200e2bda9e0c8130eee5032803c0c9011632ac36d85490dba401a893c33701fa547a803c05515c62b245738aed15ca2ba41c885d90a5e113c1868c95139a27444e98da3191e3914424855b0b0219944e080cb01de070c55789f1027902e62a4854301162bdc04580c919561b6c36e8ae715d2294c5718af920822b2457289fb147a29e41c889ed077642bc2b9844f13b6276474c872d0e56178c6478df3119a234c42b858121c61a1c1b880b91069058e0b184829957150c9e080c90116152465586531042204c7e286e115ee1d345778ae30f8e0e44392867d1ac23b344e68ead1be6326435b824d15913f163a6912715de1d3471887251f8a5392655d00715ee2bbc5738ae30e4a19f43708d610f8e27344e789d11d5a39146558c990d2a529420d8ae9087e51ae6f9867d0072323c4668aed062e0c545648a791b0230bc32595d51719401e3738353200e2bbca1e89e30e4a3f1458190c915f53f163928d61139a3ab47e249e393c62bf2a1dca5318f63b6c5958b1916d258bc59d53c181164e7e9e08af69a6334c45b45073944e2a948398b66a62f1d5c5be52b38eae2da28cec09929cd449e5138aa516ce2ccc590820b168541ce5908b7d16861d5c1054fd79fae2bba812c4f30e95401e5b385ed16653fce4c28efc9f7b087495986ac9d0357cc40d4e49a94e1d3c5bb408b8a86022a1cad5dd102d022e064808b0d3e1b6c36e83951642302c2a48b430abe113c4bf88cf0b0203bc1a79243042a1ab47f9923698171b741a78e4892ef2cbc4bb8b10872b0e54064808b0dba1b6c1a785491c923a044108c0b10262a7ca4f4e81a88e0154740874f0e2a3ef457d922b15993ef638a897724ca575c5814977965225dc5924e81a88e2c745978b3f1ace574c5ac844f29063ef44e689d11b46323c722855b0b02199406580ef038604f4a244e498d3e524c35685510a9e388e10a9458872b15241ca488f911e1ad21cace230192022c36d839516862c845be8b750abe113c4bf88cf0b0203bc78843959c46032404586dd0db61a7c1ca44e38a1a138c29d4395a88e0e54587946b15c10e56a2394a71d02280c5228a8115f62c4c58e86850e2a39244009213076a0e548988979200d3a06a238313294e0d3c7408653204a2bfc59f86851c921ffc40090fd28b60f0ca1d5025869e113c8578b090d0a3b1481283b51d313a06a5387110e5a1c5439586ad1612287c5308a9d15b62cbc59f8215089e393c92180ef0b0225144a48c8f17c6276c871895310021e84343886520e50c4ea239481294e467438a8f1101de0c4c34294a7288e3a0498b4f11983a326c11383b529222ee2740c715294e3a047218e41139a14bc6478e4b16713a0638a8685294e4f2c8938f111d0225e45f18a1314aa2a4430f839513ba483a8ced19d167d388e0648f130115076e1ad85b701ba076c9cf4313ab5a0c4c711542b8d5a087410a8f8d098651043c395dea52b323c594929516493c4e36e869f069e524c2a8854f0d5a481410a803f1839022e2a4808a9af3) (ReplayFast.packedGroup 6 0xb1c32980c9147641cc2d98c9f15ed28ee4f18b6f16ce2ccc5528a27058e194c064882110261d343dc85b304162c824f1c549058e28ec4f18b61160a2cec3e38dfd0b662c642278fc5104246ec5b44dfd96c20b1c0648e310192161c57749e394760b1c06489e3160e3fac63d8aff1042204c3a6902915f616cc5838dfd18f5278e51d82c701921f1c4f1943b167a2c6c392839108423a9c6b085e30bc227344e38ead18b230d480886950f4250f44108b711c9e536c87e907d06de18841548d54a87b161c578543b93c60b1c7e2882128754bee3df85b729713f16a1d80c90b0e0b1c3298fc51025278e4f182c70b664bea4f1c9e315e24f5e1a794b893c70b1c2d980c913c638c641095ad0f7d37f641087b894770b1c0648afd165a2cacae187c70cfa1c9459a83911042204c3ee874d139a273c7188ead1be6399c2d986950d6a1e4420884470a4612824f1c0c90f710b1e16394e5058e2d9c59980c90f7e0d2457b85ed8a9252e21a4cb6f0b4a16e42f642c794760d3c51d834901921efc1638b6116564f5ca4e89cd1be6278c2d285b916762c647a6960916c5278e9eb949d13a239145aa8abd03a219942978dfd16310b1e51d80c90f7e278c5948b0316ae1c946b089cd1d5a3a3c64c8b1703fe16e416349e3947603243df946b0b4a16e44f185d9287a2c1c58d87c71d4d50f62ec943d118e2bec3e395c493c728ec1a480c90f7e16e42d28afd165a2c944bb89e32c0937f66fe94b8a8d71524a354e8d98225654746546ba97228eea9f8af10a922bb45778ae70cfa17644fd8ae315d228ec1c887c7139a27441f28d3b1d5a3914211841b19320d4ca35553f8a922bb4578953f0f8e2b8aa9fd61501922b9c2ec889f13a239144e68df3191e368c756953f15c617641c88315062e2bbc4fd8a3d14f23f5c57487bf0b7247041f28c2f155e106c0e88d810cbe18645c6553f8bb219a21a4d53f2b5a15241a455ad869e4e7aa9fc82701921eeaa8bcb5d16aa2d5c65b8b5ea9d3570c59554e5869e2bda1a4d4f106915386165807aa97315442a791e727f635b2a4fc0c10306039aa2cc34f26a14d562d28256a6a32f7c19252fb819242aa7a0cae91e822bda977c3530cc119a6334889e9e83185c1474349960e2dbca748b708193150c045c08b01920d247a092ef25e32074247903d102e2eac3f7854f0e6a3244b128e35030a500a977c0c91e820d24045881d207a1a7c5e087ed2bc544a65888acf164a184455a844f225145ee227852f2253011c4474f41a2520d247a0917a918f113c29788c69e8303242a4808b103a2eac7a087ef0fe615442a78e0f059e545c3a34f4181920d4c045881d102e0f4c5d582fb17823d04978949e9e832f042fd82fb0eee153c5ca8f251e82210c0098da705964bba699caf115ce2bbc6998ae4a2f70d2404580c9175620743739129102e0f4c7c48bbf00a244f471a85190a26442c2a794b922f61edc251517b811603241a48bab0e9a207489486e71f1244f42a889b70a922bc48bd9251ab8e2bba8bdd1e7044e1adc6f9899d2c5144f6a418816a2530d2404580c9103a205c5d58fe91c6a146488585f9200e44d42c6808b01920d2440e8fe91756205c71a85192216401c993911b869e2a9a885c81d102e1fbc75c8bcea00f17e45e09135059a1fc21a4c0c901160d2480388230be2370c24787ef0e6a3244869c18503162e2c2e9850d0ced401e04580c9069215246eb4dfb8206490a6ebc6dd0db6127c80394670eae198457f8acb15f62c0c22786170a5e37ea6a1cceb13321e62652d03d091e44d224fc6dd0d3e0d3c2a8854f28b2085454f932f0d5a037464843498192022c24f83531a861524064849f0dc20d246eb8b608693032424f86e106a60d24578808b0fa219f476f8b4516462cd45af844f084214bc73190d3121e03bc60a8ca510593b7e3ab910b22362ba476f8ae4a237284c5488b1704162ce2885cb11164a2ca494b94e0893f0d24064808b0dce43a441185f11b86127c88587eea00f19845834d439046152480343498192022c5e5834f06922c1c5968b7116c22d5c3e583bb1a861b842a48b1b167a2acca1684210a5e276c4ef8da31226323c722855d090a40b433180cb008a03bc08681c3027a2afa6a1c34916c22dc4064808b160e0d3c5e58ad90a9202e45598b6b294e1c4c89e4bcb904617c46e187ef226a13a42768bcb2bd90d26064834906b21b8404585491a863c844119007a90a24fa790ce49136e44a488d87131f4e3c440778f211cae276c7568c8f1be6538487c95ad0afe2c4a7d3cb23166a49745af4d4386921524064808b0dc23fa4411854f0882350c6ebcb0516322da4a608b5516761f2c9aa4d43811603247f4905510460d643708dd71a863c8657f8afd15f62c0c76fc6171c79375e33e8fe910462d145918b3516be1084227852f21a6334407791350752326c25e8bce9a8719f47f4905510461d5c72b89db1d5a37cc35b8227183a44c40dd83d5013614fc2c987110e76375c99045938b26560a5e7d4272a492356166832286930d24064808b0dce0e542a4806e872b208cb07406f9c920d3c4db944f179e0e546a18a2b14da2aa45b48ae1166a2d7c5bb86bf0e2607fc42288d50646267406591351d5a368c466855b1a92132c18b85db083601ba6a1d3270dce16e41a789b71cae)))) (q (q (ReplayFast.packedGroup 6 0x2cac6eb834f060244c464d8e230492086c93f55df94b637e459a83bb0c263a941139130abbb2cd405c86131ee6276c41394e9252a2c44aebc6db0b0d575605c86410c7e52e4ae8c34f2b8f0f44ae2d08b2881570e68f8da9095d56b61a8936eaa7f17c441187350fdd54de37087b8aa631cd47908a1d0e1153e639a877927e62052a78c013002e0054a728e3d125d52e6009801729713fce2568ff29ed30d4c78741b38b72013c3708f690c9e06f40d98eeea9cf1d3c51d54e58026005c00a8966a9ab0d7476c54b9802a26b2a55c353249a16f43de524d8dc24932a45c9d91cad520e24b877920a548be66f922e9a171d446854d718e2635c2915d33924554d8e3db953680e30d0c0384dfb803237ea8ecc0a323b1163e1e8858ea5f306fc9b14d278a86349a94fc771253e280467488130c8a4be2a21c7711042204c3158635102a06fc97cc91d0d9a29cc179870f27e613a494851f3a4f64be27ffd5891ffd46063e191f288331cc420c513f814e44fa81ad181206932f603a8cbca45f1f1c917542f8132522a9f5d25329f14dde1a19376a43f029490f4d718f9235c275fd2191d7d48ae1ab9602a3871f1c9154f55a096470a168cf5505a14f5e7aa94aa992f114c64b53c9836a510a9c9c1b729a9431e00b90c6a3b3008c8ec458f8efa163a9b1c09726c54cde0c89336a58301e4960534d8c5a57d2992c2fb26993bb603c8eeca61f00749c947658d0a1d9296ac7c525a94bc63bc93ea9c931ac472452bb8c6e4c3a8fac4f3257546ee31591ac899f133c9e444c1813613028dcc4cf237146663fb942ea19f162c8fa4e0d880e3832004c2cf001108be5dd8d57171a08bc5db501ba19e109a32cc2af056e35ec32c879a8407406c43182031069434e1dc81cb23a1430e05180a507e53c8639a86a89dbf153c4d34e8194f608dc1e8933c99c318640e5865e845f1d6c11786b6982b1d6c8f686b697971d645c6493f830a51545c5482d877a1db440347ed8c2e3b8a163cce11cad02e606482c7127e1fb42a480b88fdb208c2f88bcb1b861fbc7078b95030a062c3dc85d30cee16cc29dc4c30a7502e6163893f0fda20b460a80c90fa2321c7408fe91dbe0d6c97880b90a9e4a7422087e9226a0ea42c984bd2a4a026429f4edf858e24fc4168c1501921f4464393d71d032bc476f8aee990f1cd435391bb0d5130560648c1521864f5c60a47458e6a1a9c21b95d10e6a1a9c21b8cfd0d5210bc2a893fb23ce4c941a987b5137212a43a2851d22a530563f680c9182a3a048744c158fda520c874482d8fda24fc16380c9168a2cd45b88a2b14da2aa45af8c871ab62da433e8f21170a2c8c2ed85d7089e38f42108e630c2a1864488890f19a630546088695105a46647294f218192321c86194b89ab71cd415686a8990f1fb457c493f8a9224fc08482c721a6208c3f680c906aa1efc2dc8c87294e356ca7289b71e422d845968b5716d628ec58d54e59c464bbc10d924301f650762a7803e9ab71fb486982c7104624fc1aa80c90f7e16e4a0e4c87968a2dc45368aa916ee2d7c591874f0d0a113c7a6852f27ce223c6f986150c322674643830d060a356aa68c9b711b14bbe2a78c02927f15249eb8ae321a60b1c41187ed25de24fc33054b98fda4f5c57c4f298fd23ca489a52f186b61fac5e090550f7e0c8c1928211024e490a885c21d0d512e165c28b34a1a71fb416380c91c6a161c3dd835321d138d62f88bcb1b861fbc1678e0f21a60eaa5c2cb69168a2dc45af88c7164528ee389925c8fdb0b1c064881d0f760d3c163881d14760b1c40e881717560f4c5df80c90f764c947c387b90a922f1471a85bd0a2612945c2903d091e4bc43f68cfc970b2eac28c8b85221541a664a88e320d10b1e2a482c6a5f713a43534e3184361632711c215247120fe3b08fd913b23a52163c0c9107e388c57b883f01920b1c711c34f25f521b629887988ae71d5c85742c795c6388c06482c7107e42ac5748e310aa22bc457389fb147a29e457c8aaf0eae395c857857313b61c44395872d0bc6368c35386a91aae153c20889590aba07940fc80cd176e1c342288687095a21b2a41c353127d42ae2db90aa9c632be47ab8e3115e550ee5b88b6b294e38c638a90ae9c4720fc41080c90f760d4c0478ae31026520c3e3874d29cd37f6a3d90a0907f0b1c41f80c91bfa50ea41fcaf7058e032441f94f116ae56844e88e451c622c6c297866503a22afc578835b1c4551ae4138586907f38c416380c9107e50ee1a78e23a57215442a78e23180520fe5718aed058e38c4a1d87c70bb2227c4e88e45139a244c6d189cf01922ba441f8e670bb2470420886a70e222b942278c3d0a5e245433295a7090638a4a35549d9f0e16f2a35c30b23b150f63558411238150ee71882c701922b9c2a8854f135a50a610a8c02a37751ec89ed3a3143a1c32718c0c91c62430c9eb8e30a18716e40854e319c6203245718661104e4932740c5b904ad38c67408e309f8b0d6c8614e819bfa0b1a718cae3058e03243e38dfd07222b9c18085510a9e38c474093fb23ce4c9451d87b522ba10dc35295d11e7611cc2544e818d561044a9885d915d938c60649429139a368ca6884110d561a9c166874909d213ccaf694271d0137f61a790c3297128ee89e881293c70d7486142c78a92278c5998b4316de) (ReplayFast.packedGroup 6 0x153c22145c3869619a2189c5c517821f9c7b5420380de2bd45988b0b03662de45b28b5b16da2d0418986130116170c19f834d06962b0c2df805115ba080c1d885d50caa153c2218b1f089e108490e804721b22464447869510921d344ea92768887022c22143b180a201bc2df808b16ca2d6c57a8b6d16822cc44638b1f0762153c221cde908e6026428a850f2a4a12ac03b844287633fa402885fb0fce1fac42981ff1aba250c5da84111bd2456c255420386962b745b28b5b16da2cc45b9874f29ce1c4c1018b1f108a381c4d184111c8a0ec22e1c06f15ea2d6c3098b0b0b861d1633487451142247c49f89710fe922867f48bc10fce1fac1918d5d04222ed49f447459fd20c9c1928d5d226a1fa4acb46699fd2415433445c39682186430a8b6516622db45328aa114462dcc3a787130406381c3a2841b15ba170c42288a1133a0c5c6f98d771771080e3898b6d0e9e2d0430c861514ca2a8451185db0caa1e444ce899b1d5a368c6f988cd130a1a5434b8bb9062e2ff420d855705ba080a3a2cb7316ca2cc45b68a651542381c20d85c312721d122e1c7130e9e2f644c4843f2062570a189c06f15ea2c2c0d98b7916b62db41898fe90b861e8e407863f0c822f0cae2834d0aa2293caf245c380de2db45858b5b15ea2cc40d98b7916822d941898e3d163e022c2e1834d06962b0c2df805115ba0c342a78de9088e11cc2bd851d1292275449a45c39fd2170c3d185d5123e24fc3fa832512e32e5406e85ec927f0ea4b0d9134923f0f4c19b80fd0bd919a62a78669123e507c2e985510986269ca1094ca923f558c1e98a7a8f472c2c18a83171fd229945118b310f464d442ad83a9226a0e9c3f580cb097a1d1419395251c3e4d9c2f647a392663194646895f0afe15ec670865f08a207447cb47458ab6032c334d4bd064d170e3d18971119e111c2bf80ef06720cdc17b83d3101a210c2e1850d26590c4e57a8b311682288c5508a6516ca2dcc3a795d10e263a0c56e845308a20d2c1898317062a2edc41a8871123e19a42ed85d71aae12bc18593471a3d19a670391b91a3e261c4c58da31c8a156c7fe95af0cbd0c4e3d188a1119e2f8c2bf920b177106ce0378b3116162d045ad8af516da29945508a230fa21f1caef85d9192a184c30a8619139a27440458da31be6233472291c10ab60c5c18a8411019606cc5b286691c460c4ca2a960d290519a62088aa114462d04598834b07622b7458f844f17250ec65ad834d06962b0c2df805103a212ac291866486274d447118fbd28620ec495a893e83670e443e3841b1b020f945c6406f8172184c03781b316ae2cb459e8b0715e241b457886130c7e190454182d329562d5c54c8a5d24be2dbcad089cd13a2368c6478e450ab615fc7fe8ce10cba197c059852903a23de20d9c06f0f3a02e4309867d0d0a06cc57f8ae315fa2c145848669161e1d5c72887ff15f61b6c6ad8b0d29de37ba0d9c06f0d0a19f43ce80b90c26458452d8df903660c4c3a28dd71ab62cfc5ac8b7714be4ec23a2ca5b1bf2184c59d8b691f322d52189c0b90cfa184c41395dd12f6161c36d8f1306264fc20d9c0b915ce3d04330961515e6375c64381b30e89458605c86130c7e19048b09294a95720747f48ca5136d458605c86410c7e0d3c2a8854f299624741e89160a7771a24343867d0f3a0e442ec87df139a27446d18c8f1c8a4704658855b051a43cc2bf865d016646ac7c552958d0a27ec53c8ae915ce2bb4b0a8af320d60b4c94a8af7103a53e294ac6890f3a0e442ec87df139a27446d18c8f1c8a156c2bf857b19c202cc6be497b96ce2da49dd8b5480df02e4309806f16ae2cf45838af112f641b652d8b711bf23e667b98a5f93b6323c4f5902c92f72bc405c863f0c822a0c1a783d121164caa037c0b900de2bfc5718b030cd2296c5878df90eae44c464d822701de41b48164669869e02e431f86412b8e21ca037c0b90c264a543348a5b1bf201bc5748b4522623dcc3ab822712f6276a037c0b90cd2296c6fc8a5f1f3219841a791311936092400c81fb1a5a293c06e812719b61efc413849f255601ba7ccc6690172296c6fc835314f63e6464d81bd28aa3e7a7ccca5b1bf20d4c3098af915da56a44ed8c8f1f3240b2908c0ef23c748444ed4669817218fc320866923c620745749349295648ae1e89338a3c7184c31f8641103a1f448f18fe9194a52ac926922b162e284c5488a4b04162d52a55cca5069e4c9c2f6522b903a161c92694ab24560f44a7851e38c2618fc320881d13f629e4576906b1c7e3d5c57991e32baa3e245648aaf061a3a0c22984512bd640f41c589c111da323c6f9857f177203cc0788d76abd728f453c95d115dd3c061ac8f00aba31c4c3a787cd1d062114228899d13463ab44668e451b521a5c18b8ffd0c9519a605c86410c7e19a457b95d11c1119a605c863f0c8219a457495d1269119a605c86410c7e184c334834f2bbe571c79c55e398ca32246f19350abbf17643e38c95139a27446d18c8f119a391465891c10ab643cc8ab8317062a3ff432f8bb703a221c406946698f8e27ec53c8aed20d60e442ec82d30fbe19a44e689d1062e0c546478e450af633846be55d5a49a0d4c4078e8b2a3d3d0657c8aed15ee17647a052958172184c57395d514b62cd47b989db2bba4a545888df92bbe)) (q (ReplayFast.packedGroup 6 0xfea07cc61701f23ea21fdcdd10f310786573824f07f62be46478aed0c2e0a3457289fb147a29e434681e1159239ec6f990e3061a323c30b857b08a2114c146902d111a368c0e8834101e245dc52f8d771f160984086855c83c3323c5768617051a2b9436d857b088e40b40778f6906ba013c2dc8eef223e12a40f08437013214f24d1c45128e90fee573824f0f4a01bc6d189f115ee2bb48e085d90ab627ec51e8a791be6323c489868d07f6278c56490e313462abc1808ae5089e0a3472586bb0c2a18640598d769347074406689a314c7113c53149a3976e23fc7c5901b0a5a391c4d149e39be6368c4f88af715da470420885d90dba3da44f18ae50a5e254c3ce86a70e2239021fdc45107f61ad25d6c641079e205a5c9cb2914922a145038b110c2224546e881cb0c32198a52fc52d1cd2423a527c5df0bba37424f8c81d134f40f4247c48f25b120b61a983011e1d093e1278a79147a27ec5788ae915ce2bb4577961515f2410430b8e83134e25847fe882c934f27ec53c8c8f1be640b400180ef044e31dc19c8ac913e255bc87191772985262e4b0899d0f320c141f0861d0c362e34a388dd087c3276c4ce896107c2198a4bdc1cb0cc50f8640383e10f3125c6a1b8bba85ab113c73142518aa2041a127c2d50f4a01bc40e891f0e224f444db824f16c62d8459d8b550e9e027c58c894915ae21144ce8df312e21ada127c2d50f4a01bc40e891f27a226dc38887d106c22bcc7ab8a7913f62bc45748ae715da40a4572897b159258a4186899d134a3ab47518df310923e2434b8da91362463c5578251049e270480288de92f72bc47ab9029249a2b924b8c22707963e242a8919692932074926493f9c521e443a78ada926b0c143c9491fab9a1fba16ac7a500de2bc45748ae715da2bbc57b8cb715f20b54262887b1163228483542d58bb228f453c8af328723d5c82882d491430f3c44744c5898a059c5e6488f82ca3cd4aa342578b721b8412b44c58ef20a6c97884c50e1d21ee2618777111d109633e89530d6a3fb42288424905b19f4741845312c226744ed91eb105a27f442f887b1aad22467fd9024911f2ffca2a4853866e3a1c19e48098aa23d942a789588f47200c3ff83b50e9a3d922e2c4c5053a0242140d4e9166905a605c862b0c2605a457f8b0715c62c3c140880923321d5c3ff89db191e0a3457d834f0e890a0605c862b0b8a09a65838c7b161905a605c862b0c52184c134828110121e8c5b88b6f20fa1c44a1d854f27ba12f4860821b02d120264118ca48f471e8c05c862b0c52184c7b989db13b2323c644834f0e8a214c1468b430722358478a871110122cfa429cb210722358478a8711163a2026a15947b27b91e8e05c862b0c260d3c3a293e71e2642ac2f647458b662712140c26905021d142e28b6e8e8b2d8405c862b16e2184c334c72520f90a0613482810b8b208c1a794850bd90a0605c862b05022d14221d5c116750ab63e387cb16f90a0605c862b0c5218b430982ad05010ec63cc87270a610ab67b989db191e0d3c86395c505ee38ec60e4281817218ac5be8b6907223b6c23a85b319762eb49e14269817218ac314862d0c2627ec53c8af115ce41ac57c82d30f960eec13487a10d0a1a24b0a8af32a7e2bdc8208391051e41f4402872d0bc2178c4ec8d5711a6230c86e4269817218ac57c862d0c5241ac1698ae915e2184c1408a7913f656a44ed8c8f051a2b941808269155d0a0605c862b15f20eec3e58ae715e2184c5778cb715ee17c441187ef0e220a04404902913ba2b94733924d2c510a068208af884d31f2c64788cd0af645dc13441ab8bb2319464492612381022e36f92b880df01bc5ad8af516162db45a08b3101162dec45894a9035619f434293bb16ca2dcc6ad8b7883572bd45a08b7b29522db459887cb07763dcc4ec89db191e15ec5ad902d13be39147fe89e11092368caef8b790356080e4148ca4835711444698b3114ca2a845118b651efe236418b8315176e20d46ab8891071a06841b982a705020fbc0e58d7c811701bc5ad8af516162db45a08b31035619f43428b6516e606cc5bc85d92776154464a86130a9e273404589a71b460854a1e41b38e6a0ab4aa58d5a835701bc5ad8af516162db45328aa114462d0459881b316f2080c65283b115ba110c3098bc3101e202c16995c5069a2b0c0d58b730e6a0c4cab441ab8f9a1d3c0d58e8301e603c42298451171a35f447a828721c64e746ba444380de2bd458581b316f22db410183b115ba2d6c5a0808b1ab62dcc3e6874f08860d3456180510b8a45ec58f45c5869a16fc5b98b6d0b86171418d87f50d4a45722e2c74f194a3ca43fa83290e22527c42285d31fe6266a2e1cca50bf62f043f5821d10a5110e71192430bda03ec76f41ab8e9e0c34741857f08a225146478e6717c6258442287990eca438c7fe84d90e32355c85d8bb703960ee40a681aa8763329410d858d226a1fa41d890d117850ec604586af086e4bba101c06f15ea2cc458581b316f22d6c5b68a651542288c5a08b6504061f345b984430c26185430c83b10b861d1458f8add067e0d342978421118e2b0c8af90d9045a30445c682051fc9110e03781b316f2080c57a8b0b0f9a2dcc07b8b6516622d6c5b68b411c7a2c7c3d183b180de2bd42e18745069a16fc02883b10baa) (q (ReplayFast.packedGroup 6 0x214c1c4914f0aa20e0c07e94a30a9e54f404885c503f63abc89880770765247e41185f11b86247c1d292d909da2fbc33b867124a616dc0ee4c678c72319a7b5c3cb102d3da63928b689e834e7c5784f2b85f21c3a789ca1f14c22a745de4f0f942e296454a8bbc9ddf13cc3a44edfabce2dba76dd5b9070d3b662238dde9d1712a425384eb0a793a1e5aa8b1721f22d6273dcafb1fbe2b2a734c8432679391e1a98ed09c830d4c76c4ca78e26539c6534dd79be6399c6118dd716d51afe5b88b6915c2392435f8af91c7b07fc88d4ded96aa2d8c58c8ad71f8636fa6f4c3c71d15377ea488a9a9baf2b646dec713108935de3fa84f525b1346e35387f508624b62676c5fb178232447954c0b878e0f248634bd5859608925e8c29d240a48fc384833509860bec3c34ab3859a08924bbc2ef04f5256616783b28f8303fc68d45cba7a2247a07cc54901f1127e01f804106710d260af912481f31e9403780f906922c9459e8b390f82127c59d867d0b962cfc55986392c3a4f2c5a195d90f8a39044e689cf1a7614b42948ead1cce262420d8c99108a199c77e8bfd095e07a45e8449f86921e9403787c101f2127c2e58b3f16861f145928b3927961a3459e94a10e2a49947218fc5139e274455b89891c8a074477e865f0a06301c9e247c186922cf45a2895908860d2459289590f8225dc07c498384364eca4bbcb43104e575ca50495986922cf43e08b3f262a2d143d2806f01f2127c59d871307421f24342834f1e220c8c07781ff0d2e25ac4c18d7717fa0ed413f924a8f830d245a28b3d01f21e9403787c112b2110a3e0ca15116233b2282cbad0c190d264bb87c1136e1e9403780f906922acc31c8c0b17aa2cb45428b2b165e2ccc567874f108a266c1e585049a5b238c4e04c6796c22b5c5b38b63061a1f143a78ecc97ab302c3e089770f4a01bc07c834915661d0c1a783cb1bc2326c5ea8019003a07ec0fb8d2d18ce0e2491e8aa70c7e12d42e4812717e61efc28995b697ab03e43d2806f06920f2c64d80ef069e37841138c0b0f8225dc55989e50492032c17c8bf30c262f5492f857f17aa2514ab595d298170d2407c87a500de0d646058d6d879629ea605c0f90f820d243d2806f07964ce460582a1057e52d2605c7a500de0f2c64d838927425154a624ab3874220743f887f31d722f0480382c324e234e21a4c7c112ee03e455986392a2e0a04825834918162dc45b48b7d16ee2b8472492af1d962112605c639294e185c3ff89d913ba322473388bd28952ace60580f90f4a01bc1d087c10efe25dc1a78323042207e40fb8bc1246a492c1c38c1d185a13a41da94250b9e03bc2768521088e16044a28c8f17c6276c5598b711c222dda559d4a71ada3ebc6118ab298171f044bb80f90f4a01bc605882706920d3c92189e5264e49fc0188d5d06420e1a1a4c827136e0d226bccb2b166a2cbc6b88ace9aef323462c94a71d2a32aa63dcd7115a9302e2a880f90f8225dc6058c7a9adb529c4034c7b869e490c2a78d7898171e9403783a106b24ecc1928217178231eca958c2d09d2527c27687a500de05942a794410b9e095c6de47c18f4a01bc3e08b85898a1f8e43d87e32a8e18323f1c4c5002a50cc44743498502545c1ac8f010f7a16f41a485d9170a37b43e18ddf16c11f064bb87a500de03e4605801919da209c6bb91512a460a0438893b306b20e2c1938d6d01961f043f18cf885030a0459647e3aa2e0d242ec87e30f862e121a4c34916cd35de3d2806f01f225dc6058ced104e0834a914ced853a00641d0924b260a0e1c0af8b951a7252c4acc4c0b81f228562a8854f142926a603b89a8979b1aa435584f129da26a603a874892ef03e43d2806f13520f2c64d80ef069e37841138c0b093e297c2a88bcd0a9e17b49fd8c671c464cbc77c83010c7e1a7c065838b17e61ab43a6871119da35dc5968977166533b66768b569aef33b45b58b6f0f8a1f8a676d4d312fe37cc467899d0b02113c653c845159931de10a862698170d3c6058c7698f748ec03d815f2a5520fe2278e99107d31de7118bcd869e297c2a8941d248526a64ac87a500de03e424f882719b6161c36d855127e252042de854f294e26a45e68977165926a61a78b5716b226a47888127265d2f366ce86170bb22764931947692b31e9403780f9093e25625dac35b13e1297e36e8359257127c691d923d064a087406e807a92b30d3c2f688271e2633b224fc8b107420d3c24f8e230646557c648815f228d22c639a955f10131ab403486a881f303e457445cb898a172c1e7887b2691172e26290f5111e4d221c2c5cb070903e607c8af083e7185430c88631072248c8dc86f90de607cc866424f8baa0fac1f8838b0cb6329c3fa40f981f22024127460d90863e7c30648098e9e1e94037874d15e60f2c404424f81f21d5c57c40f981f22bb20f0d14f054103e63d2806f049e25644f880f903c227344ce8ae715922bdc42285d928721c442628f3b116125660f089db049e1e940378af90c2e36743f6880715ee2bcc1da87350aa24ebc2a7959d12b120b6388896111da175432d87f5071647a207ccae703c2276c4ce8961049e1e940378a79147a27ec4168ae501f227c457b852f0bb21e443328ce11bee1cac0e7861507f503e657280f915f120b6416824e93c70d4c7a343fb8a5e) (ReplayFast.packedGroup 6 0x3ebc2bd44bf8d923704362413f8a9202e4367813f02d2116e1229454827f02e409f882708b6402425f450d8d9e2f3410a8494897f15443678947242a025c447878488b702e4367949d18710e16236845b180504fe05c86cf027e026404d8169070a118c96e8513097e4ab421b945525b23be225fc23928a9123e28c85150d890e162a8854f27f64bba0b4c6c70a3a1b2209fc0b90d9e05a409f848f11620e12247c6cf29ba11c61d9815f19221a9c1ce87f4870b172c39a8f2108e21fac4dc83850e1904fe67684710766059409f947e88e31cd484086a7073b10dc96c416981721b3c0b494dd08e222c41ce44718aa20ecc0af8c910d521a9c68d945d08b74fec36443b38ba62e2c27292fa873b1cd47908dfd0d4d05a605c86cf261e15442a7846d00821b2205cc0f902d218ac05c83cb011d0d261e783cd0c1909461a98de882d31524034c0f900d205a2094c50d158903ee34286f480d3412403480f908e216cc1ca834f0b8a271407d83b5078e302c314853704a21dfc31c904b02520cbc1a48b7116d22b845bb8e49108a4d144cd4349869e3eec4ec8c89287e3a7c1c585d506460c942a8867327f644e40908c1c865f2df45b38adf1ae22dd2128c0f90c520d3c2a784c30aa217b4a2a925b053a401c1918387064a07dc2e48c1d024219ca07dc0f908e216cc1a787bf138a0e5419a83371fe648ec1ce85ef0a72387c93f832701f604848bc8629218e532c4ac842b09721d0caae413f812e026ca20820f065d01a603483b501f211c42d98e4708b60ecc1a48251027e1afa128c3c9078e431c1da854f098609442a89455065a496c14e8ab303f90d2607c847108b60ecc2d98e4700a201a41e383c9076a1b6c1a4904b091e2be40288fbb13b2322492c8e9f0baa41ac3148537095219cc28a91550ba5123e5b78b7d16ea382429b8ed909510d262a78551091e1ce4a51906b0c52130c1a4448f8d52496c4dc94ac88b711c407c85b31c8e01a41e383c9076a0c04a4283551046431c1288af9027f18e4a53813f15ed0946261945517fe2f443a6871115ee2be409fc7c3100227747339628825314dc22d84bf027d01a624780f908e201a404b812904a2263e04b809b2bc9256604b809b0536153c1c48167131d0ece2d988230be21fcc1d292d90a7244ea094c3552b8901a62d98e4700d204a42e290c70c5214dc2a8810710a60cf40af915504923be41d98e6f0ce504a648f86290c5a33ea034c5b31c8e5214855835510460cd419b85c50492210c77c80fb1c1618a429b838b02be17244ac8673240a01a4094863918ce412c9e184a3294e111c57b87dd139a375c4e7448fa04a123c04d8097128d123e81280f908e2154424785c50b66041c42995e522aa17242e785370ce5412607c84710b66391a6a3cd4728a940f64d48958a04b0c04238448f8be2123a803d23b06f6002427485d29fe70e0c1c0815f02ce357469c4caf8f86200c6578f069faf0d3c2f64fc39f160e2213bc09701360bd46e083890702554413b4fa9803a3f3a7c5c551052e34c62a7809299f7433caf249478aa2041caf2447181f211c40b4466d8e2a0c3a238c66d01f211c430986531a624f9c4a382812096110c7c591072aea276c4ec834f1d5a323c6f98c8919f63a5c9ff49479a6211c407c8823290a03e43168629128d33ee5b5828d163919b633680f908e218b43148d31128f153c2a890cf2bca0ed4a1289468cdb03e423885b71ef20154336448f9046123c3f9466d8b6e18b43148cfb06aa19b40a28f9f078e5712698c0f908e218b431485510a9e173c7e14cb39f321a9c274807a907f1f0c659444388862cf2286cabf196e2af21a4c54f0aa2496c1a485d288e303e4329891f0a1a0a047c58fa9107e412c3bf86391a62529c2a785512a7611c41da900710020d3c4ec85ed191242ac812943e88e3154470585d10b9211c2705c389052e07ec4298e0b066911c62a784710aa2529c2e9815f131e04fc291853500f60a441c0838b222a50fa41fc0f90ca6247c28682811f16153c2a8953b053a20fc1da8c0b0986496c38787110e9a3fcc3e188011fae27641a78c890bda3c1c855902587164c143734ff396e22d14591902916d13f5e3e1880113b63ab47eb483f8aa254ec07c8f351dc2057c2e8925b12b244c41a782370bda1b9c855450d81f2247c7f99025076a1434a5185ef0a9e15442e4883f0522084c1c380092181409607c850d1f7b39bca51450d9fe63ef407c891f0aa20ed441f854f08e21dfc82594250a1a057c2e8837b027e14d403d8213276e2be4803d4a72ae62002286c551123e174ca3d850d096a401c03a829104260e1c86094ed12b1401e03d87490d4e1ab48bc81f903160e1a41fc54f265626544b3801f13562684724883e9f7b3fcc3bf8fa90a9e11c42a880f9200e057c2e88fbd131e04fc29a807b087a0a441098381059e1ab24c7d4cb131e0d540184fbd8a9e51547de50078aa203e42e9914f0712550414b81f903f6005442992ef066a1434083812b22f1251e4ca8967128e007c82489a09fe703e47f985f3294644949f14ff38aa2153c7f9815f0ba2449492d4ff38a9e15447d485d309863f0e7e19425078e28548354fc39e6a3ef601f898e9f5303e448f85c49f331aac16686a69f2f1f0c7534f8ba0e62dba7bcc35d1e8d17160b280970792))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14341c1838912b22712286c165079e0dfa1a4c03f017214342a883488a1b0f2c75d82451f56378483b86c6869300fc1e580b90a1a0d2431f860d21ee1ecc973450d807e02e4286863f0c1a1df48194a158e2643e48a18e2893430d6c4e5449186b2124248fc99b1c51223eae581de869302e436a86cf0692154405c803f0aa6515400b8f3914e652e4ab094e50e9a1dc43c0c9950b9319fc51d4553879a49b2286c03f0172116e5fd844d1a4649b400b444d8ef6119c3624349807e023c05c862b1042339c1a4437f812e0782177c7c31c4a1ffa148c51b0a3e1b12096c75117f900fe096803f0172153c2a485cf05220bbc04b81bf07123cd40fd878522e50bbe00a82970712348c17d86d508da3d62148c5490aa2153c096803f2882295c50a862d20d507860f0838884df2cd45bb8b6921f22c8a096c03f0172116c136403f9342007405c803f025a09bc48f82ef0d9e07543a1829106fe113491d8499069e174c191832504221e02226c4b5186d0dfe05c803f025a268414882ef0d9e1524137891f048a12642e9815f089a0ed41bf81fd03fe51f457b904b15f220044ed8ead15de49bc579444d848a006419a8bed0a1e4d8a148d4a30b920a441c382cb1c150bbe4d080b91bda04b213bc84515c109be0209454825b1524226801d017209bc36a846d111e09dc09680970f0a371a13bc549089a007405c826f0daa11b4447801903ee1b3468d8a2484df113444780b904de09dc096809702ca1e141c381fb0d8d09de0fb81f90d8e346c1c0426f817200fc2a4844d003a223c6c5846d0b661efc00c891f0a1a09bc91d839f063648b42f78539025a4fac4c884aa84df00746c5846d003209bc5ea812d012e154a137c239251e1e141778f5b1a3609bc13b450d807e16cc00e8019123e02e4286903d0d521a9c109951b090e528c0c58672889b223c22680b898f71d4458e4bcda0162da2447c0b9134250944474a29890e19ca447c88f19f5268601f891f0172375c36b86cf0a9e15449528a291356268449789270e9a1c94aad83b51abd27167a28b8b027f01dc7a140418986271201fc0411cde00fc09f83b50172091424c81690dae1b3c36a8549138a412c31c8f551af24dfc7848bcd2ba6176463d4bcd8fb627344e38da318b2156421086c2938b1dcc5ff4041827e39bc05c80410a92006401f8099076a09140b486d70d9e1b5402a84991db2057c1bf837b0b92077c0fe87f30fea07fc3d887b30e220b3419c91e70e8e0894077814709da032c4e2874d0a42111c6bc8bcd16462ddc5b484210cfe35225e6c7510d7e42e465549c5979a2ddc4e28b68979b35e45e68f971002276c7568c8f0d2e19fc6554f978f3a1f246688b1c9db3174c2fc8bc125b20a441c34e6fa8aa00fe09f9425007d12567e68ae0807f02e401f844d8a9e154424a403f807e153c2a88549012211326ebc0b91aef153c2a88bfa9a4712fc48e8bbf0d8d00fe09f80b9284a00fa68dc2fb0f09302e3e48c0a98cf1d443e487130cfe302e37993db1d2901069549613053a1fd41c3815f172900fe2a88c0b0a9e00fc24a80410b961ecc19c4c0b8a9e2fee02080430d911afe5ac86bf16c5224617a87848d872c4c58b8dff1639126628c85151b8d11362a780b92882010c5148c67292a1b3c605413f8a92126404d8099027e02e422686d508c629dc28986c328aa00745fd8d2325591b0e24c80b9089a118c2a8854f1aed113624c813f01721b0c44894dd0aa23d549bf8f09089a119c02185c907060e247a2895983f644c2226c13f29ba02e44488f5526fe18e42ea8e9f139e399c2a8854f012a17241c18389071609fc0fd86cd0e9a4b5422648919e6e55ec44846c3893204fc05c855112b2153c04a84410d861d0c7378dd72662145427a923b1a3539be09f80b9093225643a1854f0882154404a8dd72662145427a85d302be01ec14883812a36382e12280ea9baf2fb405c46c3817212642a8813f012a375c28a85d30d860e8468dd3051fe51b0e6f686d70d86346c3f98dfd8f660cd26f6c24502d1375e24c8551017235de5f680949a370e8c1be901297db09146e38ebb066a1464a304bcd9f5e37b24acc5510ee6153c7b28094893325642a8813f0172346c4488bcd0daa2fb46c5845f092a12642e491c70f092fb62a8888f005a005c00a804318cd2f3609f89591a3622442a88d77251602e42a78495179a17245f687849aef154409f80b9111e00b400b8c0a9a3725642a888270172346c6bb86d50f76362c22f849509321e14a848fc31f16057c1c0831b2a35362e36486c505f21e126bbd28b0a7e256409f8d1b0e8615442a780b9092a11045e687851f863e2ca84815f0ba20e0427a94e09a37154409f80b9111e153c60586d518ce010c67dcf650eea0052633d36129f5302e23694fb0eea52e4a728f3926b63824ab085d91f2d2566a6e895897a31d445974ab3a0562d7a4e2c67f1f4d25664e2813f017215444ac8ab30daa153c24a84990f0a3e2ca8483810746492c11244998d8e090c0fd849925912ace05c89590aa2271409f853f0a9e11b42208495179a1e147e18f8b2a1217446bb924b15652f3636694fb03f61262512c2451b8e3aec19a878506aa28924e2c947017112463df849104f525669d7873b097a1fd46c585d2928f0d4c75e46bf9cc62c722e2cb3b16d2) (ReplayFast.packedGroup 6 0xc4c30985430c7e1904a5c863b26922a0c3d389b3191a15ec146857f137a39143068873002a004c5278ffd0066558465f8995036641aa65fca830f4e26ec5f18015002623f47cf88431dd223fc8358765197d00ce2a1863f0c8252e43068873002a293c00988fd00663e7c421863b2692184c698899520d63fa4407833c9a6319f47cf88432ba233d68358cbf98de561a189c23d062525360098015197d0c4e320863f1f3e3fcc4058811257909061c59384847b08f4120854301720c4c5008779048e1b1c3d990f690c300dc43043138a8602e43bc86410c7e18ec17b82f31a462a4c38786d5206d09062a1863b2056090411e84c500de33ac2a1863b205608f42628cf500dd0906189902b129a08f412085430c26131431d806f22a62ba401d83d10f4e26f47229503137e21244d98c8d1376399c4da8c65196215fc077910715da2bc42298d3122b60cfc9b78f76a2b73ff4169915b171a21846f281d10bae3f946e8838d07e5456e07781cb077203cc33183f1155e1e3c3c695ad2c5134c60588d30a2a71e9c4d98c8d0af62ba281ec7352a963c824a6c23d0a8618ec8158613098a01bc3d389b3191a2bfc2bf80ef220e153c9e74313847a150c57382419c7e0c4c1e887790c7655a4a6785510a9e09044a6502ba05618ec12383d1299e2bd2815c7a707a218ec8158247299e2ba2815c23d136632343bc86130af6111c8464fc38836192c9374f9796062d746f58d61062a35042f095449cb726d44d98cc71912323474e8d610e461c846ab88d90af60c5c18a8e5a9eb326d4644944715ee2bb42ec889e9cb711445db4ceb9a6e480a371c7a7191629aa11ec6e3047a150c05c877d1cb508f6371823d0a8602e47cb8af2847b1b8c2a180b906923f0c7cb877d19d608f4815881d1eb140ae5728639205640f48a8d0f915dd40f65ec8cd3139e266c6b08aed122a0c3456f502b96062c145658a158a5e28527e1c5430dc602e45738f97869e43da72dc6cf206533ae36a9032847b1b5c11e46e39f2e18ec2a18fc30c763e5c67585430c261b8c67a8b3d16722cfcb0e87a7136a26ec6638c891cce2f8c5dc82271cb632944079339066a2b4419f834d108a3efc55b882d1bc9396e9e58e43168533d6320863f0c261e9c4d98c8d0afe03bc1e895e4980b1e9c4d98c8d0afe03bc4df8849137a39144dd8be319260b4c1e88337067a434419f834d044e2ee4a858abf15b23ff46f281d101e60c3412d85d71cb6547415a8d5491ff11443a787a71366323487989b518ca32c44dd8e670f9a236418b8315176e35f443888ff01e6034c80d8d16975f1e9c4dd89b317c632345dc8227121715fc0778c048dc718ec7cb85430c2626dc3d389b5137626f46698e6717c63914a8186e3167a282c5928b39167e587459d93c729ce3ff470890071fda1c4c20d85290f261154185890a8dc7150c3098f970c761e9c4d98c8d19d60b4c31f8baf0af615fc22380ef07a20cdc99c834d0dca16fc0288e8a884b1e9c4dd8be31cce26d46698b29165e2cb459587131b6636143a78bb9084a21143c98db9120a0c2c3714baf8f4e26f47229503136632344dd8be31cce26d46698e872b9e40f4a048cf522863ff46d487130e9e2ee442287931b720c2c5d74f9799d618ec12383d1299d112e297844b122a40ac3314ceb8a8618ec7cb8ceb1f873f0c0374ceb8c762ba47cb86130f4e26ec4d98be3191a15fc0778af31eae2bc4a0882271809134e269857e973f1e9c4de8e452a0626cc64689bb17c6399c4da8cd3136e2b9c5798a3d13f62bb47ab925115e22bbc57492690d6e3fb44d18ceb1ffa114c2bf830b1ba236e46ab80f5176d13366c2841b1b522d5c2668a4b185e570c8038b9f0a613e5e57a863b0c261e9c4d98c8d15d215fc0778f96a29f1eac0778ece9f870f342e78fc2a2872c945888f4d165944ee5ab8b17051a2ce2743ce871651446e5dd83b720ad445611f92caa20f0f44a8750f58ef252da86ec009257d436636f930aa1a30f449b950cd8da23e627c5cf8b23bd431e1e78165229d42e613f86f89967095408c46f999661be2602c3d106792a2e5458c0523714266ac19135257d41de5ba867f16cd41ce70787f4a0db2bcc78a8af6914322848294ff1843a3fc282acb391ca62d52471ccdf11c64562828c34d066d02be10e80aea093324403d87f505961aa281ec7a713763424ad389bd1c8a399c4da8cd3136e286c52e8b1b16d62d5c5b0852f0e26380c84c90070f36198ca8a87532057072c6e8502586ae4ae2659c79d0ded264624789910d4e26a46595013908a2b7211ec77d0479401e389806a9fe718fc3208a729f4f102c3624f9787a2531a7acc3d125cd3d5611f933c9e8b454c7454f4380620cf2774c6852651293e31f8641002d00f6009801700791496297895f133614943318665122a18645274e69876a3ba24bbce691b8225da737c5ad197538de71b86629c6b19f45cc4d43889e14bc6a14e2b8b624612712c5ad2a6d382e31f8ce698631b6c6184dd79c56254a6bcc775047933ee3b995ee995711b425f4c3798063f3c10f807908792fb611f83531baa3af25eac8230f712eb63a88ea71639295e4118e349477123c20584be944b1b5c6bb49c5a66a27924acc7110d4e18e2286c7750e1d0d2605c803f0692026432083cf02ca2eb4775808f103a)) (q (ReplayFast.packedGroup 6 0x2d8c1869385066646a47bf83f107160e3456088571aae072c1a6885110be0c8c0ff8263203a0fec0254abd949e1eac4df88491376399c4da8c6523523d1456b94ff270a0ccc1f8838b071a2af40e5834d064a032c69f85d7049e1d547874f458f5626d463289bf109246a465887cd2b12334c4d9867f1b6647fc6d48b8723ba4292743c54302460834a2a4c058f5626fc4249589136a31946698a5516b23a1c5aa91a90f9a3cf433f8db323fe36a456a8b8708360c5c32548ff95da2bcc57487ab137e21244d98c8d136a334c87988ff1e7a2bbc5648c05061a072c1f84f3d847e4daa774c7ab137e21244dd8e67140e29245948b2f16561c4c6d981ff23ba2b9c0918acf061a01c471483f1235e1d5486b412399c608fc8f8858d069649fc0918da704e930a63d589bf109256244d98c8d136a31946698afd160627fc5208aff16122c14a2b96211efe46a460290f9083647740338619121a115c2bd49278f5626fc42489b3191a26d463289bb29724d2442180131f3e3ce400b801510e655848358cb121e631bc47e8995124e1f3433f8db323fe0a1c7bf830d0506080420d83b5235e56fa5cfc71906121e4a1b1c30d076a0edc1b1881b07e61d340e78c2888b7004c00a8a7308b61d343688b9e9db3032c06e8d171922405a676c6d319da0ecc0ac8c9120e6412271dc6150af530163d589bf109236cc8ee89b519a61c4c90c8da92b1226cc64689bb1cce31948d48c0517761d547d68b8c980b1c4c80392010f25293e01d803707be2932485c6e516111396019854303e62fcc1e5874d0ef6205c306816519422f841c481e125b21fa413f81f903f63aec76c84e51bc203bc07e86ad067e0d7c2568a4f0db2242c2238af50f5626cc646858115d1293e5278c050f5e26d44c28af324a21be2698d1a91ffd32fe00984cc995708e40b44ca78842345a602cb5b16e62c7c2e48b64973f414c79c801729ca32ac3d3852f0da626ec7e0958697232c7c2108b64949f2cc45978611200e2caa3c0cb2917222d52266d4b91e72005c00a94e50f0255820f9c54303e6293c05c41f3899a07cc80c44cd806643d4266498f8baa156a485c3af1dce2ebc88084a0920b2b947318aee899b152426648ffa2a22b92372cafb21f22c12266c1f3012e00cc59f9311167a1e9c4dd8be31772089c1e8895715d107ce01990f5006607cc527809b27de52da238c7a7136a319465891a71aae0ae415a8dca85a71e9c4d98c8d13762f8c4da898519a626dc5aa8b5921f213320f9c1f305a6025c04d87790e6a5362169c5430aee293c23886e500de07cc4c7868d00660b4c482890b11fe2e7c579821528812e7e01994412a12206c17b942291ff1e9c4d98c8d21e626d46328cb1137a39144dd8be31cce1a143a790431c2230bc4d190bd056615fc7fe88fe9217150c2bb8a4f08e201bc3d389b3191a43cc4da8c65196226ec5f18e670d1a0b4c53e8f95161211d4342874f177230bc4d182270566242a482c577012e026c4828af0931f15dc2a1806f006603243d389bb17c6263c6ad8aec931f15dc04b8aed2a16089c1e889578aa20a1a0f9c03321ea07ca31fccb10c7e2e320f9c577012e026c01981f315e62416a5b85511b820f44143c3352ae20cf20f9c4710a8615dc52786e500de1e9c4dd8be3136e26cc646803303e630bc87989b518ca32c47338cd305a61d3c5dc90bd120a255c6028619011220e44598923050e2c143898db900e208c24abc5770f4e26ec733874f217a2f8c4db89b3191a30bc87989b518ca32c41698b9f0c3220e4491828715c524162bb854300de00cc5aa8db3296e07fca8441f38f4e26cc64690f3136a3194658898519a60b4c54c8b6b16ae2c1c5b087cd1b0a1c4ca688af1062e52dc602874d03e51b963728af507423e2a372c6e5079a00cc90682f524961d342388a4f131e2bc43d389b3191a43cc4df88491376399c1e6924b098a0d842bb82d3012e026c3fb90bd120a2d6430c8615011223945cb83c507120e2ca62956c920b1e9c4dd8e67217a2f8c4d189b3191a43cc4da8c6519621a34169868512ae30bc57682b38c3220e45c689052036397432a82b31fc930a64228fbf0e3242ea4c7c7a7136632341e6857f01de263a372c471079a13142bb8a4f012e026c4db87a71376399c5f18cbf0e9a370417a924b18522bc435a8953088e2bcc6988de1067a0e2408394c5026204bc3728e8b194e567a32cc7a7137e21244dd8e671b6619641034d318f4e26cc64689bb17c626d44c28cd3136e13345aa4cbf806652da238c471149e00cc87a83d10a8600cc0648b2d0aee025c04d8b2f281e2b9c3a794b72672370419a834d0b7e01448948f4522b90a1e3a787cd0f4e26d44dd898517c638444d18d7511b20a1cac54baf9dce4e0a238c2d30a8629245428b29175e185430c808911ca293c5968b310066131465f8543098a2cbc1b082d301361fdc3d39043137e2c4442494b705ea11c45678b97078a0902238c6df19da11c265fc42516612ebe5278543165a2cc401994b70ef22ebc5974bc39c760cf2527c033262118fe8d4863bab1237445dd838d07d508f61c68bba806700cc31f8641047a0c4a25fc6cf097d0c4e7cf88431e7900ce320863f047a3ce431d93490a8652e43098313150600cc704860d10e64eecaef4033847a18fc3208f391786) (ReplayFast.packedGroup 6 0x26fc4248c6519621a143a789bb17c62ee473390bd13462b8c254c7cd11960c5c18a90d5095110962a18283013a04bc01981f301920acc27b836b165e2b9c2128ca50b86206c1da865906862b3c43bc21b08b64bba32ccca50e9e150c5248a070f5e26ec4d989bf1cce2f8c64688490e322ee48a182270cb2116c567830d1f7e1d948d790ba8cb318640e5857f07e203bc1868c6f159d12a63e68317062a360400588af124635d414283670951170e2a185c3285d0dae5098a5516062d6452587a70f9a1a144da89bb137e23644c28be310920c5c18a8bb91346360400588af124635d4142836706d612a69c2823085671e0c40d83d328424dc4009803d00862654821896720d63a2c24f834d0b7d04be01981f316ae0acc097445b84363ca42c642b389ee150c5968b6b160e297454c8a1b01921e9c4da89bb136626fc6328e67191a212457882b308b612a432c8719015e50bc40d83b523522eec41e890910ee2ab42728dd123452ab63d389b3191a18641fc857f0af614bc07a80f308ae034c1fb8d16815f32942ea8bc10fce02bc72e46598e9a1d5440d83b505a512a619f8e2326550b4e4df8849136a3194169863e88b7132c2eb852d0e2e44d42ad8e2901964f7c56c42d3937e21240e58e9307f10ace4c28cd316d61f3452e8a9914362d84a688d8521f20c5c18a841b1b02002c41a89091246115cae1857b0eaa1864431412f8f064c34541409d850607cc019854317e60f2caf98c0515d2150c14181f3079600cc5f995f3180a2bcc2a1828303e60f2c0198bf32be6301404e8af10e9a1e9c4dd8be31346399c85e89b3191a1e0c27b868520862ee401c82271bc20cf419f80ef19fe3bc4556857f280a04bc346845b05661d94564412f8f4e26ec5f1868500722ee473390bd136a334c9288aef108a10fc6dc8659171902762a18af10f4e26ec5f181f300662fcc3c185130a3a1d341e58b2916b20b4ca858685044e02746f0833d08b60d7c097813109521a7c2514c058742492c650815f02ce0a1c9db81fb157b0afc150482d8caa20b222dc6df08b52ab63d589bf109226cc64683cb0c32072c2bf80ef034a515419e83ed07163be24eac21b06ae0c8a4aac4531c751c6618587190f25249e6e883ea8cb3229432c445b90361464a6e845b0ba5139685e8cb10f261e448d58dd088b7351c0af8c9086c70f3c40d428389ca0d8c5a08b730506116c57a42838a862cc45858b5b1542299451180330d6207cc5b2867f15ea249c56e8abd20a613dc3bd8e0b13aa23c4141833f155a0ea489a87eb12a92ab63bd85431662334458f84631b8e5152478c7130f9a1d5414288451e162ff2141c713061a23c45568b8d10c621446218c0511da23bc7568da3111a0a0c87c8fc917763f940258c2981a2156a602d1af0c752af618687130f9a0f4c40d874d108a266c4d2898510922ff47c58ac3260e0d944e04aad9efe31a46d448f18cfe18640e583f111da23c47568e451b521a5434b8ce11ffa106c2ab864b062e053407a80bc924f4d4c1e98abc87f326f472289b3191a18642bf819b0cc50d8e1fc845b06c60d147bb88ff155d116e2a884e5006607cc2a7892728aa024422d49278a86091410a81fd197a0a8a091c21b02450d8e1b18af291ff2e0c11f853326da30021b1c5430f5626fc42489bb1cce0fe4272803303e623fc04c819707a633b440d874d15ce0d8c5768ac9061a40d47ef824f01fa2b9472e8ebb0da23f421b1c7ab136632347ca89bf109226f472289bb1cce26d43468ae315da2ba44fd8a7915921f341db83631f7e2e7c85d88d91fbe14a47e048ff8f5626fc42489b3191a26ec73389b518ca116c27b877b10364b741da95890a662b9c7ca8ae315da2b9456493911fbe0c3438b875507e2072c31f4533847e4e1a1fcc1f300660fe41a28343124e0f4c2998af3157a2b6a299c33f0a8623fc5568abd2b0e2b5c3d38e0b1b6626d40ff8cd30646361487c91350fd61fa42088acd096a14cc27a4abd99c63a1c7cf4aad9eee41ac5778f3d0f4e4cfc5724927867e206c3bd951f124e4d4c19b80fd1559249e7bb8ee9155d23fe5958ae7159e36cc0ff812287f3150c272803303e61eac4dd8e6711fe249c0cb83d310361d3460283f918522af45ac8af326a62b6c1998ac11f1703f48284abd8f5626fc4249589136632347ca8197136a26143e68f8b157a47fc8038d1f17fa14a48dc828520612af61e987ab1376399c5779353157a2b5c2948fbe9f171eac4d98c8d1f2a3d145aa4c298f5626cc6468f9507a6206c3a68197137e21244dd8e67136a31941db8c29143e2d645b18af326a62b6c83f80710e5242ec0e791a717613ba611f936c98531eac4d98c8d1f2a206c3a689bb1cce26d44c28c291f164d4c7748b3b1b7a2b42774c7ab1376399c85e87cd076e26fc42489bd1c8a26d44c28c6519623ba456b8fbf173e3f7c1b1852921762e1c7e0cffd0d160aca7cac03b006e16045264f8b8f5626d44c28aef1dd31f3433f962b17f930a63e68b550cfe2ff41b588ca87f31eac4dd8e67136a26145428a4916522cbc5958ee90f9a47fc1db8d1f200e3fb41fc85290a5e3f52602cb09160a1c4cb13935315c523fe2a187ab137e21244dd8c931cce26d463284e500661ac40f984f70ef6206c1da958918523ba447f8c051d0e293c55e8adb143e))) (q (q (ReplayFast.packedGroup 6 0x12646e38169251e111c3d887b300aa0ce41d78ffb05464ad40fe8225064a032c2ea82d50ab624e46d18bd91a12273435f93d7263643e45b343af8ba62f3c0c093c885ab2ccc57e8d7f0c72511c5038a8514922ca45928b33165e2cac58882d10cfe1d4c4e789d1191234ec7338e450a4a107c0e78b92813b007c2a180b903e600cc40d874d0ef632fc0098017002a1b545fd403d8066007c40e881707a600f42a1801f017200cc5d587710e9a207467381f30026210c25f8c1b099900f62a1801f0066207440b80b917560f4c600401f8a9207cc0198543013a109400f806f0ee200f44b283af15e900f604e84250066150c00f806f03e61bba00fc09d0066007c01e877712c90b4e66f8f75245d00f601981f30a86007c21293410a9e50841e98f0c803f027400f803d0e6a3cea01ec1f3013a109400f83af0a8600f45738ae9149e07cc1d78ae3006607cc1d78aed075e1e9c57889bb1a12032453c8aef2c2a0b5457282d3067e0d147bb8659155d0b4e3bb881b076a13dc16983f98e223cea169c9b518ca3dfc4df884913762f8c669843f1f020b4c31f841b07f2463a1d7c4c30eee0264a28870f0aa22f0450e81c1a7aa500a01ec543013a007c3bb8033084a130c40d8813013207cc79b94510e1e1f9c9508a1d0aa2500c6e393d5088e118c3d389bb1a122b9c4828aec803f0274212803d003e06cc574401f8a8600f404e803303e61bbc59e87a713762f8c9a483d310361d3421280c9167619f48c786b5044e111c9b4854f003e0cf419a80fd125e16fc77383af09422ba49bb834b15a100f604e8033084a150c0f986ef019200f43e68735190e1a9c21b8cfd101a150c37781b301923c845738735190e1a9c21b8551085e4fec2088e5d0baa4204824906b02b2062c9bc81c1066a083c9bd47cd813a109401e87cd101a3fa48ca47cd813a00cc0f986ef0f4e26ec5f18425007a03243f1854f08e621dc43787cd097a1bfc2e3958315dd1f363e685d30aa2584c048486f8e9a150c729918f044e4da419e809101fa16fc4978ee7097a1bfc1d784a110de2b92497d6130c7921de0f98f9f2bc91f8e01981f30dde2a0c2a787e3097a1bfc578886f8b8e560a3f1c7cd0ba6584c99547cd82b24e4c5ca870c807b00cc0f986ef0192150c40d854f28420f4c2398a830f4e26ec68487cd2a623ce400994b9007a24bc5d782d529c91f3638789c325411bbe775877107a629ca212c09d03e61f8a1b5c67f23690ace1d985d317161a7c27481e11fc20e2204ec09d0066150c1b58425056601ba212c03303e602741b5934107a6414c3bd896486d7150c04e836b19d610943d346bd87a64dc4009849e88e30f4c7c5445b950631ac1e98f8b157d1096212847106d600cc22d80c9013a511c2a189b5137626cc7ac8c6519122f8c6468cb11dbe29ac7ca86bd0f9a574c2ec94ef1fb21a145488d61062e3e5c37184510822268c377886e8d7b31946588c89288e07cc01985430f9a574c2ec94ef1fb21a145488f39062e0f4c7cb881b08a21d3478f86bc8f9b150c6448a6b288e06ac6f54471806607cc04e845b16860dac2388b0c8dc71aac10a94548b870d2c95c447196ea2dbc3428a69144e2a944b287830f4e1d3c27b89b5137626cc4df898517c62124a0889a30951116e212809d03e600cc22d882b19ce205c9b883d3129a176479c445b813a00cc415896519ce5032212c09d06d6511c2a18033140e2a145248b29164a2ccc5978afd084a0324596940f20ca17742ef845b08e20d141a18ab515ce4094567447187221eac4e48e5b0e46446c912445b8dc62cca212c54303e600cc41580af99ce02bc40b436b813a00cc159c3cb26810a0e0b283cf070504be10a8d76824f44fc3c8409d813a150c0f9828300de00cc5f995f30796301457a40af87a652e204ec2830a8607cc019809d019202bc5058a4d164a2ce459f961d167a2bfc3d389b5137626cc4df8ae919a626147338be310921c645dc812709ee04bc2e1881b076a1f34568830d1f7e1d941a1824fa35e4e2a097cb3f0d0a29345448a0b16764f1c20d84a8824f1e0c9869348815f150c141809d025e00cc0f980c9056613dc1b584250f4e26fc42489bb1cce293c0938a9d16122bcc12780af0b86206c1da847108b61f3456d882d908a42549c247cd90ee3292238c343263e409456d445b8eb61e9c4df88491376399c1699277099614b449f91351c61093e2a1803305060274064812f03e60acc27b836b084a049c5848af30f4e26ec5f18d09136a31945278099136e2d8c2a882d51efe2c7422d83b50f9a1adc113824f067e0d0c98f8adb009e4cf2127c7a713762f8c4d189b518ca3dfc54e8cb1137e212473391a907f2374431f83f1049e0fac11694490ab60e2c56d80cb28a50fe64da8c651efe32c44de8e45136632346698cc70c32434c67083f90afe11c441680f51b722eda3e6ca9d0f4e13dc3ad82d3067e0d0c98f8adb0cb3013c740945488b7206c6b28286824f13dc1b587a7136a319465889bf109226ec5f18e67130a334c4d98a4f006603243e886850e9e38445dc90bd0e32268c22382270952553432c8127194a170c22d881b1596589c1da83430eca1c5c69841278a862c14b1085510e26361480381ff2c4e1044291858d23e231bc25083a9024e039a32cc4f7149e1e9c4d989b5130a) (ReplayFast.packedGroup 6 0x337c5dd88691256183427b84010a62190456d907f1cd24e12320c5c315e518363c1937d099b005c00980151329048e3e894471ace1144091931f068623fc56d41239612287c54e8543165e359c3e894470f56272492b89b5137626fc31c87250e56322464988491a820b4c42b88ad114e2bcc3588543024615442a78adb132a0c349c281e5076e082480f403d824e0a1c01e8aff07221332250c30310bd114669b943e807b049c14384250e2a1afc22883450686183401e84a11a6e007c2a1862b0192256c6b08ab11596553429b85b5009e153c2e1869a807b34dc38a87d1288e358478a8d410c4a27fc53e8ab115960e5c47f803d1a6a5882306c7150a8657f457e4451884a0a1c09386bf09ee1c543e89447003e194c32087ab139226d44dd83910622322473389ff148229f416884510baa2c144828b070e9e1832482c0990aa2515410a84990381190638a85430c811afe38a86bf068a57f4437c87315c611c455846bf8a860aca320cafd1a7a3582159c7150fa2511c4e487ab24ae0e641c889b5137626cc57e89ff148229f44398c891cce32340cb86251aae0acc3a984a9822e39543c842b39ba2217c3aa8e1a824f0a1c15984a9024e2dac320833f0686378456d823728a919062a18b2f167e007c3d389bf109226cc64689bb17c62a7450f84f70fa218ac32987f70c821afc31c87250e5a1cac3e992090faa34fc43788571aae240c4348bf308021d3443bc9a3084d21be065833102ea2b045798bb10fc70d5c95346bf8f3a1e9c4dd8be31cce026400f862b07962fcc2a8874d0d6e21141138adb1bc20cf41a881068c83150c5978b3f003e1e9c4d98c8d1376399c4da8c89153a298450f84f70fa218ac32987f71a82495c3128d57177621a44958bf30e9a1834388863908022c74298907f0dbe351a200c28d0802392a306c7a7136a32246a089b3191a26ec7338c650c1a139414681a71c95189639591be8c1b45343d48c8b227d049e14387c509520acc27b801f0a861f44329812714162a24592961d0f4e1c544da89bb1912399c5f18f150a9e1544a2a84510f220e2c59d913f08ea1832229cd6d28a910060d38624824f0a1c1598127067e0f2c6f08d371e2a0e2c77c9454824f0a1c38a8543003e194c15984f70952049c3e287ab24ae27244da838b0732319464489851962390c2f084530e9a20341c0827f08011836a02821518060c8c34f86e91d3626a49e941278f8a281c59687150e9e410c3d389b513763224733812689530acc3bd8453803e18ac5f944519912390c78a871519a61f1433f8db321f2299c70a8363a27e38a2159c01f084a18ac159878306c61832159c425050e18343e8801f0c560f3c40d874d02ca2f841c481e107163ef40fd8eaf0566378409f8639067e4d4c4e487c500e22b6a141cf1507160a0a143c54908a2114c143801f0c56382ca06881288a7007c3158453178a12a4212860d0a0b007c31588170be246ec28c940306f6370a229c4a9003e17c4212862b1c16114c0098dc31896174c5f78b8a8953007c31588170be206dca138bef1d5d114e70584250a09114600f881f0c821524143cb7516de1d3c3428a69144e2a945a187a718aa26d44dd89b3137e114c228898517c6212435b828709522c32143cb7516de1d3c34287a713762f8c35b8227003e18ac1e58bf30aa257cc1438af68c83109435f801f103e19043a6880d0ef6382457b935315be0d0c3d489bb1cce211438886390a9e154404887cd842a2022320c01f0c56150c5998b0d16ea29a49be881b1c120ed437b907716ce1e9c7a289b50686334c56f864119511bde00f862b10360ed49be85430a662b7c1a187a9137e21249c28af707161544a2a8499042a54d40e046bf884a007c40f8b750c560f2c5f9874d0ef638240b290c725760e24a518ac504fe0acc2e98c6b0c7241dc25689b5130a1bda32cc01f0c563ef415946418da61b6431fc63916ce353c590463d803e18ac8dd82fb102d109600f862b084a16fe1e88816899b34dc78a444d8efa204a212c549003e207c212844d15ea2bdc57984a18e2a5842226c01f0c5652dc17c83d1012e255a212c01f0c5652dc17c82f507a2207c04b8551172e3784143838b067e2bd43d589b503e73224836409d936a26ec8a68c8917c6305c89f403d87222c241b58b04806719045d0401f8a8600cc0f9801f017202743b8803d1f461bbc2a180b908c6109201ec01f0066150c05c809d007a0d240f982a39dd61bbc1e984c31e6e57b467d409d8a92150c00f80b9007a027436789910692511c0f982a30aa248543bd844d07a635dc75d82450c7a44c42ea8ffb1dde1a9c2088af7113e27346d19510889b1b3c53b8c01097d0a8e04e801f054610962a180b90d9e11340b48c030aa24fea151c543003e02e404e86cf0a9e15441c2409d8a92027401982a31741102e36b882e8547007c01e8543069202e420586d5054620346bb8dc5048a3aec223913101de2ba457b8a6b22262732205c01f013a02642a180b9054620342a78551012211b41228dfd1b890ebe0c68d3885ab102c23642a3813a00cc986409d813a1524151409d813a007c2a180b903e600cc67388130e9a32fc36a8d228547027400f8543017207cc40682a30daa29da151c543003e0d240f9809d101a00f405c80330a9e15445398095048a)) (q (ReplayFast.packedGroup 6 0x2a0c0a687a1062a1af419f8452884b007c31593c08803007c3158fe90c7a205c835801f0be246ecb0b942687f300f4200842508a21e9c4da8c8907f23582228c03d080221ec00f862b103e109423880c908a22b8a238c09b10f6007c315877705463cdca28871129461e9c482960a83830704af74425803e207c43d862b084a032457b845188a2070643d801f0eee130c04c8f3b28a21b8c2a886a529460702228c01f103e18ac43d895b2bed109643d87770136007c31586f7054510062a4801f0c5600f487a881f170a07c40648543050610042128451029a1e8418a8453067e0d0c22d937d07a61d346b4833488b73e7c4218cf488a7293c1c887c70dda1ea44da89bb136626fc64488d317c632344248d6119be18946a087110e4a114c22d934888a7430c60a8c73185e215c42d8d571886232442f83b923e505362288a4f003e18ac87a86ed0ca61fdc2298345068605349a48ae908e22ada0a6c3910f8e1e9c4da89b3191223646468d611a8219f4388814d152a29d48a28a7888a7114452783910f8e007c31590f50dda194c3fb87a9136a26cc4df8c89191a21246b08d4121861c44392854f08a6053422dcb3b05662ba20a6cc8919be31943e38cb10299114e6448cdf149e1f1c00980152692239c0a6c14d05a5114600f862b21ea150ca5c83d308a20d145738f8b156911462a187a9136a32246b087110e4a2cac1598ae6884b007c31590f503e20324541842508b62bc2212c9b519123584388872516c20acc5784401803e18ac40f8b8521ea07c40648b6f168638243d3937d137626cc5f18c8d084a007c9be874d07a6207c5348aa50d6e1004113822d26d2153c56f89ab15ee0d2c53d44258cfa2d9c9a682b315ed100600f937d0e9a0f4c0cb86530fee30bc35b928709a50ace2a785512be21aa20e2d1ab038a4532141d0f503e2194c57e89ff148229f45868aff160e21cc141819726fa1e9c3a689b5137626cc4df8c651912399c5f18c8d1092199c20091a905661e7c3d08625185e254c5dd8dd1125621b2200c34510dd0ace3d389bb17c6268c7338667137e21244d98c8d136a3194439819714fa29044ff91a905661e7461784e50e561f5449342b38f4e26cc64689b5191221cc0cb8a7d148227fc3fb8625170e355c3448869176e5804078886e85071e9c4d98c8d13762f8c53e8a4113fe1fdc1da881b0e9a1de4439819705061e7461786b705c23112141c7a71376399c33389b3191a26d464486251a82355c5dd88e110d224ac1e28087060a100443641f19dd60f44377414d90d2230c66288d311b21a1c3448bb71fea068481d814d2bfd071626e84df011906663699144824f39645824123a35614c201ec549007a2dcc1418123038a2de438a87c50a86382c5b6874f09ee2cc45508a651446007c3158b411ed6204c58581271ac20acc57a8317062a27344e785d529463ab46d18df31cce26247a688451dfa2b740cc834b042e301c6f88326838b382c00f862b0a0a2f12091c549007a2dcc00f881f16f21f1438a812316da1d3c0e28add061a21148e18ecd13362c2c1c58985172e09fc07d41c5807a288c550854316622dcc141801f103e2de45a0812316da049c3a787c50e2a13dc53281c5139a273c7568df313123d3477e80fb163e07c42128b0b062e2bd40cc834b01162d92212c03d14462a842a18b3116e60a0c00f881f16f22d040918b6d024e1f1438a874f038a273c4c480fb03e209fc4e68efd1d5a13dc1b0842516ca515411b95e0884b399c7c0843f0cce46e4aa98288838b00f400f881f16f22dcc38a82831ac22bd4585834b08a506667c089a31ef646e2093c74f0d0a1f1438a84f7003e194c7ec88cd204e25e44cd8987139a178c2f08f4d01f63c546b0913f072e51543cb8d5703ca230c6044123807a2dcc00f881f16f21f1438a8543050613dc5988aa114ca18ac329877b10360ed41e58b0b072235844e689c713a63ab461a8849024e048c56e830d07d60fbc57a833f0682071418b819916ca388ca2a41998e2a35844e78e67139a3ab471488f1033107161b8836f050a05ba091c77b1e7a14cc0914127807a007c40f8b7916e61c542a1862b05061dec40d83cb161635844e98849138e30d44e78e67139a3ab41c883b50f8a13dc5988aa114ca194c093875508a22b741868e2907d60fbc57a833f068205bc1b8831703322d9434f890518a6528a0ccd0f9084a36a429881c5173905be0cc816f2121114679e86d30245109638a8da91f86299a143ce670a4638a2141c03d084a414c019803d003e207c212862b05061e0c24b4283807a007c40f8b7916e61c541418b0b1ac2273c733842520a618ac24b874d20260f4c9a98af4850700f400f881f16f210948298b730506273c4c4862b079e059440d874d0cb22d94760827f0711049e4e78e67139a3ab44228add0da61b64091cb6521f22c7a01ec123003e18ac01e8127050e204c15985d51a6e0b42159c5130a32026400f862b2806581c33b41278a9200f4212812700661332093c03d084a049c0199348824f10941438543007a048c00f862b102e5084159833f0d79048e01e801f0c563daa01ec549003e150c14387d1084a18ac32987f7024e511c01e8b2f143e2a745848b3f1ace114409180c916d61e9c4da89bb136626fc6448e67191a21246a0862505a6) (q (ReplayFast.packedGroup 6 0xd2406e80d7124a0afc03d82510fe213cc3f946e3a39242d46ae449f812a024c048831284a320741d0835b22ca0d245a983a106b60c9406e832322ca0d2406b8925057e01ec0fc849f104620743718f6f135a260c6ae825105422e5494e84bb0e0e1d344f48383076a201a4f4ca0d1f1605aa492c3a11249260e1d0835b064a035c06e916506920c8c4f88983042a0874648849f185a10c427386a70d9e490c07e816b0706474c1da919f0e0d26b61ad83a122ca0d244118323064a035c371881d1ede03744ed89df191e39144d689f11f8a260c10a8c91093e30b421885d50d4e1b3c89d924301de15fc98149ad93b6368c1ad83a122ca0d2419280cb135a270e2ad8b26935b277473389db1d5a0e841ad832501ba45941a485d5169230b43888b95164e2d3487c8751162a211412b8ad28dc70d6c3718d9693570e84191832513d235740718925a5c6492a490c3a106b24c14a7183250546036c071873b228e05ac04b81b70542492a47ec34f0545061e1d087f10fe630cc6488741030e063410a952a91cf3e9420686c891632dc4249c01f169509ae2b385a5111e365c07f826b09261642416c3a70fe1133658c87131639116e77f8b2a838b2e14009c31320a6004c70487a7136631643e188431f3e0da44168a82808717843908e9e802f18945dd401386d22a0c00a80170026010c4218a2d038a5584266831320a6116cac38343135626cc62c8017002a004c72b8b93124a292c49088b11e7240f410f85f1074642020e2c0131086005400b8f9f06d22a0c6c1831320a6116cac38343135626fc42489b318b226ec73389b518ca23f44738a6f29ca304c4d68a731726184c5258f3913864d248d4861f108a3efc0e2927b213d29ce00a801700260da45418843008628b2537c013002a005c5378c13135929be189905308b6561c1a189ab136631644dd8e67136a31943e88017002a004c47e88e7084229cc3a68b9317ae292c42287270e5229ba539c36914e62a0a266c8431f3e0da4541831320a6116cac38343135626cc62c84cd0f9220b6416874d14e526ae18987ab20a520b66c1880086d33e7c4218d83002e004c00a892106d215249a4436988b6561c1899053155a4d6c1a187af1366316441683691e7120b600a801700262ab49ad8bc50f8626ac49085f10626414c22d958706861ebc4df88491376399c3ab882c978b0c4c8298aad26b6116cac3834318bd2efe45d876b0a0e1aea5d9c73521452ec636986c88fab1f5435f445b8496116a5d0c73b1db92e761d08e3097273e7c4218d83100d292e00b80150026185c52547d597921f525c5c54301712e169ad8aad803e335a534d2790bfe0b3c4f74a5780ea0a549554a4ba3f24d22512c8270f79271622792971855270e2cd8cca935313ac277867685d30ba415e82748bfb17f47724995966a17645be49879d72137a4b3c2451105223e1ad8e131f9606c4447495b8a5e49147f78919122621244ce93070ffa3f7a4abcb2716a2125c4a6d2991d4d11a65c18469047e1b4c0b4853325122fec75d92832bb5183e30787a6880f00240c986ad09de101ca44807a927f2a3400f8aa892773edc4ef46b3861a14bc02381d10cca25844b1888d1226399c6dd84830d6642a2497c7c32525249e7548b4c847b0e3c11e4905848a23fe6ea833491e3074455c48e19f4e123c92748a18a9e35dc1228fa49107279405f89c490f7153c2a88bfb04723e92439cb290f02156238dcb4916a21c6c5a6486f8f922d32436c6b5169521a6a71807a8fd71c9c6cf47d58fe61cf450847c581722d4a3cbc21d00f51e0e0fb8fa48def08fc61246ef894e12ac2878d290a790abe1fb8454849b303c3c98db9055e093483d46e38a964fec19144938926015235fc7f10fde0e8c508469f80124c6234dc6d70f751a1e06589e48cb3459c07087eb226a10d42ba464f8dae2fb2324c42119a631948088641ab2a1572264c48f099118f65438f2a8c5706f4282460d8aba2cd2252c45f085e1292305c07b19223b22282c649003e193a26fc4f30c15134e5b68bb916e5003e00f800e898b125c2ad44bf8f4e2de224bcef716a1110e2218b4488e3083411b827888a71b44353445196d22cd401e8d48889b02dc0bd8bb2884b220c6e5414781c60d6c2d892c5028d100649c8c651a12257c24291d90cc90f9641187f10fde0ace301913485470c9491e80e3059a01ea141c34916a507c6367816925d1070605c8b00829b007c58040afa24a1ab410e82151f1a139c03d408f89f21bca01ecb3512762da2019cb911661007e01e801f0c562084409874d0a8602e4705844d0692510c52b808f00665034a1080af099a37044398bbf0e2a1b2425f8a250daa35848e189cd15b62b5c5668ead21f100f600f862b007a05340f8877710f646ec4ad82830192070457a4283807a05340f8887b003e1ddc8dd862b01360a8ca2894a3120a2bd20f8c14d03e2007c315803d1026205c3bc95e883e3053400f881f05062c2c5bc803d0c56125c0f890f50a921d340649053032e2bd41f2934d05650f965a08b6d07221f1c5508a2316ca19f439283e5288a1f745ec8be3139a326435a88cd03d6562a1fcc18f2bf50a0e0a6803d098a22820a6c03d003e18ac1fc8e6d007a0fe42a48401170a109400f862b1d2203242a18e3f00660a0c40b94b9002a) (ReplayFast.packedGroup 6 0x51ec83c89b919f61c24263878700ee139c04b82fb02d63cd4b11406d8a9633ac39a8bb3247e01b46928e0f21013cf62a08f39015e1ecc79dca9f19d53ce679585411e6f1cd43538f21190e51ec03a90a09e57152c795823719d53cbe5dc8b4c9e571b749aa83531da6014c13d933d05da422c9448090984b08e461242f385e6423416a850c954728043b88e91037e1414551851b1b8d3c7e2a18b4a9e1b15045934f0b8fe2383c5d846bda8421af277fce5316953be61dd8b009de32b6c56693fd15a13bbe40a81bf10253ba698e8b4c924b0e848f283870182060c49240e78e2621144ce8cc7021e2bd45718aeb0fee039a773cae521f22b9a47dc289119223ec2674cdd803e2b4a468c7a719ba2342772c68911b207bc35c4edf960a2bec565895b16053b765658f6115b53b5e58e952923993b061db83b9071a4d0a423c8471d09080e00f82029d5f43d467594ce9d531d345e344df8fe6137c3f84c69875231a2738ce7116d10f9694d825100120f9249dc93b1ee539c600f8b48974f39c471f8ba703893a6e5748aeb0c2e007c57c44efa3c637fa203c4ef080d3a4e00f8aea9d0f014c164c3590436066413e82c91d0d3a2e7b28cea923b16941ad86dd0d9e03fc6cb89ad2926490c0fd95f919f62472743c21b23153a0600e9428891f44f42478e0c9cdb086c0cc8c910fd25232734c1bf0a09396e41183e51c2a0ea46484bb18fde3ecc3f8426584ca2ec271dc3b5194138b671d83a7075232447164e3b903e38525f8c0dd17e138b650889ee815f061c39a929b186600340c980ae9c2b1fc43f987411421382e06c80908c6f1d048854487890e4eaa31ac6350c6d38261ad85b721691a8628f8504872b52141a7858707ca0e5455386a10dcd1e5e3cb8322996b0d041868391077632d4631453d894a117c29e85131f45101e39a8c330fde064c03d82cb080e43026fecfdf1c5a395a6f8c6d726a913be39d87ef17de13bc5d94deb803a103c7c64dd58db6182a31bc6370389367e28d81bd0389360e1a58dd526a535fe1a893649adb00747d24d698d4e1aa489e89b91acb383428c870881ab047408f80b301a9351e0b486c91f4a51747d4426b803a00649fd86c10d5101761aa8fcb1b2e01741354d399046521228ec0191b8a485428e87848363208c3f741af836206bc19e4d358db20d4c3dd87bf1a6316cc4134cff8eb256143c8427784ee2b8427f8e28802f23b44e691591a82005a67ec80113b2322476b8b4899f71c2428c870c99eb1dcc79f4ced8e121c3c27484c699d715342a58090999706fc0e24cbf878e476a65ec09926b9329686287c4892326843708ce326a608fc93f81bb042e0f5470b82fb09221b2a126c72904990ace94d82b304a120b646a882c817f1b5c2d480b90b6e1b743d88359194a32f493f8267017e2c5265ec6d70dba16a43d88ca50172194c1ac87d10672099c9d98327226a032c301929b136e32f4228cb6916ee1c4c2284cbda94e283c5468b27197e2c5205fc5770dae02e432986dd00ea0d643e894732262307410b80ef037628441ea81072536026c05f8651064a4d2c8bc8523197a529c5078a8d164e32fe5a5820b169132f65b8803d2a8532961ac80950c6a18dc9158aac812b0f942db91ad102e4c943bb85131d72078c8bc80090c060252639c957169110063ab852f084219f492e87290e4e10042ac4c699d721fc2322c645038916261a78e23043631549218c9f0b12041a62ac34f2486025c0dd82492261314e367847504960154446830d111e0d3c55d80ab03fe15045534c4b853a0e1a1e0c76d078220024bbd33d012e25da622c5470a8a024421c90d882e705cc5bc4c1b84863d6c3634c17958e1d445604c13942219c494d87ef09da1d1a603c2cd0441301636992b894e713a49488a729803486450b4bfb94861f725f6c7730eea07125e7d5f912392f1636381690f092e4e2a88b858a9e0242541cf710ffd025646a874681272d246d98b4c8123024404a8093038929ce37f86c494df135c7144a4b968a283600f8b3693d3007c5a749ad869a3f2a4d5c3d107a644540e24983950e1c3a490c1c50c6a39b235fc6bf192218141d287f291fb324c6848dbb1e5e12023f3c7350fde1a9c2778cfc8f6b1e2c1f9449f8b3a2f52150c3d3038909463f986051e4901d61d08075069e030c19240e78a8600fa03ac983103a208c12883a100ea30b415083490f6a0d3c191832501ce527c75c838707060a746ae83b5093e152c89c8227047e2d2c7b78b531d4a2d223dac7b500ea30b43a0873507420a84128949f2a560d3c54f47b587421a961a78324854301d4616898307420a84648873f01c60a8c8f287b50d4a15d2150c7e700ea30b447e82a1130630b42a1892113561ecc64f42a193060af412883a10f6a1ec42d683230546014c0fc8d5d0e760a84178827a91fb0e849258387036e0d3c192854323ed1f9e03a8c2d074201e447e40759306207412883a10fce27a496680751cfa0afc6c84075875e07e415f849f135a064403a83250f66102435349ad81ce01ec1928a1909de1ecc353498387421fcc4d68983003e27a62fa803e935b0e843f887f309e6061c00c80751e4a01ec8a380c1258101d603a81911431260e1d087f10fe613cc0c392cd058639f403d83af032207e450c425187420d6c8b28323064a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c8734d79838619ca65ac73500d62d4261bc09b012e141487a4bd39d362bb2497cb5316962c544978b36976b1ffc7b99478970b01ac5a94aad986e10247e74a999d962452514cb5d03a22b12490c0d900d62baa31ec5470b1338fc1e989208aa308540fe45479042143640b88150ef218d20c6c5470a8a024206cc0d914be1ce439b834f292648dc7118c552486031c2c48091176a103c0c683d10c7a3aba0c6c29f155a1ddc38740d9a24a1cdc0c6923b176a0d3c6c8949301b1063639a806b0e6e0d3ca49818d246d036619280d90b1106365a88a5f069e1eec41387450f7e16dc0ff8ad316a62ae45808cb5162901be3ab8b4a80d701ac037850d02b201bc367801f0e6a01aca35406f82b23fd400f91250e6e152403785510a9e024410a8245031a48dc0fe834d0e061c04a9e92e9197a0cf2037c06b0a921cd400f8ff5048601bc5be8b7922da265670e8b6e80df01ac2a4801f0e6a3fd4121871100de1e9c4da8c890fb6150c470cd6129dd15ce4ca8b5e80df150c037450f96fa4c5c62e41598a86143c57a8ff515c6007c03586610e6a01ac00f81590ae6238451485490b7928a639a801f1a6a0562470c827187115ce2878159003e1cd40358ff50ae628a447094f69453007c57a8977904e4002470c50f15ea15cc0ac873500d63fd4367801f0a92519c57b8ae90486185c3308ae729de2bec0d590148ae7143c2b948419af23f822b9ca5b15e9143e00f873500d61c4457c8af715da2104573416982d225da0acc01f0e6a3fd40ac8af10a1e090c38883112335143e2b98b7c8a1b150c07c41598a8601ac7fa854900dd01ae2a18159003e005439a8ff50e2201ac2874303a1fa0c0c779406b8a92056400f80150e6a3fd4121912502da01ac5838b2d16de2dc459e93f514362a6452e89b51366322462c8c1f0a1901ae00f82430e222384527806a91c3007c58795fd16f901ae69b806b0ae71e9c4d98c59274901ae3ab816d0e221f7403589ff14fa2bf43d38625137626cc70e8e6718b21e443c98d93100101ae38887db0eae337c2b984d700d515ce3ab816d0e2234642b98f19217915ce5dd87a7137626cc7338c590f2243f43ff8a091001143e5bc8b7b161615cc5b6450da1fa189466f8d5505763aca0aec15d01210c4e6448d60855b382c1924243855a294c5864181841e53aa00ac0150dfe130c5c9801d0a920914974401597261cd400f81590e72528c7fa91250a92090c00a870f150e0c4c31485d303021b342878bd286270074974401597261dcc9a6801484870a6428641f1848600520acc551170a07c47fa912502b2150c05c86cf0ba20c4c3b9932d02d107c639c94a3224a150c2a480b90d9e3ffc2e984c30dfe23847398fa303e216cc0fb80150d56075c5144fff8c5a18a42e683138626090e97a850c83e3007412181f09ff73cd49ac8bfe9feb3fd4892815f17263cd414e93590e1e145ca124ff5a24a057c5c98f351896064c2e98ff3898650927f0c1c50ee629da7ecc5d52a913f560bb817f0cbd37ee07f835500aa37ec44794169fa315143038e7d0e7a535c1498cfb098d3e9e07085989f4316e466d4bc98c120e8c5e48e7d0fdd18263f986091e493c2e1d483249a070d5407f8d0319d5348e0df8d229bdb11946e28cea9aef07fc8904cab81c245d25e0c1cf0cc5296e2a184c891ab413c34e482f96ee2da45be94691b35088e1c285ad00a6165c36b8222905b16c41ae91c884470d4c11f91211a5635b416282228993193c05c412f8dae209c417403f8a8600fc5e084c9074e04ba3dbc3a70f6e1ec441644c98a8602e4327803f0be23e9a1d7c6cf0c6d08465898b3b16724e9c59f412f8a9e15441d78211012100fe2a1812f099215241aa80b9003e00fc2a785510122091419c833501fa32f42368d1b29f51e165af8fa115c113262a190ad01710ece8e694cc870b0d4c8e4412f8aa2150c05c801f007e1e143678385192241243fa86a9025e383a1c2c54301721e1436788d51bda15242a184c90f0a02e446a86cf2a7a0e141d981591a463aea1c2c54301721e1446a801d19561b3c1c2801f14b61472655c0b90d9e15244118021070923563678d768f0b150c05c84c9003e00fc5c08db510461e1475c87f5030a174c2a4854f14b602449fc8f0b21d11e1600f8543007e2e046da8823099243a42a180b90dae007c01f854911aa35dc65582390f0a4a3a7a9c0771d72560a5c0c5431fad14fe29f8f530132549246ac01f012e296ca9244e986b22e02264c01f0a8602e446a84c909d21fd401f8fd71c1d235627487ef0f66150c05c86d7036217b47d344e98a8602e400f84e909921b5c3678747059e1fcc41187b311aa3e9e2a1801f147700fc87444c994763e9c2644a3b8a321e14b12809714750eae0c782cb06420eaa7decfbd003e3f04a274fc395e61f2457c4fc18a860d227decee91f663e927dbc35d0d353ece03a8aea9f531b3c7c34fa59e9e2d427cfc59d166d3e5e4378b529ef7208c35f4f7586222b24a7a8aee825304a45634f598e5a0e5c8bf4f45955e3cfe1a08ac89e7b2b145ae8e8516413ce63bb8779038934966758d25101a3b9a785c239251d3b9ea10846b1b8d34966758ce92841261e6da89871e152ece7738aee89cf15245a3406d9e561cd479c86cf0a8202e479e8407103a33ac2a5854d00da) (ReplayFast.packedGroup 6 0x3ed436a8fcf8b66327c5714fb591fa2c0c3fb81b315fa2bec210868d0cfe2c2407a8ae30ab2368c4e68fcf161a0ace41182b291fb070447e864f159523f60d98afd1f6a2bec47e8b009f6b06cc57e80f503821084297855912723194684895f1fde27d45588d0315fd39a628b8e689e6706ac4af4ee99d0a10544b148b9861a3ba445c88b71926322462c88ef1d3e3f4465c927b22825192774c0470d9e318c6dd81ff044e1aa473987110e9a20fa0efc34f13ae20b42d88f9b01c23e9c8b3805502860b2c0a38e2701fa01ec0ef88232861365660c818c9a3b0d3c19a8c1d037649f260cc34f048a306267fc34f0a8206341178c19866a3074601c1bb020d087e2d68f9081eb03d40d98afc824f07dc10f40f5838227fc53e8a410aaa03d432985d70bb61764a778b01003e00fc58788fd15f614bc5fc8b05024e25cc6698e45133625ec1fd875d14b639ea4bdc61d12f50fee2978dd107f61e6c3af8c028897323429786171cbe15ec1f0866308961d7c0e58c0390be1faa5fcc6cf190d23f60e090ad023715547eb8ae281eb07045818ae301ea1b542d98c9e81eb03d42a48b0081eb03d452d8b0081eb2bec57f855503822c0c5718acb061a03d43678e091562011c1a084151272046c2ae80cb11fa318c13081ff044e300c79986aa91fb070456586cf1c122ac420a89cf11de0d04023830d13fe29f452088bf111a245c4ce8fef0902149c29584471f461d341a78587064a208c410838b108a2c3458783eb0aaf1cb48c0411b83822b8c5818acb0d9e3824558841513ba221c1a08047005e27fc53e8a410822155c35586a7023607fc38880ef01e6318c4468587193626744118821076a589c5868b0f23621d7c00b8b8c882b0d040238c9311fa3ed463140f595962bfc581802f13fe29f45208b05084210544118821161a2c3c2f185e11fd6393c2168bd91cce1b9434a96271776355c3af8b8d231a188475980f51b2925b61308481044e25b2216c9cf13ba55e47ff4415960a10840e08b0315c62b2c1868bf71562011c1a0841501de0d3c60e8227048a09844f29419117110565718c1915fe10845818bf71562011c1a08bf913fe29f4520842d02fa10544a28cff18c622e466986e522fa1a6267fcaff14fa2904891864a983317542f08b0d16024a6c01f4415808e324c6848c63082a3fbc295864a97f303c4066842d8aba10b408d4bf78b6e33e2485c8a11601241e30f8c188d3f169467f46098c121a7c94d41c18366070247cd13d1011164e2d887be8367150c580402f836600bc2c4c5891dd106ce5868243003e290a017c02f0a1a2c3a017cf7115c600bc0d98b04805f3dc42f888f903622c2c2c98ae32b0612f457e802f1cba104421084f50a722bea47cc8f91616208c07b8ae291f314345878735160a1cec5ca87110f3a164c57e802f15c644d45f88ab1068a37245fc8d3e805f00bc3ce8d1d2a2900be3e889ff14fa194c3ce87a7136a334c01795050d321a5415b91ca805f1e9c4dd8e67082210845718afb0baa1f444ff8a7d0ca64a6c40f8b0f1ee200bc0b68b95279900be8e585e90e520c2c4a7879b0f2623e401747cf8f3a55f22c9c5431ee1116628582db10bd049e57185d51602242c5868afb160a10842aa89ff14fa3fa409387110e4e1ca42a784410a7e194c41191cb2a0a2c2a093c90b161a2c047f485d515f62c142108695202207fc0938b0b10462c0c2a78592824f2c34580801f161e2bec582842113fe29f452087a72a0a345c4dd89b30196342462c8c8d0f9e049c22c45938aaa11047f4801f161e2bec58284210ca614fc5ca87e90652032c06e8d1715622c2c9d98ede8a7f560c2c98077097a14fa3e7c4cb0e4e44d45fb9010824f2bec58287290dca404456581ff024d116633e86810f3a355c8e58907231a398c8d080b3205a1162372c729040a4042093cb050cfa2c1c57d890b21ca1b9441881270f9e1c443f492ff20211f3e5588d17019a39742ea95050fa2092c4ff8a7d2b0601e4265901918221a54a83872903ca07ac41e8f8d236a12f47b887cea0332ac41a287d113fe29f4520918d1296355c3f5830b271217a2093c4110842049a80bc5a10daa327a10cc219142115a62b49015842a0632809c7ab136a32242f0808d09ba3a7a800cd410086355c8c0876710013ffe7e88bbd1d670efc7594fd18ebe553a7e7ca531fd61f6a797c61d201a197a2c4c01f289d143640f85890a193c6631a88169de705345874dfba2ae109a23bc4770ab108be122818c807300e4117424d80ca093267ec7c319f933fe6818dfa91c31f444704491a6461242262c555098929ae3e88a6a955b0634556444d8cfa33fa012c0250899183e2ec860e9d5f19fca7343c18f960f02450c549114121ee2a4887a86ff05841bf4d9382d63f42034c01f00d117b62a185ec935f1dc4383471faa7e00fa0b5d6131725036e00f871e8123036c048415b82b602420aac155012105860b080908207040c04840d781ae02420b3c1670121030e06180908183030404840c7818e0242058c0b10121006e00d816a803300640b541078032041a359c3412305168e1a086b28a9b0e4458044618a821534675854b1b260ce419b9107046e4feca1093811d2646dc23080551d5e26bc447446188c2168c2c84ecb97c63cba757cf5d1805364e675854101fe)) (q (ReplayFast.packedGroup 6 0x3bbc8b881c50a362ea41e586430dce371c0c6890b903a025401f85bd19b6261a417c4190c8b00fc5a944198832007c41787511a3e1b3c20c801f179a18e432286d71f7a2dd458e8adb16ee1d7c3ae8cab16b2150c5e88349084203d44858ac103b62cfc5d685e10bc6359c83e88d50c420814789490b869203d458e801f16ee2b6c54e8a1f14c23ef4a9782bb88423a9c2f085e305762734756890b0dca355a15dc2d319be217c48582bb0c425002655c419003e347c3678bcd16ea191458e86531956150c9f24cab9f7a3a9c2a18b2e8833106404a8b4d0ea22d4a20cc41915d52a6654c8e428833347c36786450dae2d1c06acad30c723ef45a8805519563bdc2ef85dd0bb2051c5468a0f162a2d2455c852f1c520d040e88047133a266c4d28ead1d46322442484191f260352655c30d19562ae44238b1499570c3402a81471b32273c73389151629051e1ad85b1028e32aa68fd4a719fa007c67c4cfd9c922dc267ccb4b19531d3c5a646458daa529c654864516ed32a636a94a70e9e22c2417ce4916e21b3c5e686d50dae2df47de8bcf08a20d54a3e8ca90cbe3e9c1c581ff105d32a65bb867f16462cd487c8cd117b20e2c4e7943e979f2c8c5bb8541166a43e45ec8bcb96a6273c5c4c349291d11465bb8bcd0cfe39245b88b8915f211441a78c190d0d2e267248b7119fe51f2551cb891d3d290698b8b6e945f208c3ea4a0d8d9e1a9a273ca2f09ce25845064a2f93a2391450644e78b422c5456984e70a5e169455c804712261214208888d0b3a1f442cb8c73253226043ed87110d5a07fc6314a0d89ce26042d285a115723a1458a44e78b3a139a4c0c59d0b2e152477b497186a6209c34d49418fa2007c2118aa914561e9c4da8db318ca0ad48d388de923b1f243a88d1e8cf31b64695463f8db232a231ec41513b904b60968b7483b71504873859d19f2208c04a863f1ef2076c02a863d0cf20d6c07f8c9b1b2e32f45e746799c1202e42ce8f790ace33e4411835b012a03fc64d83c91b2e384c48e9243076a00640fd81c3070e0e2c33c8b7d16de3c445ba4679a7723eec4f08ad310920c341f7463f9a0618fc1a490e70b3a33e404a8b530cf22d241a48821996e2d2a31fc0951a0602e45a980f51a0616748738cf9017218fc33c47c18f8233aa33cc82316a118fe1dd839100de33f231ec0950a924a622a3c7bd069e439a1e6d12b1e990e563ad8bca86270beca4340959042025466d8e9284cf205440983cd0c6902ae4f291b701864ccc9204095812a099c41083d107a618d467381c4812b167400f8b370a8e099c2d485b3104218f41e8863501560c4c72083530f7602546da85d524a234ca189c821015616a400f839515d502ae13383d107a60714410863d0a8e0ed42ce85a90b6616dc329831301ea007c31f8b21158a157c56f8981061a2bdc4608e3d015518fe31f8c8907223c545a6463f91d625044cd83910c7e2afc56c83411f9918fe5758587069e1b9c54f924301de16042278acd163a1c54a90431389ee03d400f8e41136e18e4189894112f219e42af95cf092635844e68ead1a5d0c4e31c89b701ea334c189863f166519e600f8911128225e45a587f7003e2c5487989b7089e16040d395a70cf24a1a203c0af080d2546210844f1ca611f43c486948a8f0f2c1334493a2862cba133c01f15d6124c4a886b10a8e16a42db8821003e44c42c3834f1936089c077927f04ce07dc12482f91032184c2bf8ecb1289124e249882112bb4b9c78c49518b3a28324a1c7251ac123f607a87f715ee2bbc392866111fa3582485cead1b461a542ae80cd231923f632980f515d22b2453c8a3d0f96271c4e98c59186a212487e83111eea0eec1868eb30eba0fac1f7885f171a3cfc0b78d0b112e23141b8837303a6018484248bb8dae32a245cc3bf1e3919e635c82e30d69197e1a691648c8b007c5a646438c861912319c24519d518be6e38cea8aaf18bc31981c4893f198407a41118c420442156c2ad036a0062156c0c5036a006a11ac65d0cbe136451741c18eb21e244b88234836722ec3b591d682d31b4c007411b8c2619e207ac1c101ea42b40d98afd02362c02010c823004105364138f9081eb03d40e08afb029a05a46818ab10aae16741c28acb055a1b3c24f8c9f161a10544e78950855b2bec58281b315fa10840b485570b3a00bc15680f51a762c344118cdb15c5155e0e0864f03662bf457d8557160a10840a68b0f038205a46818edf1561155e0e086cf121505a60a68b0f15f606cc57e80f503822bfc0b48b030c2e37dc4b0895d1b46323c62c85590af637fc210844716122c147d18bf90e9a3674586416983662bf457d82ad01ea05a4a428557160a10844a181ff251a2b8a2abc02f02d223f45868e5b15c505a601781b315fa2bec07a81c110462c347538b050d9e42ac55880530aae0d4c11f81691951155e0a68b0f15fe06cc57e8afb01ea07047538b050d9e37bc7598e4f13fe29f45208acb082a0d0449c89cf117230f42ab87da91fb06cc57e8afb01ea07047538b050d9e161c57143afa53e2a8a156cef316020ab447e8b0503821b3c45042ad838223f45828fb51f9e2b8c18086cf075e0d3c95c8dd51c46014403b83a90a7a0ab27e7c8fd160a3ed40e086cf0fee51ac5714fb591fa2c140e086cf1f9d23f60e088fd1606) (ReplayFast.packedGroup 6 0x1b6c08586a9042a2eb2085c015170a042a141c3c90389005620b8015218a0a0ca3344178402329480b8201194a26841a789d70155080620b8ac7002a2c8c5708201218a1eca100caf9082e2b1c00a82011182242c05587c492172c8c5708b5f0c922da2460caf900ea15a40858bf90f89192684392448883242c5294417a18a1f1400a8b5f16464314297810b06aa2b8420b8b7d122223042ea8b5306921924388854f0882247a324cb69166a38a44cd864915f1247e29f946692231b3c79b48c1a18a2b8400a8b5f16460d5459a8b69007a15645a989391cce34247ef8e630e9a111c57c8dc713ca153c06b441796be2c8c2978b350fa217644138d4516d200f43928a8f123d080610085411669080610080150aaa1a7a100c541002a2b84563834116be074459a8b23008e2aa45158a6d021614bc3d9806d16d200f49228fef122224644898cd318ca222c4608849133a1b94802811d023e3fdc6dd8c63260e3f7c05982e10402142c20b47b3861a2d7c5be85730b46211c5b8872516d214863678ee8823b07441a0811c87f3351c1228aac802b2be45d6852102160fe45b4840714d6005410a86a90d5a1ecc99783230ad61ab400e90c128f648fca184bad97262d4a00ac10b07f22da4490801516a52a764048b5292db0ed4ac8825a8c8b19145a24521a18a148209fc545031a0a745258cfb027d226e44d81d28a430fe45b487c50d9e1482203c8231a4e101a1fcc10b07f22df441183e515f10fe6392868d175a2ebc4b68b5301720fe457c80ab869e306405543f98d1a1f445358ae10e4a2a745d68baf021600f407a839123862be446a874d03fe36441fc859892db29ac0ed859d14d600f407a8b2315c22b1c57c8047061a35848e18341193e27343a686e7111a244c4b64baf8b522eb4535868d15f2327c37381df19fd2eb6862828297570a740c64a9d8fa22a725d4c1b700312e260c6829d178e312a535ca6b19492a765298fc1253129ae2d986d5193e2be2525c7090e1a1464263413f827e26aa50ac3bb1cae27848018ac893570e041e483c70389251e04d80970ca1242e1a49298913f1b6c58a46458a922d4a085c0d516ee042c4e78e67105e2b843228b7d10e71c5442244519a262d7a20cc3591e8d0a1e80a86aa8217042c86d425d81e603c45c7410b92161f442aa8b8916a5035612e8095002e1b2c3e880d5021610643a68af92156327c56385a90b662c8c45d8ae108a210545e5425d81aa005c525825d02161b2c3e882871a6a0a1c12e810b083215f64d58946850f005c34386cb0fa2005c20c8287003e209c290c58715f10a1e00b8b530d961f4412e810b08321d3485680510afa0f2c1e883d3038a4b7423192cb0c720cb44eb87bb14d62ebc40789cf050e14822bec10b04ba1d3420c86cb1036184c3a68fbd0d8a1b1c8198a77088e117c6cf8245032e02c464d92f90622063477b889f169a27344e889d30eaa1d4c6478e4510922bb42be8f8f1f8e2182365c10b002e10643a68873142a1b2c5a84a9993564d4a50ac01712172d4c439c01f007e2df212ec873021610643a686cb0e9a1064085890b117621cc00f8497142a2d745ac8b1716522b5438a8e431b0e0c344e689cf08221e044468e671c521aac363847b03fe097250acb15169a125c569830d16a227d638a8a98921721cc00f8b1510e6007c5a3841910e622dc00f890b15711b2e5d58ba9103a0f440df87bb038a0cb428d86ca92171d3408588bb003e2b4c297810b08321d3402383410d331b1434c86c690e7005c20c947d10e6161a34cc447044e1a6245bc3550b2521ce3228826905f296c5a9468799ba2b8206ac10b08321d347de8687105e22dc00f80950a82125c67586c7216208e40fb90e71ade18e406a887318ca368c4af89cd0fb63cf245bc5410832042c3a68ce50832042c3a688b71ade1b1c0fb8cea916f005c4178bcf179920be20c810b0e9a20bc40e8bab175233a4691482f802e191234cc483187636ea343cd030217005c67e801f1696005c67e801f1951005e3fb84190d0e005c0858bd10b621ee445b882682171d444178b3f002e1a643fb8419021651f245bc017083242aa417c0171a06529a34cc555002e1d443438b750fee10647de85b90b6e31ec55995d30a5e3a9c4fa8f332015005e3a8801715b6296c3db40178832529c3a8869916b240fc4178bd10fee305c3438b75153a287c530875d0ebe1ac47de830d0682327c2d9859d18f62cfc023890b0112005c45983b50ffa3f2464d88b701de363a485ceb3184e45da00bc30d01122e344598017111a3f22417c5430f6d1a6632986870fee1064413858728f91a1e01f87b68c83334c63286410d31106620c803f169a1d4434347b78ea22d32343c74d105e106440e8eef1756025401f9171038a146c3db8f8906aa3e6c48586d70d9e371c3438987969a2c545698b49142a2c9a343cb5916aa2ca43c087130cfe35243438aec9217106401f8cf88f6f106440e87b71c82493436b874d17520f2c5d5881d22e2190c485803f19523c7a3dbc4190e9a1edc4c38bad1eae1b3c5774bad975620747779171038a146c321809519b616f42b486e71b8e06324c3c6d50db62d843a78b628f6f10643a68bab103a45c43218eef0d1a261c36a8f57069e336c2d687b7154e088470f81071839261e3468bab103a))) (q (q (ReplayFast.packedGroup 6 0x23bc73382b284c305ac550802b04c20ace06a90bc84c3098453880cb0142028c4ce8ea31b6d0986015816b15420164040805b00fe015c03e8f13014a029c1ad89cb01c22a0454280d50f32267475690f9152a1b3c91c416b868605ac06580a101461e9c4de89bf199a212408f8a711ec60e2c861416b82d629c41a3890b065105ae1a187ab137e2124861838b069a0caa015c16b05662a841a1802b152a029405382610f5207fc4dd86a91cce3b0a015c2b3154200ac55280a5014e043c4dd8e6722210ace0158aa5014a020403f807d00b6015c053805907d23c3c392879b133632244a182b314f90fa653c87cd15190ace7e08a8c84c31ea4623902083ab1f9c40e81d50a7a150c074891083ab1cd43538f2100ea356c247402b82d60754550802b067e0d043df8a710b722284546402b83aa2a8405280a314f201d453e802b07e20eec49f402b82d6029405088ed11de2234733802a83ab05ac05280a106861ea44dd8e67192600ae85e802b04c105ae12583e907ea0754550816b10460acca428f4483ab0d0c1f4416b87ea0fa419f86d514f201d4546854f0bda150c0b58fe903aa14fc5ca87e917e10fd61f4805900b601f403f808100ae20bc78780a5154a0fd4548834315421b545408725122a266c6448a8d127e22f482343f5954a0fa43c2805900b601f403f808100ae20bc78783e9014a029c36a87250f3626744cd891319121b8c1fa8a788dc72a042d495b287eb025400a87c30fba0e2c19f83411ac229c453e8d9117e23f043718dae87d329e41fa8aa10daa2a0402c805b00fa01fc0408057105e3c3c05280a1014e0fa41138261117e324c44689171c8a23bc4ce904508422a144559111154922ae05280a30c12207441183f1217a540c3fe801487d30fd455086d51502028405383e9117e223448b899d0906111c45543e987ea2a8436a8a81204207fc1f44837904609421f4c0a50142028c0538d9122620d3c60e838b076a06ec25484470906246442483e887eb016402d807d00fe020402b882f1e1e1ea44dd8c9314f240840ff890b065220dc1fa490b87161ea466190c287eb029c1fa48378196028405187110d261eb44da89bd18ca333408f8a7101c21c945428aa5106e1582455ca2d217920be36786d1150220bc55080a50142029c3d689bb1cce324c6849021090a07fc2088ec30d5920be367878586862a82254c6cd26ae0ce2250c793095212820a0c8230f7500564178014827b04f40a085b500a91bee5328a23171d0a461488d228b973124ad345739376342482244f3803e294224acd9714423f2a228c5450121080e01681c4838335ac67541698f4e313c3cd410196f6080c0b48b23038204045b4849508a210e49fb445196d22df42288b7a892b2c8c5b48b7d16f61044228c7a7136a32245a984950fb62d4c9da845100d61a9a080c20303822df45bd87a7136a31946448b53092a10943f281ff15f20e2c2a18b350202156a0e0c16904062df43928b690e222c8c5bd81c116a61e9c4da8c6508a21a9c20893e088a31b4400741c196fa1c945b4871121be33cc0078b5282d3080c5bd845116d205a43888af9153a2df439687150e562d7c3d389bd1c8a26ec6498e670a5e2aa45158a6d03fe086c5708343061a3f7c12d82e316a6150c2b98e030cca07040cf850b10fd12562a1857282d32be42288b6916f61e9c4dd8e6708ea1e145a98169204a11445b48b7b16be1e9c4dd8e6708ea1e1410d8b5302d2245417f8053069609f2228cb5f16f6080c3d38b7d16a611d4346852f1376399c392845127222454182830b092a150c01e44958e4a1e9c4dd8d09136a334c6c2847d0d2a3e0434e85090d061dbc10388ab132d080e1018b5285531a0c13bc3151195080e57c84f3161e20a45bd8b5f155228ac53682031fd2150c5b4858916ee2cd43d389b519a6513413b82a906d50b9e2948753200d0aa620d87a71376399c4da898518ca1c4c33f8dcb062a0c5c2ad800b0bb6248c8b782a90e321bec3a991b884ef106c4df88491376399c389867f1b9607fc5548a2b14da032c1b58315062e0ca41938d8107160cfc1a5849505ce09dcade42e7937e2124663830523da0edc3aa828505cd13ce41484f316ee172c5a944f390522dec2798b69134e2d4a279c6ed0d1a2be41d08c690fe21fcc279807b059a4374161923d124a492c1c3833f0a860ed43d491ff293e26fc485835710921252485c3610716250459a85f50fe505eea09912682ef05dc0bd811e9183395c5f48c628f670074525415982b21b543d9471faade1db41de92468b8f1cbc55194a482b303a400a80b902b1084e65b8b5082b32d240a6c82116a1042e94c8349048503a618088c11e8a042c074814d06922baa0a6c015002e03d438f8af681d32304180810b0db6242c05c834902b20eb4404845301d22e4c4dc8213227a10dc6e2870900f617442e384890eea06540a681d71fc1242e57588c182161b6c3d947cd80d61f345c947c59d422b423d9c5871a62327a38fc391142908064ed89dd1be6399c3b28b9f1779042e085820115d514f6790873513721a9c6b2870c882f1b6c63c420182161c7c51d410b8db618dc6ea83a91b221b6c31b8dd500ee3f1402882150216396c29e8c9f069e315492185a124f9042e36d8637042a37541d48e0b0d49005657c8201002a) (ReplayFast.packedGroup 6 0x1cca47cc06b11f12a5e73f8fde952b1c443868638952308348f84a8d86ae4e3a544c3cb1e862f82540c0e115012a16070834d15034cbc0c64a7d8c7620f253cc7730e1d29d659d8ad11ae22cfa2b7cab70ade2c4a2dfc5050b7e0712538c5751cfa54040c6414381c20d5c2d7804f258e050a536c8f5107929ae0c6854114cb091447347e381c21f8a2b8c21b24620d6472c8571064d0a861e882a094c34c040c64a45905e441216bca1507e501ce0398ad685572bac9258b00800b0014129c6850f921d5ca2d87ff13b627646f989850d6a140477e40059a1a36fc88782d7148a06a441c8c430f2a248c41e87c90eae3bf407d8005139a273c6f98cc71cce16543d4879303da094c11840059e0e1f6c0bf82ab09a2172c00284ae948b1f24a0a42d78d0a1f243ab82d713ba473487d82df148a386a16bc7571cce2f8c3c982d70b29293606a8a4c94bb1d3429994a6836f06dc0c2837b04bd296626d8a5294ab0ad4529c17f0bc9294652387da949f2dec5b4939716e129363a88b72806b0ce419b8227006929263ad89348e431c8c390857c93d327a4a544a4597ca266a51ec835107128ee7d980f494732d2c1468b14806b0ed401a42b78842304434a82b713f1082e507820b16911286417857c806b37d48c7400f806a003c25046fb801e1bea100c035001e080212ec035001e097251ac035001e464a11ac035001e08d215dc00f006a0aea1cac035001e0e52216c035001e10b21fdc035001e0fea225c00f006a112a22cc00f006a1162516c035001e4002126c00f049908f6007823c942b00d476047eb801e1faa012c035001e009243fc00f006a21fa504c035001e45ba0b7c035001e05ba4fcc00f20f518ee01a863a934f00d40079286849f00d412744e5806a1392169c00f05a5149600780350a49218600788608073003c01c498b801e00d44c54997806a003c6e8420b801e082a4a0c035272924fe00780352b01247e00791ca8c47003c01a8622921f00d400791809217003c01a95768ecf00d4007876690cb00d4007886491bf003c46f48e1806a487a325c035001e192a45dc035141122ae0078a969107003c8774881801e35f2436c00f225d218e0078fe490bf00d481745e5801e179242dc0352175216601a800f20ad20ee01a883a801700d40054857806a360241ac0351069210601a8bb6907b00d40078b8c907300d40078862905f003c01a885e8f2b00d400788388f0b00d40078858811300d400780888ec3003c41e46e3801e216a033c00f00cd1abe00788568b97003c5dd457d801e355a2b9cad9196e2b5a29fc51f0ca114f647087da87a70ce46018334820f307489883d3020d13ce387851719d9123e36c884088ff1574593437794861f7a0b8c0f710dd04be1b7837702e2068201dc3b51d2900de1d09278806b00d45328573149d00d62b98035191a3e5201ac53d14ba00ec52286d5006a16cc23f4035910214f452e803b148a1b5401a803714aa28f44d0834f146a047451c857d025e01d4248447f993e28f2238c6cf215500ee2388573149a00d401d8a4908fe123c52c447f8a7a29742e58a350d9e11fc8558a5488ff14f452e85cb146a15cc7d48a4d006a00dc01d86530a5e14fc23f8411141a13cc536882709de1cd4530453f806e243c646902d0a7d172e23a810900a615cc526853d14ba172c52c86cf147a0b2451c8415128a43ca2e5c573149a292401a803b091f108424784808b730d443e0453d8a7a40e22b9c54914a114fe2798a6c8a7b14f4528400d84360034357453d8a7a299401b803b07bd14f63588b8a891f243c64690f288e3150c528442b869e02ac441924285e732f41ea82fb05e5103611f8d8287eb1d846ef83fd18150cae5218b5082c31e744364157853a0a540b08157097601ea16ac09913550ace36295ef05aa27e2053cdf7162902963b888ba814717847be402b801e008c01a8bbc801f2a342a1802b001e0acc550402b805629d4007864f154102860778c7c81031d3c8a6407f81c6526202bc15b00f5003e53c802b14ea0d2c03f800f1522015c04080a50146029c4de89bf1c8a212433183f1076a26b45448617127d020602b87aa80ff29c40158a750696015c05080a30f5a26f4666811f01960c9402b890a80b30d2c0454057927e015c54880a3014e01641958a8880fb1f244014059805629d41a28a71067e1f0202bc057068a29c202bc33f14f2003e0158a750f821e9402d805700b216d403e86d9001e2a3203ec04f08e2035c204840d094d01660158a7508562a5402c92b880b720cc106818c80b300ac53a86d30b961e9a02bc02b14ea1f04544808100fe01f402d805700b24bf4787842b07ea1662215ca8515021e9c210857287eb085c10685b5009e3cc40a1807b01de52bc29c842b0946111c1ef432b8c2e3804331402b86562a841a1893f00fa01fc02c808100ae016c0158d5506562a843ab914b21790fa602a8146865700ac5c58a8c856702e454642619b2244c40fb824901360bc44d5416b869e48e2015c02b154205ac0ff832a80570164040805b00fe015c03e802b1e260acc787816b03fe029405380d50e261e544ce8ead24de098455242b3856605aa195c7a71376324c1a19020856729e410a8b93151905ae0b58a7884c300fc546416b805605ac5508261064e0ca419f838b2186)) (q (ReplayFast.packedGroup 6 0x429a06cc06d002a02545a38aeb017a2c545938291103a125c36d8b5101b2047463281ab098a156419580cb08221a9c192839f2249047606c80bd162a01b400a8095168e2bac7e28ab90522207424b83f915a62d44475895f1f8e4c1c6ed838b07220ed430980f51dd6098206cc0bd162a1b6c0368015012a2d1c5938291103a0fe45698b511f7a2d3406a81ab0e2a2f9a05ecaeb14be01b400a80d9169602545a38aeb017a2a0455c81d115a6011c1a08541166e298c48c888b031a047c0658aa881b301b400a8095168e2bac05e8a81157211d402982910a5e1b3c1648ad3008e0d0420a8699110e20344f5811c817b11d4575829100da005404a8b47103a125c09b8ad3017a2ae42d18521169502f6148806d002a20745758475026e2b4c1868b51012a125c5a389f5169a0d6c06c86cf124205bca3d86ad1fe208548ea822d0e12025405e8de1186e0a7a116c80d226105be148806d002a20745758475026e2b4c1868b51012a125c5a389f5169a0364367892127461c1c40687771f16071206cc29100da005440e8aeb08ea04dc569830d16a2025424b8b4713ea2d345938567166e0364353841128f615644d789392a262d2a06cc35b01b21ce439b8a730ee239cc4f88982826f086c20c82eb00a604dc418413f8e9a46ca05ec3010b4a278c2a0869e80db105c1fc8ad300da2d443fb92990522283c1868827027e11c45a580bd067e1d145758b1503b62a0459b8b27079a3d645a68e4f1ca22484310816f10020ed419a8e4d23a905be22789db13b2368c6f98c89187a54cc35d857d045a20ba09fc29100da1fdc41384170eae151a05ec29100da1fdc4138417027e37cc2388b4b06020d5458a81db166e113c35d82271cea01b45a883f915a60c3414887f7104e11c45a5813f1be6105c94c8301162a076c59b89531eb2113c35d822d044e1e844d190e30ca60424507880113ba278473388490f3221141f583f1235e13642938aeb071605bc2be8c1d0d4a210407780cb017911c62388416827f0a4403687f7104e0fe4569830d082e2d444ce89cd13b61e6442290bf1c3613645a6813f0a8f11c45a5413f882e01b45a887f72532283c3588e571002235c07a890f164e2a0409f441787f22b4c0368b510fee4a645078ab906820c342a38b4b0eae105c7e888010ffe19ac649888d11de26748a088450f3242fc39586e38b9622ea335cab907f22b4c3fb80510a8e19ac58a804716961d5c0369299082e20041da83411b76089c4cf466b81d21b6c2d685411549105e03683f915a62ae41a084170a8e2d2c3ab830d16a2283c4ed89dd13c222346f98e671092438c42290bf22821cac37188a90d1a2bac104834f18c61d1458a45478fee01b494c84170a8e2c9c5a886cf07f22b4c55c80e9162a10544e78625008e0d04443900513ba2514507866b0e223c1c5758397193e15f42ce8b371d66473c7e8882e8cd71fdc03692990a8e2c9c5a886cf07f22b4c55c80e9162a10544e7862513ba283c50686a9082207fc63188bf111a245c4ce90931fde111c2938fa30e9a200485f890e8a8f105c2d490b5069e2baa20bc06d0fee209c14844078a822cda09fc921027d0fe652f8aea85d7086c36e835904f209f41758da71b2101b61488823168e2bac03a8f711df201b459b8c9d13b637cc1fc86dd06b2086c2038f290cd5101e36e821b1e422d341ac8b3705222c547a68b4b1cda3a1a1fcc29115d601d477c8823168e3dc40368b37193a278442480f515a64c1c55c8fc507d22c542038dfc80db2bac03a80f50522208c3fb8f2b15a60fe458a841701aa101c540806c882f37f45a3440781aa1d5c4888b4a87f33cac2a080e885230a4400a87a51c82105c5a88baf176e2c543b28b3707f234e47d48f6f1f610fe614887651c822edc2038b4b0d9e161c1fc4407852200543b28b371c822b4c20b8b51176e2c5422787570a8e03d477c8dfd1bbe2d1c2038b4c8ecb3904148841716a22edc58a8ad3002a3f8c0368ab901aa439c1a780751a8a320455380f503fe23022a3cab91c820a4420b8b51176e2c545698f7b25ae2d1c2ea85a2882f3904148841709ce151a20bce4105222edc575834f19b635144978b4717ee16a454f8c55248649f40634291852203544298095168e205c1da8bbb177a2ae43b28417162a39045698a97260d1d9659b8bbb16962ef455c8291169a1a144298817076a03547de8095168e283c7208f6b15a603d4983889f11da18646f98e110eca438c8788880977b0a445a68b4b01aa02545a394d520122b4c58a8fdf133a37cc7f18f4d166d2eee4298a01902e339c150485394021b3c4294a018c26227a4cfd13115d5227e7208ad3052202545a380d5113e105c7f18b15157214bc7ef81d1133d227e7208ad3061a2d2c04a8b470522035459b8d43162a1b6c429c58715d50a4604a8b4705222d2c4908e41174e38fc5698b371776184c50086a110221d340de81b91936214c1868d691a86227a5ddcf6b17590a4636782911d21280640a8e690e0d0a461488a00976f30c40744baf969e3ef407b8aea975b38fc4098aa1102d2e3e71b828c971b216c7144b8587960caa282c6311035025e04d80970a092ab696988388f071e0c3544aa195421ddc1504aa9869e4cba552c43922b92a061ad8a809547246c2be4aa1a33a0f5254ec6e3131a) (q (ReplayFast.packedGroup 6 0x275c3248b14806b194c01a805d16a200e457580a589ce526a02ec0350ca60054575807500ba01d407a8ab900722b4c0368b4907764c1c4748c59014a2c5480b89ed16950296210895a806b01b45a485550ca600547b78035162a10840529103169a2bac0368b49166e27145a5803915a601d41a780ab1c9a03d44f28dfd01ba030c3a68b95014f103c38340a580da15543298c72806b194c7b78b37002a01b45a480a51696084c5a5875700da2d245758075069e3dc45da9211006902968568555007201b40558aea8073193c05387d1014a2c9c0368b4b01e600e4329809517aa16cc2ce8015017e2c5201ccb4b014e2d1c05e8b151292029c00a8757007225ac62c8e57147500e605380150eae2d1c0528b27162a00e42ed806d169219f45078aeb06b201d476980f51df23dc47b78e571d4a2fd44ec89dd062a0c5c7338641049a282205ec0a7014a2c9c01c85d70bb601b45a48b4b0cfa092c507852f017903ce053806d16922d2c33e80a5164e00e41258a0f0dc22c540798b470a5e176c2eb80bd817a207400a875724ba1ca44c58ead1be6304400181e7056d03ce5a580f3014e208ca2f40f38dc22c5405387d1014a2c9c03687b1017a2d1c04a859d002a02fe59b8757041502f6053806d1692029459380390baa3abc5a6929b15d5029e5a8806d16921c940528039092e025405e8b4b0882005459385e30bc2283c57580a7246226042d98b37162a014c727842d17b235dc80840bd814a00e424b8095002a2d440368cb7169102960368b49017a2ae4715882d169602945a380951046084c00a40a5817a2ae44168b4b06ba02940368b49017e00544e28406817f02f455c806d169220b45a5867d06ba0294715881d16a21c9405f8b99080d02fe05e8ab900da2d24715881d16a21c9401c85df0bba0d74052852f105a2d2c1258a0f0eb61d6405f8541166e113c0798619105e265c42689150092058a079c52f089e198c18c8483039601244288838817f01b45a48725141e25844b18c8f1cce24544cb85412aca2cda05ec0390baa02fc0798e25162a041c5a58aeb06b2320459b852f017a00540a0814d0e9a204c30981d1171d05360368e35169105060368b490e221c943f78b50820f03cc084806d0816088a079c10915d60d64737805301e61b5c9a98d2b05da3d52079caeb01e613a40c640f3969602fc57581091cde150459b80f316a224bc2a28091046e041a079c81d002a02f605f806d1692271405e40bf80da2d245a380950b52005405f882316a232dc1c28b4a81b33f4451a40bf8b52517a01cc03915d502f69918b14814b1e9458a897d1da100e601c8b270a8202fc1ac8039164e01b45a480a5012a16a441180bd0029029659b80bf00722c9c7378b15168e14bc0528b5100ea207407a80151ede24ea052c06d16921c943e88039164e03645a5882d15722d1c7378b15017e283c0e888270a4a0294644892681b300e45938e6f162a2d1c29780bf06b201b45a48a0f0cfa113c4e28015103a2d44392884b1bae18641ca80d90f7e03cc55c814701c209cc41840f38e4a074442385250616334c6449227238a0e642e540d980da2d2405f8039164e39bc58a89c5002a20745a8872506b2283c2d887b11572014c0e888470a4a0bfc6698dcf04f902fe01c8b271cde2c541ac806d1692320434d87bd166e2d2c2d4867d168e02fc5a88609169a03543898b98817f01b45a48b47138a0054227867d0e4a212c6e68b98807303645a880bf168e00e455c806d16921c940798b4b21920502079c039157203cc0a0c257162903ce05f80d916a215540368b4912ae3a9c0528fbc81b302fc5a38039157201b45a4824b04ae2c5421080d9103a00540798b4b1be215647b78c7e81e701b42008b4881b300e455c8257162a02fc5a3806d16923edc8c38b4b118e2cda05fc039157216dc05f8823230902fe01c8ab9012a00542db835d00da2d2405ecb51196e47245a540a7812a00542db806d16922fdc9188823029900e65758359017a2d4401c8b471046050478087bd017e3e7a01ccaeb017a2d4403a835900da2d2401c840b103a029c2488b14814f10846608e8480732bac05e8b5100ea03d41ac8b4b014e2cdc7698b15007200543ab82c71d0900e65758359014e2cdc7698b150072184c05e8b5100ea20740368b4916963abc5d68b4c814f00e45a58653017a2d44575806d169215dc4638f6f162a2074780403996962bac05e8b5100ea03d40368b490072276c0538b37118e2c54780881d1ee60052053cb4b0072258457583591da6029a01cc06d169219f457583591d5a368c01c8b371da63a3458a40399be6323c6d18ead0cfa283c2ac855b0afe3dfc617841b0196033406880f3064e00e40ff8eb0817b2bac0368b49017a2c5465d85b30b422d1c59b80d902de2d2c33e822d1bb6577c4b080f5079639da116c72503a2283c30c822d12c226744e68665149247148b5839910b508b63928ead1b4606ae607855b03fe56c20b7caeb017a2c543708a9901b32bac05e8b15197616842d98f6f0fa24a645a383592bc6377205ec06d16921084547895f017a3a145a340bd8fa201b45a48095129901b63d2806d002a025457580bd162a1b6c7e283f900a203644be84390ddd0366575834f01b104767cc86a7095604746948748823b1a9c25584a70e6e) (ReplayFast.packedGroup 6 0x9cc7b7801501920eec30f86210dae1b543678ad5162e2d54330830d0e4a250c0a0816f139e274c1a0882f1cce212444b879b07de039c30881d30bc63a9a139c01f0071099e58b905516ad09867c28f71161d093e3038e7d0bea0a4c3d9422d86a2088ea578338842709e4162827a83233c347b641638b3e03fc4d6834d1b2e164475583231442085400d41079d3e13742ac404380722d3c1a187ab136a32243e8929916a626cc62c8f7310061ffc58083b50e9a2bac08384cb008648ec5a68ee119d5041e1da87d125322d4c01c8b4f0f5626d46448a0f121e0e5c4e487231d162d32048c39722d2272203ac0391fa501b61339298807301b45a4803915a6017404a8b4700ea2d4440e830d01222d3436587130f262bac4d28c691092041c4c384df071627047d08ab8820f01d45a8806d00720174575881d01cf336c2c38f9b0b5a165c6ca86e68123017403a8b51103a0244060c60915d5024602e809500ea2d4440e80910fe6137c0c886a515d5024603a8b5101221cec89a8aea812300e402e809500ea2d4440e806d17622fbc4d78aeb264e2e9c726842a80eb017403a80950fa22d1c01c8ad300da0c34060832b01ce2ae404889c121d62bac1c583b507060e047708d5d06521144a4f40918fa203043ce806d16921c9402e809511da23ac7568da319121a5c57581ff01222c9c24b87e50276156a048c03915a60c3402e8095168e01b45a4872511de399c48a8b151c5214b429188450e9a03043ce88ed1d5a1a542088aeb11d6322464780e700a21f4419580750f4a283c4be809109461f9422386550af6101a073c21311da00e4569806d16921c9402e8095042626747148b47061a058c32d80c10fae21143a681070fa20cac03a80e707dd084e08380c10f3a01b45a487251d5a1a5c57581ff06b62dfa083c05d012a1f4424b81631b46041a0b1c7d101820cac0368b490e4a017401c89cd0fca2bac1c5835b064605366ae8b96820f017404a87d1092e03043ce806d16921c94756869715d607fc1ad8106818300e4569830d00da2d24392805d012a1f445a38a0f0182125c6cc89cf13a2274c7338e4510922114714852d029a058c55c414d8682376c0a6914121d60e5c2e582e51175058e02e8095168e01b45a48725018236644e68ead15d60d6c59387d1092e3a9c58a89cb169632640ff8da3020f0c9c06589c2818300e40368aeb00ba01d43e880950182051c070835b0b6201542c9849d22ce0c9c2ba8d5d1819030601c8ad300da2d24575830d00ba01d43928095168e283c55c80c10e9a041c71489150a5a05341c880f5012225d442490eb076a206c8678c9a829b34b43ee40918a8a15541c5839707321abc4818ebf03fe0ca4071809117122ea47704107861a266c4d28c891092250c87580f501cf0ed407940c1861a470c4228ecd01ea26941c588490a8a43ac1da838307023b840608295143101d60368b490e4a00e45698b4d01aa039c575405d80ba01d40a6405d82c601745a3806d16921c943898b51106e2d3203ac2131572058c03a80f500ba2d1c083801500722b4c0368b491df20d046b88b4d106e08b2109c16300ea01745a3801500722b4c0368b491df235c45a6883716a232dc57581df169505360b1807501ea01745a3810700da2d245938aeb049e2c54210821315722fdc1ad882316a20e4446a871d0299084e03a8039002a2bac12780f515a605bc1118212849f058c03a805d168e005401c8ad300da2d240ac8ef9106e35c45a6422380ea00e400a80f500ba2d1c0838ad300da2d241118ef910460d04116cb5107220502109c213166d088e575805d168e167466d421380da2d245938b150842058c03a80f500ba2d1c083801500722b4c5078e4f05762d4441b8d89169905be3af830282c70e2c03a803900da084c1d6816f02c644c41658e1e842701d400a8ef900ba2d1c01c8ad300da2d243e888231a720c3455c834107d623bc7338aeb07ca2d343658dbc82df01d465e838b01ea00e403683ad28620d3c0b18d5d07560b2c4f28e1f003a3074263831300da2d245a8803915a61d2c392870b01aa470a0b1c34f002a2d4403a8ef900ba2d1c083803915a601b45a48327019605041a08ab901c2053203acaeb069e01d20a0c725061a281203ac06d007201745a38141169201d45a8810715a6058c392830d175605bc192838705aa47da0b7c38b073e3aa4766416380da00e402e8b47028201d45a8810715a62d2400d838b073e058c4f2829d178e1d34a7a416380da00e400d838b00ea032c0a6cb2700da2d245a8805d168e041c01c81590e4a2c543ee84212a72273200dc325064635741c382d5293e060c00c801b01ad0506575806d16922d3403a871b16a200e456980d501cf21144cd834f268901d61b0805d168e005403a8a2f01cd041e00a8fbd253228bc7b8405d802a017494c8fb31ee103ce7b2818c80bb00d45938653002a00e4569806d169201745a88cb71696209c10f8aeb162a01540a38649157102fe3ae883c80bb00d45938653017e3ecc02e40e780722b4c0368b49169a035407340bf80722b4c1a08ab915d602f62d88f9b0cb20fa202ec0151df203d401c8ad3061a01b45a48a0f00ba2d2c3ab871f1cae27744f08e67109221143cc8729049d01765758035164e194c01c8ad300da2d240ef834f1572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aac143812724921d3475b89b919e622dc2d78a710aea175430091f500121dc44d58af7210e040418882ee81bf311421c90cd0da21aac143812724923adc679840101be049489282a11a3510063688c45050e0fe42a1803906bd0fe6368822f11fd0a1e21c828687d31c34384919d0a3237021f2c08927190f3640f85ff24510f1638891251392038c8b143ad90b6198a0b0c6b1072a20f43c884fb02c10eae01c8b4f00462b4c59387110e4a2d243d489b518ca2bac10d86ad082236c497e43558f160e540cec3eb033a0fca1a4ca0f0e9a1dc43bc87771696071435a81970f221e4c27d899684130b641f94023868641843e884970f520c344dd89b3137e399c6498c591092008c1c2822b04120fac8ac83f10fb21f5c1c885cb108a38a444c892b0e9a13fc2988349201a066c0cf8b531cd62c0459b863117e508261a1830d0f5226fc424822b1376399c1c28c93004626cc64690610fa2125c2ea8209217e3efc422857d0b96148c3e987d9113224ac1f981c3033a074c1d58cd516a60d5427d85270af62c5459b86310b3619ca1aac355105d0eae49588bb09fa0d5617082eb0a6108ae1cc952684130b941da83430f5226ec7338385061a324c01189bf109226cc64689b5191241841aa8085034a06741df81a907e62d4c3ec87d7072e38a41b1857d0d5e22b44538209008e11e455c858315d626b459b42098e9a0d0c3d489bb192626d4669830d0fa2125c6dd82631f9208ac75a82091d1e141459243858e5629ba011c023004e098a1aac2e5076a0d0c3d489b519122c9c1a98089105e2394169857d0e5a0e5c78383c486a71f4424b850b0eb21d74284875316962d4c7dc8b4d1dd618c459b434986861ea44dd8c93136a322418681d3065e0b8c175432f8f1213fc3ee8301905e0e5c2be42eb868e3fe210cc7790c85076696c908104323c82085c9bd1c8a26cc62c8f2e817349ec8ee95aa80d7296c01c405d80d600e201ac30b1eb1005e175803903b200d4085805d0aaa02e41a484c901ea0c045238016860301541a78095056602ac2db8144802f00d404a8015002e42ba159c2f317260914898427d8c42081425042738dae4a3c13e82b283b3042c2aa803503b2382416241d98216155401c834f153e2e4a0a2c1d901fa0512085c10b006a025400a85550fa209cc01c834921ce23f2139c035012a155418041f397662bca085c0390aaa0d2401a831101ea01740358095002a0354a4587d103e501762aa8035012a16cc02e8e4701d101763e88555006a02542d9827300ba03d4085801506223d0457786d507761efc19f81410072132456443198b660254139ccbb02b100d61398034860733bc56d42ff8b1e190a16acd25069e193c64d913108c2259a0d8c7711dd63b9c675405d8aaa0c0a01ac555058a155400a803500ba06c43e882d50d9e0c0c47e42d58aaa005401a81b10fa2209c3dc8f870b7a03a417f803883631f444b8405d83621f442aa810b0bb201744ed89d91b4632243ef838b28b1017601a85550fa2017403480150216200c1da9131048a2e4c01c40358362152401a406b81720d2403588f928f62832164d0fd146906c657687d1036201743678039003e51aa0d8c2730aaa2d5400a872500720d242a480f500d241f202ec5550589008615d80210592025416a805d104617c45c5803f1b8606c47078b95030a062c18c86770a76174a18ccb930c5218b42e681f085ab025441183e5007e0172164c09505a9008615d809500420b22181c34900710c06264805c85770aec175c2730a92017215dc0c9007209cc5be82eb05760bfe1a484c902b223f2175c27300ba2bdc06484c90a92032405c82eb18322e4a175c27316fa0154175834f019202e41a482bb0b6e52fc1978b93048a0cd4afc82f285d70d3c06480b904e6042c15d8b7d16ba4dfc327854917262d0c0558245066a30741da80fd1946111c25440678a62019c49842bb85961b3c15d88a116a10b567e0805c859709cc164cb8b00b90b1613982c4858f09cc2a082c58172017215dc96f05760d4c13980e8857709cc36d87bb0e8a209a15bd2fd248507de0fb8248853f2de45b98b6d0d0a1d3c24542918682074a13cc8c5107904de24e857480d301a401c40f9830a0ab2073c21b0dae318416486ab093604da034c01f00d21f4441340c98a8600e2034c273002a01a437680d504ca03d406490ae80d3184c073829100d23a447b740698522039c13c827b04ca03d40648069003e005407c8faf07760e443e387bb067e4ac40a08ab71f6e2b42148c27317163dba13cc29104f103e60358a0d101230e407c8d44852309943fb8f6f019203d4857874d1fce01a43638245172509f625e932c84cb3f0401c40e796b209ec59f40c980d2184c38880e70e2a1c945ac8b550f761ee435486a7019203e613e801f0a8644f407c947b01d21224132427d8c260a42073c71100d2184c38a872504f62cfc59d80e70f761aa4353833f04fa0a467b78813227a1ddc706427d81ea1f4400f8543002a44f407c94fd28f625dc8348ab684f7185c13cc2730029039e3098b3f01933f047b7881710260f3c3bb85be80d3039c1398f6f002a03243928faf0d9e150c03440c9802a185c7b7861304f203d406486d70daa2b44589830d2625039e073827304f33f047b740e7a2662ce430980f50722) (ReplayFast.packedGroup 6 0x3b1a143c653050e08ac569442ba2e22d4a123c09b05e203e45a98635048e00e45a78043166e184c3d489b3191a2f0a20cc34b15d50be62388aea81f303e45a58043166e184c04d8039169e1d5c3d389bb1c3a3b3c5f1879d01de486a07cc0f916a200e45a78043166e026c009861305e20be47dc8e6b088e03bc93a86c485f3026c1788039169e010c59b80130c262b4c18687a9137626cc6498c591ee636fc5808b4d1eca06347dc8e6b088e03bc366822704b60cdc0ff8aeb05ef0d34650949f23c90bc601c8b4f068606fe569935315d503e601c8b4f064e1ea43e1832700722d3c0218b370136004c3098a0f136a26cc6448c591ee636fc401890716022d347b2818d164e404c92b890e8087010c575409d935603e41c440438136155c3188b5300722d3c04e8e6116a20c9c3098cd526722b4c2c5833d048e2d2c3b5854100862c9a04ec63116a6155c04d8613013a2c047b989db15d6331c01c8b4f267226b4222409d80722d3c3188b530aae026c309809d066a0cf419f842b05362d343db856c813b0d8417882aa813702741e8809d013606fc309865116a600e45a782f7078e2c047b98aeb13b6365c6638c6b157102760df83b50c6a335c6fc85170a360d840098613013a08a601c8b4f067e0c9c1a1834516a22b4c5758ab907420c8c0ff821b042e284494e8092813b00e45a78b53141e1ea44da89bb136626fc6698e67192631644248dbf100643fc5a6879d25321f0c5a586cd044e08fc3838ad30e222e5439a8e29270a05b45a482290d2a135446f40138a3e12ac3a6865300722d3c507801316a618c431a8b370efa1de45a58b4d05f22d447d283270e2a410c04e87a885f30be45a48039169e1c4c0388ad326722baa17cce2d15d5004e009874d0c260be4569841900722d3c1a187f719aa09843ea886e883300e45a783430e9a184c7308cd485f31d3401c8b4f0c260be46868a8285f300e45a7874d0c2612bc00987d500261fdc17c8039169e1d34309856d16990be601c8b4f067e0d1475e8aeb15720e845f88f250efd004e40582f925322d4c43782610a3e106400981b919422baa17cc74d00722d3c4058b530c26147c17c89470a7e1e1c66a8039169e0d0c1a2849c85f31d3401c8b4f10162d4c309855705f2335419f8345067603fc55c44af96a239841938cd489570bec665449d95a6127455c44a7aace292a24ec23f1afd126e1da91cc82af0b7c245405785360a540ab81c5096e130402b448b8dea1be434584d10a062a8c2574483864e070223fc20d15a50c9e5758327164e11c601c8b4f06860d142388ad288f343f441782d287f30fe45a4445181961ab42088d16864f2bac19f8039169e11e42288b4904360c9c065834515721f0402c8b37162a4ae43698d171696104482190b31699114601c8b4f08fe1142200c9b50e4a1004669901088ff11e419f87c107f111e601c8479169d109601c8b4f084a11e61a18ad2884b2bac2128b4900722d3c23c8b270fa2125c97e80cb1a29109601c8b4f168e11e459387d1092e2bac19f87250f4e26d46448c650c1e10941c581ff1c0911e65758039169e0d14238c05b157111461a28ab888833e2c55c441587320f642e584d50f35072601c8d07169d047ea8a8a52805700e45a7867d1b9607fc575839116020e5c1cc8cb716a619f45a38039169e1f441c58a0f0f4e26d44dd89bd19a631947338be3087e3334722844d00562c9c24b8e8f0846105420d855b0b962ae4066884f107a0d1432581c88057283c1918329067e032c0708ab903a2047c015819723ee2f82015c85b00565454332442d90ae47ba215c38107120e94156441985ea0be465f838101f20cf21d6cb47141e432c1d6441780c2074a0e0c03920b9041e01c8b4f1a6e2bac01c8b4f0bc2325458084cb020e0cfc1a1834515a62ae44f892c316920f2c20b410780722d3c2f08c9516021eac4da8c650382041c5a941c180722d3c3d589b518ca178469f80cb0fee132c91d80a3038239c220bc72f084617845a98cf11d3d10561c581ff1ec510063928039169e334c6448c650aaa283c61e92070842353c15a85592a0a1a0c01189f887f300e45a78725166e1e9c4da8c891ac22c0463283f9014626cc64689bb1cce1f442aa84010686008c4228e331a7e1564212874d2532106c3258bf30c264132200c039169e1c9459b87a7136a32246b08b0118ca0fe40518a0f15a610542be840107162bac1a584170ab61c74212441795d600e45a787a71366323462c89bb17c6155477b87d705de2d4c7e88eb3183e20ba200cad300722d3c3d389b51912358458089b3191a26ec5f1860f1e0e2d1c2008b52882b00e45a787a7136a32246b08b01136632344dd8be30aaa55e48b58b531dee10061778aea87f3178c8d391c4862326cc64689bb1cce3eb408b8e5522990bbe00f87f707960d2c6f483351d7a0cdc31a8227116203bc40d8e4b0e9a2c548c7808b1ce10a1e00f8039169e344400f87f718ca32246b0894315d61c44738821b0d5a4bf420880cb0ad611fa115c3910f8e00e45a78a0f061a0d0c6a987a9004626d44dd89bf0aaa3224733884919be0e14093c22b0bc904763d589b30f86307c80984a081bf0fe406f86d1188a0a1c0938051023a16b41af411d887243343688a710aea180408e412781be311421c90cd0da2)) (q (ReplayFast.packedGroup 6 0xddc3ef8f6b253100de0168f15169a1f442aa83ab0bc617843ee8bfb0f3a4a641a4806c805b2bac59382f900fe2d4c009802d006e2c041438b5122324bcc5349279103e0f343a383a9182613b42d581e30ced00de0168b49164e0be40e089b51912334c01c8b4f01c601fc5a980130ca6283c01b8b510e4a38cc3ee839717e6036c08f402d81f22d2c59382f900fe2d4c0168b151c5a2d441438b01038226ec5f189b5130a3224009854117e62cdc3a68081089e1aec0c6822718ed03e659382f900fe2d4c7168b5100722d3c0719257005a0a1c58081c1137e21243298a0f0a82063410a8a6b0da62b4c18680f9065203841228a8881f30e2c91d8d530996049a071cb2705f201fc5a98039169e038c5a487a913762f8c07c92f324f20f341d0858881f300b458a8b2705f201fc5a98013065615045f980f9166e1d3477f40e3964e0be403f8b531c5a0cac7d281bf224a0e7c07181ad065106fe5938121035a1ab4194843b0866038c25341ada02a2c9a090d23b0876298203fcb2700fe2d243fb812104c24a6443785ff0e6a0722090c1c11376324c0df86b102420c340168b15164e194c4d989bf18b221247e881dd076a3be40d6874d01e61eda0d6c653005a2c54090830d037e1ac464989b318b226fc4248fd103ba0efc733807f16922c9c7df85271072310c7e48047035907768d7880319720fc40cf882f1072225c6218a30837f2d2c3ab81c1137626cc62c87ff17c620045a58757024200b458a83bf077a2c9c03f8b490ca6399c6848fbf0a4e14ac45d86231202113c4d18429212606b655c8a8515d50486569802d00722d3c03f8b49164e1ea44dd89b317c631640d68b4b18be0efc09041ad8da629aa090cfd1005a2c5459392e5013b1d5c483844f12a61aec3448aac80ff0274410807e813b0484580807f0f861a340df8b27031a0a74122809d071626ac072c49914f102760908b0100722d3c03f87c30d1a06fc593818d053a0c9c3d489b51912194c50787df0fba039438883b519f6027419e407f95d604845808b2716a244640168b1500722d3c3468471074230b43d4865f0e2226ec55c8e67192606b4569830d108a3d7c3db81ff2a921cec03f41ad874200e45a7834b0b1a0a8c0ff873b012504860168b1500722d3c5938653141e1f2c57584710f5226d44dd89b3137e334c7338c59109204840d6838d044a0774451857d083e1fac29586950d3a38a493542259d66101a0eec3bb0f9632e487e882e835b0eec3e587a91366316465c8f731cae26fc42489b511a6334c1f683eb033e238416d882f146a23d447b81ad0afa477493d82a725ee1a5a0d6c7a9137634244da8c89083e47fc4a1878d0f1644dc2f384e1089212ca090caeb164e11c41dd802d071e0fb40e181cd157216ac1a6805b00aa389a072c9b5137e0394644884924f61f72072c9b510fa32249de85e4805b00b45a58b270ca6091c5a4867d024203940d685ff25e62d4c0ee8b01039330b457541ad96a23e9411740e580722d3c5a48b4b002603945a883270e4a072465b8bd91cce2f8c21f8b53089a0a1c5808bf30e9a3ce40389397032e36e455640e58b4e2d2c5a48121035a1804979818d16a61fd40ee8b01185a4b641d2829d247e10d45e383e90a3215d40fe94250f0e0394112809d2b59077601c8b4f0f960eec22241ad80f206b45a891192b062baa0d6c039169e004c1938cb716a60a1c5808bf307960a543a68777013a47f49cb4121969204840d6873d059e0b0c5a88cb7085506b60908b490b4e004c0ee8b510e9632dc2fe8b53050e2c045f983cb1e721c040d6838883bb1c4401c8b4f172a14345a98757031a07740388ad283bb07745488aea83bb038c57541218e2200e45a785a700262d343a18eb90e9e17fc14d87470bfa10d42ba8071031a2b4c11b81af03ba0d440908338853700e45a782c3059a29a45a98f9705363be4222c2f918bd0a6e4928aea848f00b45a58039169e2c9c123871105361d0439c82cf05862d445a6800508572d4c1438b9716010a6e59382470e2210e401c8b4f0b4e194c5078601188a15d4569834315d615a40718b51224a01ec7d284cb24ae27245298e20848f10e40c686ad042a2baa117c039169e0c9c3d489b51912334c3468a0f169a29449378d9b2a2a29520dfc32700722d3c5a486530f5226d46698c892af22d245078b4d148e29446cd8a5914cd00b659380df1692169c0098039169e03e40df85ff048e2b4c1a187a9061a26ec4d989bf1cce3164424822f005a2bac14d8b011df2395c1f8874d03861b3424686728537063461687110f261d343db80f30d9a118ca12402d80722d3c1a187a9136631644dd8e67002631d44228fbf1cae1c44389852316022d34339802d035e3f82123c6d9047e360c57541bf8fee00e45a780df1692004c2a08b370b4e11d43298a0f16a2209473083270e4a07243d48e331cce26d44d98aeb0baa322462c818d0cea19c44a18907048a14dc5808363035e11fca1a40f980262d4c04d8b51050e1c940e48b011cce2fcc1e5874d108a06fa04dc81f1401010e1938039169e2cdc5078d410239004e07c8b530c6a00e45a78043166e026c0098247169610ac40f8b51064e1eac4da8c89130a0a1c580829b01032d441938039169e194c5078b4d1f4a1c5404090431dfa13e489f429b8536) (ReplayFast.packedGroup 6 0xb401c8b4f16a20c9c3d489b5191200dc083821b011a46f43ee408d805a00e45a78b51064e1ea44da8c89011a358458089bb17c6399c009879d25323e941a48bf2811b178c1cc87e480af00dc37b8b1500ae2d4404680431691023601c8b4f005a10043d3405780722d3c01680370dee2c540218b49084236940168039169e1e9c4da8cd321f22d344d98c5911a600dc2bb86532536207c5a98057185a1fd45808ef904c20e2c7b98e570592068c3a6907506e5015e0168039169e1e9c4da8cd321f22d34388873b202207fc99040438436396436986a909e24c8201bcaeb00862d440468b491c5a2d4c02b84cb226a00dc01c8b4f005a1e9c4d98c59239a2d3403fd0810baa284403f8e5c811b2bac0218b5100ae132c89a8039169e00b439384230f4e39744da89bb09ae334c7338e290d3a4bfc569405795d6010c5a88039169e00b402b8b490f4e26d4632808d019a0d0c1a28ad31572047c06d867f169a1cec89a929c81b700e45a7802d00862d4457580570f4e26d463280cd06862b4c1a28ab9023e02343888cd31692004c34b8d4f03fe2c542c693210b6a1fa42768670819b02343888039169e00b402b87a7137e21244da8c6519a62d240218aeb006e194c50791a901b62b4c20c80cd0d2e07fc8ee891f1b42156a066c039169e00b459b80570f4e036c5698127011a1c4418889bf109200dc4da8c65235226cc62c89bd16922bac0218b510ca6283c3ce87a10cfe1a0c3408b4d2452207c5a98fd11d661e1441c883d132e224c44e88350c7603341f840db80722d3c0168b3700ae1e9c0468711062226fc4248037136a31948d489b318b226ec7338cd3137a2d240218b510ca6283c1869385108a38a41f8838b01b61e743d0867f0d061a045a68251103e2d4c3af8eb30f0a20e441e8893113a20d431d80cd83a60334078815310b9036e34b8d4f23ba019a046c0db00722d3c0168b3700ae1e9c4df8849136632344dd8c93136a31945a4804316a200dc3298a0f2352038c2ea8a11011a156c152841b0b961abc44c8875024e2b4c18683f11f06033408a864b04c5049e0218b5115d6568c50840e380722d3c0168b370f4e26fc4248037136a31948d489b318b2010c5a88aeb141e27bc6168b5304c22c048d890fd1d6629f206dc039169e00b459b80570f4e26cc62c89b518ca2d240218b5115d600dc3298343068a2b4c55c82291602047c4f780e316a6098458a91b121fa3acc21080da823f1754508855b074e032c54640e380722d3c1a18ad3068a2ae45758f31009e08a4580833f00862d4401b89ef16a6473472b8b4d0e9a1d5caa48bc716960af433c405780862d445758039169e00b402b8343068a2b4c55c92fd04363b6202bcaeb00862d447168b53006e00e45a7802d166e283c3d589b5136626fc6328c59109246c48e691a9169a1cd402b899707d60e2c84085d51422023403fc4111fe1015e75989fd04c21d346168a571421010e02b8037064e00e45a7802d166e1eac4df884922b226cc62c89b519121f445a992991d663f44021405795d6015c009828716022fcc79c83cb1dd643d401c8b4f005a2cdc19387ab137e21244d98c8d13762f8c01b855505de39347c58ad304920904544405780722d3c0168b37064e1eac4d98c8d18b226ec5f189b5191200dc2aa8b4d239a390c78a8b5300462bac2a682ef15a500de016807f16a20fe43468039169e00b459b803700ae1eac4d98c8d01f201fc4128b5113762f8c73389b518ca15540098653050e038c5808087060a0b9417087991c361e4c5f991ab169a0eac3b8808d1696268c35d8477084e3c0c29840f9834a06a42bf40e381c601fc5a880370072209414387f7005a2d3c59b80570f5615541d5831107c9038e01b803900fe20945a8802d169e015c3d589bb17c6399c4da8c89076a004c507808d1c862d347758b4b01c61c443ed87e502c20e5c20a40e380fe2d4401b8039104a0a1c5a7802d166e015c3d589b5191202342088e43169a2bac00983b51dd61fdc4d98c8d0d5a086c10a91d507ca09544f3407f80fe2baa06dce5d2a0a20f447b85e8813b1d5c4d98c5913762f8ca8c809c810346ac0b4407f806e207c5a98ef9077e0ef40168039169e015c3d589bb1cce26d463283b50742328403f87f50e2202045a5935315a621143a687b71eca1cd4aa48c0703064792040c7110fa200b401c8b4f166e1eac4dd8e67136a319432987570622453441784e5235624a40b685311922082a03fc5d51422156c0658eec80af0c9c5a8881f16a608a477c4037876a004c01b82291df2015a01bc3b5002600dc02bc81716a500de02b803716a23be4036c3a115d5015e01b8b510fe600dc5a88039169e1eac4da8985076a004c5088817076a2d4c77c83811e46385413f8b4d1f2e1edc5fe8b48806f00b401c8b4f166e1eac4da8c89076a15540098a0f006e0e2c1cc839707220f645808aeb00ae0eac2f0806d0e9a0d4c40c890f16a501b68c489ba80af1f440168039169e1eac4dd8e67136a322463283b5011a390c2ad8b4d01963b841c1838100ae01fc3ed8f0500d901fe2088039169e1eac4d98c8d1376324c7338a0f0e221c943958b490b961abc48186a70d5a1c1ca6f81ff0e9a2b4c12d879904c60b8445d847b1bf500de3e88039169e1eac4dd8be31cce26d46448013006e))) (q (q (ReplayFast.packedGroup 6 0x26ec5f1803b1036364c3a68f39231e089c0fe8335035e0cf418d831f036a0654aa44045806e2d2c0228aeb042a150459b806d0e6a015a036c013168e00e45a78b5106560c9c1e287ab0d5a26ec20884391a12399458a4045808a00dc00e8f65053a3b8479a87791e7206149d09125094e10ec356820f03ee0cf2022c037008a2c047b28ee11e6a06148ce8018808b2d4c7c2804516a232d45758057849e0854ac1843b20f101161938039169e0d840098b470f5226cc62c8541166e3be464e403b80763b8479a81b9030a006201dc03b0e9a184c01b8b4b03ca004c580804510163ce410c8b3700ae03045a8405780722d3c0098b47141e0c9c3d589b5137626cc6448be3191a220c57589a3108215fc0788440808b147c8ce864c8077007427981f91eca00ec28b8707008a205402b8b950fd24b8457540578e222c0401c8b4f16a20cac19383911391011600985410c8d00ee00e84f303f60a6401b8b4b06d206f419e4037805a00dc1da8039169e004c5a9803b0f5626cc62c8c8d25ca421c2bd8807088e1d346e3403b80722d3c009833f048a0ce49729087015900de75d824501de0cd419f8039169e004c97290871cd500b6575803b16020f2c01c8b4f002600b417f803716a20c9c3d589b3191a2cdc3098b47008a125c2bf8de501de414455c404580762c041e58045169a1dc4079404580762c041e5935315a600e40098037105600ec58083cb00722d3c01b8b51064e1eac4dd8e67102a1d34439403b80722d3c009802d006e2d4419387ab137e21244da8c89168e0d845758c951ac2125c01d83b5101e41bc1d78ab9150a1c6a01dc013006e2d4401c8b4f005a0bfc19387ab136a32240368ebb048a09b43154037805a004c17f8097007600dc19e81bd1b3e3eac366403780722d3c0098b47006e00b43098a0f047e2b4c0228aeb069a2ae40e8805703820c3419989bd137e391442482d70cc5015e0098b47008a2bac1a68ab903a208fc5698227006e1f440168613141e070418689bb137a26fc6498e4510921acc84783f31af63f5446f4045807600e45a78037005a0bfc59b8613229e0cda01dc039169e004c01b802d076a0f2c1508811101e146c1d78dc715d607044dd89bf1926212401d8ab9069a0114113823f15a64e14186838b126e096a022c057044500de0168039169e00dc569823f068a0bc455c82a11022146c02b8dc7045900de01c8343169d00b601c8b4f008a08fc5698343008a08fc5698227005a2c0401c8b4f061a2bac0e089bb137e00dc64988491036096c1da832d03fe36349c2406d80262d4464a818d092d011601c8b4f15d6011419f8343068a0bc498883390d7a2b4c55c80ff0ef6015c116820d1f4e3932022c02d1602004c01c8aeb038200dc40d83d100ae0a840228e911526259436384630a2a26bc38787350fd228742c686ea80af4dc423386cc808b00b45808aeb136626fc6468849006e206c1da803b1572365c1a68b37067203bca578dc7088e160201dc013168e00e45a78aeb03a24c1c1f68ad3071614cc2c681ff012500de4df88491376399c0098b4700722d3c5758a0f0e9a1dec3be82a1038a4d4c7c58ad315723efc1998a151f8d00b600980390aa60f2c7b58bf30ef60714016833d036a2f84036882a805b00e45a78bf30aa61dec0e283cb1dd62d343a68227047e09143608ad303c20dfc0da8337067e1ebc4dd8e67192621140168713169100b60098b471f7e36ec7ef8523008a129458a401380262baa011c6331695004e01c8b4f005a015c56983430f5226d464480370aaa004c329803b16a208ac0118b011c862d3404d81b1023e4a646f1409b80722d3c0168ad306861ea44da8c890aaa008c7218b4d0ca608ac58089bb17c600dc0098a0f1696026c5a98bf30e9a3ce490b80e3044e0e2c35b879d1aa5038e1e58b970e023b848ea409b86861ea44d98c591376399c4da8c890f8600d43ab86251a8220043ff8fd10dc63efa01dc039169e00b402b8ad306861ea44dd8e67006e1554009809b16a6041c1d0816301c62d2401d8b4b0eae21143888c2d0c0a284410e87f88077038c5a4809b005a155402b803715a6041c00983a102c62d4c01c8b4f06861ea44d98c5919d6047c54f8215169a1edc01d82f681c7015c569809b020e0e845a98039169e0d0c3d489bb1cce00dc0718b4b023e2d343db8dbc823f33ac122829d19ea26aa071c05715a6026c08383a116a600e45a783430f5226ec7338757108a1c4438980e3169a045667d89aa813700e45a7805715a60d0c3d489bb1cce004c2868e2d01362d345a48b4b0e265482083cb0100722d3c1a187a9137e21244d98c59061a00dc2bb865316a6098477c82c9011b40341f84057806e00b42aa805704360d2c2dc91b680af023402b8b4b1692041c08a8713169a00dc01c8b4f0b72143455c8b5304c20d1477c8c5e822b015c5a58b490cfa00dc01c8b4f005a15542dc8ab9068a04540ff8dc8822b0d2ca39846f19d5041e02b8b4b0cfa02341d08075136a334c066858c81c71c443898c2d169a036e14a8a10819b07fc10b8697142236aa046c057169600e45a7801316a20c9c3d489b5191202345a48943196e2c045a9834b17e637843a695ba811b086c01c8b4f005a2d4419387a9136a31942aa808d0e220eac35684112412158409d8d52811b) (ReplayFast.packedGroup 6 0xed40e782ab10b609fc1028866812700e45a7868d164e1e9c4da8c65064a0c8c06580dd03fe024c7ec855a81830d341e58bf117c20ab419b40b780722d3c19f832303fe026e01695ab169501f60128019164e00e45a7803b00262d1c57587a7137e21244d98c8d13762f8c73389b518ca334c5a98a0f005a2d2c33e8f812b5611345248423083607fc2cc80cb00fa0d0c56985b9166e270c15488d90bb627e418b830b10ae1e6c41e865b01f20fba03eca0f00722d3c0098b4700322c9c012803b0f4e26d466989b3137e21245758b53005a2d2cad581ff0b32032c7c0841b084626ec7338a4917c6113433e834d18ca026c18a83170ab601f442b85db0afa20f4185819c81372d4c0168b4b0cfa00e48da8b4e80772d4c01d809b003200e45a78b270f4e26fc42489b3191a26ec5f189b518ca00945758b53015b004c5a38039169e3dfc507802d069a2d2c0568b371b2e26b411383b505424e5c1f683eb24f613dc0e581cf05b61282056c02d1696004c5a38039169e3dfc5078c2f015a02dc1da8337066a03bc113857f027e4e5a05bc3eb24f646a42be882f23da0b6c9cb40ad839603e41f6409b803200e45a78013168e2c9c3d389bf109226f472289b3191a26ec5f189b518ca00940848aeb16a6283c19f842506862d44569802d169619f404d85590ab6236420d9351016e0e842dc8b01166e0aa403e8ce1185e215c438883d01a60edc0e786650f1e0fba04dcb5300722d3c0168b4b0cfa2bac009842516a20cfc00c8b47164e1e9c4da89b30e22283c2ea85db185a2c043f5807d8c820aa4056402580722d3c00c8b2715d62d4c1c5800716a200941a18ad3005a1634a298b4b03fe032c3d395ab136a1c44632898f0fe9009600c800716a22bac1c58039169e004c5a38b270d1a2d4c50787ab136a334c03e85d50bb6175c3fa871101362c54060838d056a00948078092818300e45a78b5316a20e2c2ea87f50e2200645938013168e175c2ed87ab1366283c46f857d055200e45a787ab136626d46698a0f00761a54056c41b1281026e6a7901127221a0c15a89f880fb004c5a38019164e00e45a787ab136a319404d8f7f00f9026e4da8c65012f4694593407d80322c9c01c8b4f0f5626cc4da800716a6283c547842108362c5403e88df0afa0aa44a0803b8cfa00ea03ec019164e00e45a787ab136a3194669800716a20e2c5a9838d05722f7c012caeb16020a9434691e528a6357470f8ad304420aac4d8943316961dec23186cc800f00e45a78013164e0c9c77b87ab136a31942ac8109064e00e45a780130f5626d464487db072e283c1cc872f0d5e21d463287d10836009400380d30989009664487db0e5e46440128d3e803300640c6405794722cda01bc9b318b226ec5f1875721fe3b3c3ff83b501de1e746b1833a805734348e6401980322d340f28013168e00e45a78a0f25ca00ac5a88fa5064e1eac4da89b3137a32244c28c8d199a025c2ef85dd00ae15fc2bd807d0fba0e2c1cb8aeb0afa230c04d8d61169235ac01b80cb01c20a2455c80ad10d620ba056c5011f5a1be204dccd3141e19fc46c80bb10820fdc533403780722d3c0158b51064e1eac03e80371376399c0168a49169501f600c8b4d00561c545a840578f5626d464486150c32015c03e409780722d3c0158b51064e1eac4da8c8900323e945a68a510fb647ec388838b15d635ac10a856b0d5901f63d589bf109226d44c285df0bba195c048857d118620bc03e87d9012e0fc422c8c090915025e172815680fb082491240579a020e4464a8d61244a177439183b70b96216201bc039169e004c0158b51064e1eac4d9801925ca2d345a9908700ad00ae01c8b4f00264b9400c8b4d006e2d4c8438057136600aa02bc013168e316464687ed00fa15fc5a583b5008b03bc75d403780ea26d46698039169e004c9728019169a15545a38aeb0ad22d24049871305ce36140ff8037007700b45a5403793762f8c4da89850e9e50447a68227151642e40fe401980722d3c00c802b85f21eaa00cc9bf10922bac0158d9300722d3c00c83b500262d1c94d803b15720ccc6a58ad30716083401b87f4807700e45a7805b15a64e141c5865e806f2e543f492e0805700ac00c8039169e2d4419387ab170a26fc42489b3191a2d441938039169e00641da803700262d1c972803b16022bac1c8906f07da489455c81c30afe28e42d7834d01de28fa01dc02b07960062015c019076a00dc5a58039169e2d4c0158b5125320c9c62f402b8056004c01c8829179100ae01c8b4f1a1a00641da8b5304c2004c5a38c9d25c9006601c8b4f008a2d2401b8b4b00322d4419387a913762f8c4da8c8919a600ec009805710361d348c782270e4a32647c081ff0056189c5fd405780722d3c0228b49006e2d2c00c8b51064e1ea44d98c59136a32240098b47141e2d4c94c95571a0a4b948438c9d0f4624fc58040198026015c843807500ae00dc4d98c5916a62d2c3ab8a831eca3b8479a919d074a0062036c7a9136631640c88f7280af01b402b82931cfa2bac0228b49006e2d2c01c8b4f002615043d389bf109226cc64689bb17c62cdc01d867d03ca2d1c99d881b25ea1d343808c2f032e463c3fa838b1f16305455c8fc7155901b601c8b4f067e0d0c53d8ad280af2bac0228b49006e2d2c01c8b4f0f4e)) (q (ReplayFast.packedGroup 6 0xe45a7834300262d1c0168b4b164e1e9c4df8849136632344dd8be31cce0d343ce8a0f01a62cdc7268c2f248603bc2bf8657004a0fcc5a4838b0135034e1a689ad1b2e12541e582a103f616243bb92aa80fb16e40038039169e004c5a3802d1696006459387a7136632344dd8be31cce0d3406580230f3a283c59b8e4d185e035c207806f01de392c2bf8b15004a01645a4406f98de434419b83cb0d7a16243bb932c804b176c2eb86550c32265c3cd87990e52218c1ca402380722d3c00c8d15164d006e0128b4b000e290c3e892991e9e0c9c3ce8039169e004c5a38a0f00de006c3a68f3910560f3c3d48817136a26ec4d989bd137e184c10c8f271912399c5f18c8d1c8a212459b838b0fca199c60a802280df1f44009807c804b001c3e8802d2531006e00387d12532290c1e580070072004c3e8801b2531008e32e857b09f608d200dc82b1029001e5758039169e001c55c8345187e004c5a380071572074401c8b4f068a00945078c591172006c1de802316a21eac4da89bd137e331c6448e4510923364048882f00de01d674e908f0af9008e62c801b076a008c5808ca105560e8401280070fee004c01c80750696034c8f28d5d1052061a069c019293d01d61928337293e06d48fb401b80262d1c01288b9000e2ae40118803100201d400d8b5080eb004c5a381d100722d3c1a28025141e1eac912905f137a26fc1cb8e4510920fc416d806f9216015e841823a8037004c5a381d100722d3c1a287d10f5626f44df8e4510920fc41f684590562236c1cd817f0f1a1992003c01900722d3c03a8b51069a008c580800713e2132c02b8ad3068600940098b47141e2c9c1eb87ab166e26d44d989bf135a322462c8849076a0c1c4018fd11215001e02b834d00462c0400383a10cbe006a003c05715a600e45a78013168e2d2408789b318b226d46448cd3069a008c580802516a2001c2aa80e103223a5c4f287a31699015e1a6802500722d3c0098b4700de086c5a4807516a20c9c3d589b51366322462c8c8d000e15540a1819110060ed44d68ebd00ad001e5a88013000d01d60098023160200943fb803907422fc432f882909bd01be1a68023160201bc4e68cc7090630845a8406f906601bc1914007892e001c3ef406f80462c04009838b07422d4424b87de804700943fb8039169e004c0118343068a2b4c55c8075136631647b985b91edd01b689a8bf110d1008e0788039169e004c5a38aeb01a62d4401283bb06c21fdc507806d164e1eac4da89b3137a26fc0858c6511a6316472288491cae3dcc3a68f6f004601bc55c834d1b2e03cc0e780ff00ee01e42658a87020e0fac1c6857d0ece4aac5a64107877623841f38cad0b960a9c0a840ff869a44d45f8879681e70fb41f8866507160e341c78459064a15f406584d50ac101be1dd8013168e283c0e890e107e219941c6838f05b6216a011c039169e00940098b4700da1eac4d98c591ee6395c4df884901e2042c4da8b270776283c5a4802303a243841f8838d071e11642be8423151d008e01287f7002600e45a787ab136631647b98f6f1cae2bac55c8d9700461ac4037406d80722d3c0098b47004a155403640f180722d3c01283bb190a00e45a78013168e038c1c683bb0fee283c7b7861d0c36195c3d589b3137e31644248e5707e20b6c41e88631e19038e1dd8c4124463dca069c025077600e45a78013168e0c9c1c8922519090096009802516a2120c4da8c8901a601f464a40d3804a2d4c01c8b4f00262d1c58083cb01a62ae400c84971bca184c9a040d396a62bac0128b51090626d4644801301820e2c3ef807d8032125a012caeb004a2d2403e8b01012e44d439f838b16a600e45a78013168e034c55c834503a207044df884907da0ed42b4809315a6086c8a2834b24fe49d2069cb5315d600945a4807d1602025c05b8569018b00b41a684611c9a031c06b82b6816f44d439f838b00722d3c21886ad03fe086c18d8ad306861ea44dd89bf19262124186896d2709025e5a980971572026e01c8b4f13aa2b4c1a1865f069a2fc459383251922032c2b187f4812f024c7188ad2812700e45a783450f5e26fc42489bd1c8a26ec7338013168e074401c8b4f141e0ccc7e383b5142a198c09f8fbe80fb2bac0128b4916a600e45a783a10ad20f2c5f080c1293e2ae43d392fd1ad647944dd8ad303fe324c359803b844e0cf4544854b0189009601d801900722d3c009802515720d145a884971c6500ee00c8b2700722d3c0098b47004a2ae463589bf109226f47228ccd13762f8c0e8834515d62d4c507803b07160e8489a83f307da2c0426582d9076a0ee40168b4b0cfa3f1c1858ad306960cdc19a80ef044e046435c83ad01a221b201dc7d1003200e45a78013168e009455c8c6b137e21244de8e45136a31940e88345141e00ec388872722d21fd42ea86650f1e0fcc1f88a15012e237a01dc019164e00e45a78013168e009455c8c6b137e21244de8ccd136a334c0e8834515d6283c01d81ff1af60ca4065811900fa1a54211841b11b234fc0f580bb0bb6192c4fc407d8d22345a01dc039169e026c5a9402580722d3c0098b4700322c9c5758b53004a00ec3d3860f136a26ec4df8b511cce212403e8b01074202dc049835715a600e45a78013168e283c18688451c524e141f9819d05ca) (q (ReplayFast.packedGroup 6 0x1fdc0118015002e0174010826501ea26840ef80251332316403486cf190e00fc06a8f6f100901a602e8015002e008c012899d12262684010826503be2c945688b1301ea2cec1088e63088e01ac6e3874d1bf9009656889a1162609940ef830d004a24543a680d50e222fe43848d5d00d636447268ba12269008e00b826506b2102c40e84910159005e00a805d0042099407a82bb002e01bc0118b2500d2077c1c88ab70ade257c4b48c891092250c7e38b3b0ae22b42011c06f004201f436b8055111e008c2a082d4804701f436b80210a92008a03ec56700420d3c2c38c8305aa209a037d0170576005c00a8021164a01bc10f4015802a001a035c64f13420d6c132891113ca037406b8b95081e37ac89e83a71b210056016805d04f615dc132801f069e2e044d08015007e3fa432788a1056601543d895f91f15005600a802104ca03d415d8827002e3ea43348b2a80bb01741a7802100d6099407a803b0cc1017603e80210076005413280f50f960eec05e88031ede01ac052942d00ba04245768543015502f6035802115aa099407a803b002a0c3403e83bb00ba0d0408489db13c2223442483eb15da0e2c3528d9103fe096c1138c1d1a3a0f4ca7940a580760054010807d1672099407a83bb0f9601740358ad50682284c34680a516ae3f9ca16830d13b627744f08df31cce2124422879907d60fc48d7927b09b20e440e38a9d0d0a564c10040a5a16a3514367803b002a008403e826501ea0eec3e5806b15aa017441380a503aa2c5c31e83b280fb008402e810900fa02f485b8f3b15d902f6010806b15aa017403e8f49162e00ec00a826501ea3f9c72b88c115da276c0ff8c5302d501f613280f5004200ec00a83bb0f9601740358ad50682284c5aa807d16ae1c7c7f3830d1cae276c4ee89e11be6399c4248c2b108a1e641f891af0fd613ec0e3882e80fb0084576802100ba042480b8b55007600540358ad50a821e046c48b590a9233ac2a591b708de357467a9131183a0c4c676405d80422aec03e825700ba02b636b887b000d017601080ad1672017455d807d04ae2c5c13280f516ae00ec22780150f960eec7f3942d1bbe276c5ac8df304ce1b7422e8c86815b01f40108abb1be20b1a03ec03b004201f4132849e80fb01f404ac549000d01f613280f5004200ec00a805d157602b44d0835b012a2b5459c80bd0182244403e40c18f962c5c72783bb16520c345098b550f0235c45ac8007018624cc49c893d18b230d41548bd91cce3acc72b8fd10dca02243c2874d107a23244498ba1051644d466887a10d0204bc06088648187001c18687d10ab215742ea817d0196030c72b874d2ad21fa419240c393b627747568e670dca247c060c52b21d902f613280f5077635145aa8d7116b202de7f48006815b0b1404ac05d00422aec05e80211576017413280f51f362074330405d80ba008455d82bb002e2ca42d8835d0076289202ec02115760aec00b8b2915da22dc2d8802104ca051c0708fa700aa1a9495b81368043008400b87d1012a005413280f50f4a00b402e8ae7058a039c9188b2b0b3a16cc39290af0e9a29341398b2680bb008400b802d15ce00b40108017159e099407a8391012a00541dd87c70fa202b418c81db156a0d040a0830d16560fac4758c891e2a017459740ad805a008400b8acf04ca03d43e88095002a02b419f8341156a16dc0ac8d0b00aa2cbc0a282c50042005c016809504ca0acc59340ad8042005c0168acf0042005c04a826501ea0e4400a83bb0f8e05046858b2b165e1f3400340a58b5a03a204dc1f91579025e13c8288812700ec00c407d807e001a037c8270077007c003403982ce001a016c543000d00965688fdf1625008e05282ba803703d45854019802a2dea009c7551269001e575802515a60c3400c8039169e0d0c3d589bb192601f43fb802300362d440038b4900262c0404b8093016e031455c40138742479406083cb17c235ac0ff803b04b5001e0038ab90d1a004c5a38039169e009456983430f5626fc424807d0046006c5a880931f8e2c041c5814d23c9001e01c8b4f004a2b4c03e802d1696006459383430f5626fc42489b3191a26ec5f189b518ca008c003879d069a166419281ff071602b4ad5402580fa008c01c8b4f00322c9c00d8b51000e1e7c3ce8a0f005a47c41a592fd169607fc1928b4907421e9c9398423160226d44dd89bf0836334c5f18eb1004a0ed41b683b9066e0cd40778227231e07d44328394804b00e45a78013168e01f40168b4b00322c9c01192fd16921e9c003879d00362d448f881ff06960c941d08589137e21244de8e45136632344dd8e671ba62c54037838b2b56085c5488a0f01360d1455c85b9166e255406183ef0f1e198c01286648187070c77d8deb295d026e01c8b4f00262d1c03e802d16960064593802325fa2d243d389bf109226cc64689bb17c626d4632834b064a0e2c8f881ff2b56001c3ce80ad11e20fb203ec0070072004c00d807d16a1008e01c801300362d44003802300fb2d4c414817080df0e8489a873b0b11008e0658039169e004c5a38019000e00b40118ab9293e0d140e88c6b137a333408c80ef00de2b4c03e833908de490a037c34b18de01bc11b840f018501f618e8be101262c02011c0cb0046037403e801900362d440038ad3061a) (ReplayFast.packedGroup 6 0x1c9c44442cb82be0e0a164c2e100290b1e25d8706858b0d1455742bd86a2056215dce57013a2bfa15cc15f19210ade42280e88567025c5fe42ad96be0eec5814287838e0a1a155cc510d390a9e5818ab31cad0a967b08afe8547266c1da89852b92492a150c15f070d0a7e01d80d4844301bc6b68220852b083414a429b81aa1fca14cc34315c108de2a0818d00b608dc1e94295846e29ec19c827503760bb41ea42938cfa1d646264287839a265a142c761129d0a0e0df870c84f726a421e42398472189a13cc1c904ef48fc0de40bf8ebe02fa0e7c773039d08d638381bf00f508ae34a869d0d060ad40c342118a4e1d74717890683eb057c62581bc839f072438340998eae3c6a005c1cf0e2208d4115821f0192034c04a80990076006438b81db0fea002c00d8255015900e621b853909ea07d4108838902ca00e40e290d91aa1002e3e480930e9e1a14061865301c2395c4ed89d913ba37cc46689851cce3d3418b8315015a031489a84370a7213d42ca89a32b2612b4005883b0dfa24c445982850a6208a67df82308133026410f80c9046a09dc150822884ef1c441158095013209dc13c81bd260202b213cd45d1b161a8c0de82451b8e22440fe42778da21aa40de8215015909b60ed87f484bf09140de41ad906a24b204cc235013214dc10f80c904561c440d680ad2b0610dc12ec1c109e906b610f825d01910266388822b043e08d4064809504ee02640d681bd09320914136827903b602843fa818504bd09e6122826d0932076c05087f506fa4b640fe8535223906b613b81ad037909de06180c509ee02642aa80d301261a143a78f4d089e2f8c74189dd0c2609e400c827703b604243fa80c12696395c339801b0a6a4b6213cce2d015909de3a78685089e3a0c7a6897f119e16040d38be313ba1f2476280bb1fa22182139d155014104160d7833d0ce604142b280c084cf05f448f4265869a27c2126c9cd13b60932131c2771281098600e8cea84bb076c11a425b83aa077403d425783c2077c0e2425583b630b2128c23f1789092612492d6812f0b7c04b424f8a82030a11ac03b0e22087c06a823501910936487920e84931fc40f192d8848f0254061409b870e3b6c04d42438742492c650949f064a0ca41a58d5c848318cc6cb423b8bb630a211ac0ad0fe244d40f187ee839f00b405e41cb839e072c250422f967e1c545a1422b81a61c4c03e4229903e2572112cb3f0e262cea111c3d3018e0ce210fc71501a50866392807d05fa01ca10bc6850ec63132109c3970b95084635386ad0dbe26e2107c7a7136a31948d5420b8f2613643cc42098b6a013c251911f0a7214dc17492d9135501864ce844a80bf018402f41b1801206c202ec5df00b908162c494cc82bb01e484c40058e2a0012003c15d000d08062fd800683f7173c003415f82be001a0b2c165000d07de2e6800683eb12e400341e38bf2001a0f0c62d000d077e314800683bb17cc00341db8be2001a0eac5ef000d07262618006838312d400341bf897a001a0decb93000d06e63e880090fbd06d63e880091c65017e02f824c8363143c06441ad803a1e0a0d1c2fb154104b6004812c832b4f640644191868e3482000c00104b900a60148a08830f009c4fc4183a75a030a0b9cf67003101b61a6806c82e31b44252408b86ae022a0b5cd1901c1059e98f80d282c7101424340f781ee00220acc04f02b102862e98006806f3ddc19f8345155e05845748bd301422b94027803b15f2056457880370f4d056636c8158814305840508ae882c30d1455785b91eed02862bb8bd31b5a2bc45d18f77067e3234050857e82b308fc33c82131c2e3af20abd4a70126034c03e8ee30f924f6c5fe41538f96200a0a8c009132a032200ac015149d053600a89e8828f005414f4101802a04020a2c0150df5050e00a909a827f00540b9413b802a134a019c015006504de00a8b90825f0054ac74127802a381a08cc015277d043e00a940a821700547ae4107802a28da07ac0150b7503ce00a835e81e3005441240e9802a2b72073c01516b5038600a8a2281ab005441440d3802a2dca064c01516f1031600a8b1e818700545a040c1802a170205ec015166102b600a8af48157005456140a5802a1ba2049c01516d901f600a8b6480df0054375406baafe001a034c5d90fbe38644e689c703a2072c6d18c8f18b2307c2ad857f209a3a24430405d8732073c70c40259c16065200fc4090d5900260048fa5003e412a004c007003e090c004854f02ce0a74012870f1fe63b1a012c009003e090c2a78167004a3fd42e8923e808307fcad54025803e090c00480410a9e059c14e85d1152a0092020c01500321f0c5bc4025804a007c121800902ca153c0b3879d00ba1f0c3d389bb1b962f8c0ff86271eb6089c421800300822dba02ec025003e090c004874d0a9e059c3ce8b7d00e24e6c34381ff022500fe00a84be804b2d9c3e18e708013002400f824317262ffc7f98f348013007c121800909861c1437f838927e60a0a004c01f048600942e98b93053a1c340048c4a804b007c1218ffb1725008e3888b7115c22ddc7b389bb1cce5482010c23f11fd005600a855500420b1200ac01501922b9a010c007003e193c13280f50042198400ac0150595005e06e8f0a802b02543d28093069e00542f68006802b))))) (q (q (q (ReplayFast.packedGroup 6 0xc9e4cb87eb0f250c7e72f9505105e0c6e3f584e4816b00b45888b2b164a19bc72980b5165a0c643ba877305df07840e241f98f4e26cc64689b519a61d343ae87fd017e20bc05a82e9160a2bfc4ff8afb0842329ca82904d0fd60bba05ac2e915f900be000802d016a07e46868e571002023401741f98e6a1d34384870728f641e40fc81bc816b000405a831b0f4e26ec4d98be318b2395c4008807160a1e743098319012a567a18dc001016a0c6c04a86530fa21e9c4da89bb1366334c6328e6718b2395c40087cf005e076c0138a03162646c44fe831d02da2e546168ae4863b13944cb8729050b019c3cc40278f9e1e742108bd71a9e374ca8285e90e52009c142431b805a2cac04a802d16222c943d389bb13662f8c62c8e530cde201c59686130633076c17482ff8eea1dcc0e28165014206fc37f92da816b025405a42f38f9600ba067c6530c46033c51a426f8fd6052e29889970f3502d6016800102961d743ab874d0f4e26d44dd89b3137e31946848c59109202d450b8b1916760ba417c8b05017e3dcc179844722120f7c99680ef275209ba179cb6121121b3411f806e816b0004016814b0f4e26cc62c87570e9a02d40cb82e905f22cf41798ae926a60bee0de806f14c90be63108eb3019f3dcc01740b58f4e26ec68489b518ca334c016875f0eba1d5c3a686ed0ca61f4405f883911ee214417480b506860d1402482f9084212143c4852b1802353c8118a8f10be033c2f442f996362b34572828ba6a6338c0dd82f2816b231441787a7137e21244d989b511a63194669816b23521fac17c8afb0f960aa431d806508460a2c68b80b50d290be647b88a5137e21244dd8e67136a334c6b98d4f202217a434191dd0a560bc6714820682bb1f2c0ae42ef90be353a0a5cb2b012a052a167c74d05d1052e5888a070eba1d3437686530fa22c943d389b5136626fc62c884903b60ba457e87cb1d6602fc177823500ee05b40a58343068a2b3c55a806d15cd052e669814b059e18ea11acb950469052e47b88f511a61e84340885f0966052c031852b0e4e107c2f38894829708f431d814b06e10bbe03c873d2b062b9a174ca5703eb049c0df92d903ea01ea173cf6503790b5e6e381bc824f2ffc0de408d8e6a09b413b81bf25b10006329802d0002162409380d316ee2c745848b2f29761e9c4d989bf18b221244008fd11f7632e40468a5d15b60d0c186938507e246bc1c6900d1e261e1420e820f113a4bac0e9426fa35215e46ec863a811b034c3d389b318b226fc42489bb1a1226d44698cd3143e2d8c0ae826f15b60d0c186808d01b109be59f8b6310021d3411f85b902ce036480683f10f1a1e2c92a8d4f088e525a0aec42119723f4475995051a2e022441e882f0fd623248088d4f222e02d63d080b510bd049e04a826f164600640008127005a2cd43d389b3191a26ec6498e67161e28ac0878b450d62057438c909705ae0a64570830d1f7e149c17380f9076e20e441e8c430b963f2423d950485cf1e9c4dd8e67108a1c444df8849270a0b6e1c5826c85af1b4c2e18af882bb2d140ae80188337066c735426f812a09ba165c6d30a6611a417d825084df0004093875104de002c00d8e5713ba399c15b80c501861d4400d8e5713b637cc7a68093005a4c3c0de426f805a000409387510f4e26cc62c8ed70cde1d442c487a7136631643ff91cd035226ec733909707761c647e889ff15fe393c41e8ae30b9605b4a8281bd19221044980415d8e9a06f4022c01d048a371c9748447197a01141ef4127800200b40ae8095024d05763d389b519a609bc4d98c59136a334c76b8751239a530487c866e826314c47df412b935a090a079c67f07421ea46e489b303fe3164191849b05ed000604a80f3000202b2079c00115f200043d389bb17c650140008af3005a1e9c4d98c5903b605746df8613239a0ed43a880011376399c0de930f048a3aec19a80f3026204ac33985231f7e2b2215ccc910fd20b2a159c1bd03b61afc64887e902be03761c1942503be1264050400182ba00b400080190186293406280d301ba024c22782211c76377a0f9d1770155037606987c900160e8412a82210e8254ac650930f076a357c074400182ba07cc0878b45005a1e9c4dd8e6716462cd45bb83a104aa08843888741192254ac00981e5261e35ac14c8687019603741888d1700022b1a0f9c15d0f4e26ec5f181f3294e0acc3ce87c9163a56945b542b38f4e26cc62c83a11f760ed41c18221857209520f9c02d0f4e26ec73389b30742057412a81f30e221d0464887c902be2c745978b3f2a56397c0f2930f1ad62b6c06580dd108a345c560875f0003104c0008cce83e700b43d389b318b20e840ed82550e8232440af952b1942026c6b583b50646343c40082d70c261d3499b8dc70a2a02820aec02d024e1e9c4da89bb19a62f8c0f983a102ba26dc249810f27fe08840ff832323ca076c6168f53069a0b62110c6971ba613320f9c1270f4e26d466981f2822f36fc8e68751022e06a4159412780fa002c06980c50032050c06180bd00661f2487c8a4d0422440c093897319a623cc310817d18da266c272415d83b60e8401682db1ea60e843fa824305b20c948f2815d06960cb411042db869a0c8c0de8905041a01ba16cd5b5293e451a16bc13901810b561db910c859f) (ReplayFast.packedGroup 6 0x2da458787130cfe1e9c6d9836b136a26ec4d9831519a62614733944d1b52106c4a088a3125204342988753011d04360b48e290616081a015c0230b12000408b89b7294e00ac070800b01a601f4049801b0776395c6b883f513b627746f988cd087e04ec04cc315062e10b2015c09900562d8a04cd4a7013229fc584409988ea194c389810d1a1a16247dd83dd0132536a08bc0230b12000423a86b1022e03840698a4d00fa050c061801b0776395c6338d7113b603a464788cd062a0c5c6718aab1109045e0118001022e0894016845b0e2216240b587a7136a26cc4df8c6518b2307c4248fd11d6609b4417838b02662d8ca6091cc82671c4c3f594bb23524e140998166826b106c51e411780460004329802d0b12045c50f8b2f16c62cfc58494bb0f4e26d44dd89b3137e343c6328e6718b2307c15488490c4243f441e812b02ce0d0c099c2bd15b504ae45291a90c76019421191ab05e20aaa08bc1170057530401541178ea211d4086858906860d1408b8acb15a227dc56781058776041208bcd0d022b395c15e8ab0821b1d443d4856d23fe45344da84fd09aa14c44c28929123a246c26741058cfe1e9c68791b5136a26cc310861f062a0c5c6698c590d2a395c20d8769147903ce22a8231116a2432066c02d076a04aa011c095004649441b080ad00932be4577947d0f4e26d44dd89b3130a399c62c879306162bcc020c7c91b660dac0f58116804700b408680230016034c00c8a4d00fa024c02480e900820952024c7c91ae20a8ca9040419d7201241d080cc8047095408683a1005a3ae40208b7716d2008c6d981ff019b4794191835705b101060868001005a1c441d08475019a2cfc59d8b3d01e60cfc0208322819b529c75c87110ca603341da83bf077a492c161807b09961e9c4dd8e670f221e4c1ee831114890336a538653019a1e9c4da89bb136631947338c590f221e4c4fe91b123560c1452240cd936e0e8459581050b0a16344ed8ead0199043612a83a1000200b4086801900fa04cc1da924b26a60452099c0d31ae2009c074410d805a3ae40ed8711074200040868b7716d22d143d38db3136a26ec4d981ff19a6399c64691e50646299c16c8133027204d4208835715c238a429186730946184c5cd410d805a076c1d08001004e04341da924b022b357417b8322821b1c44000802714ea1e9c4dd89b3137e399c62c8849239a2b6c4228343061a38a43a683f10a46070c0de82451b8e041c22386730c263ee2082cbd100e22b3a03fc92904dd009e36c840c80030414013801900fe00b4000810d048d036e1d08c2d01b60452086c0930eae031439a844f011a09b41798c8700360e2c7278e51014a0eec72b862104963a644ed89d91be6234c77286bb06de0b745564105800201fc0138735011a02b4059c1db039e09b4ac183a9074e06fc7c681f103c202847ed81b71d7501fe04a8027005a0064000807f076a0eec00d8f231422090c056407f805a009c05e80c5018601f409b801901c2194c3e8807f01261d5c729902912f21ca43938c650ab2099c2ae407f804e000400c80ad03b600bc00d82f3253601fc1c587e9226a0ea41d381cf037e0a0c11a93a304fe1d340e28e5703c2276405088d302920dca03fc2fb0b1a012610681bc805f076c0174027812a057c0168027166a2c8c3d389bf109226cc64689bb1a1226d46328a2b0002194c5a2807f16e20a34725844f034e3764082860d1cba541423e8481016604342ea85272102265c1c58879109a225c02481d306860fca082c105076a009c5a28b230f4e26cc646800102be01fc5b88e4b01de1cd420890790d4e029413894c8820b009c5a2802d166a2c8c3d389b518ca26ec684800102be01fc5b8844f1bb226cc6468e4b051a069c39a89bf10922f8c5158653020a1044a3d860d1cba541423e84810e0e02cc08685d50a4e1d34840899712a6268c1c5868907de20d444d4105804e00040af807f0e6a41e435380a504362be203fc02d166a1e9c4da8c6500fe0ed404682930c1a397406585d5168a2be439a81cf2b0606f40df8045042a09ac98081f10b32533c27581048527023439a841120f2076c89e81bf174901fe0168b350f4e26fc424808d190e1b4c5709385071601fc57c415f804e00b45b48b3516461e9c4dd8be31a1226d4669815f16e219140fcc67d12a1057e0138095005a00f43d389b518ca18340658af9037a0914548806f11cd00be149802e823f0b9459a8a2b168a541407c887f105e1fac7c040b58742047a017ca57063208d40f081df074a057c76d81c4804f025400080270e6a00bc1de83bb077e1bb4329802d0fa21e9c4dd89b3137e399c6498c59109202346438aff15f6397c3c2883901122274621898d016a09b41c581f90d620aec12580a483f31a3458386d315960d0c18688451f92082c1f98733008e105a05ac7350e9a1d5c3838709160e51ec88486cd20f20afc5434027800200bc04a83bd07760efc1da802d0f4e26d44dd89b318ca399c5f18c5903f202d40138b0515fe27fc18f8afa804f00b401381db15ca090e1d0824317e25522013c9b3136a334c63289bb1cce0ba45f18f231422009c59d829316c202744228711185a2bba149c7750ee60bbc17f402798b2194c3e880270ffe184c18c8cf7063e188c1498b3c863f108418f432b905e)) (q (ReplayFast.packedGroup 6 0x2e457c8cd30696190420884230b9622bc1188db903b61c4409d958280e301c4186815e809b006451584750ca601e4a8291a901122be420883b5076e0c3441c8ae110a24d4c0268b71200a308c56384470b6a01b40278e7880f30c7439384e480932c3c00c802d168a2cd43d389bf109226cc64689bb1cce26d46698a2b000211d43298fad00922dc43ad807915c20c34044808107720fc40cf819a81130e3c1f9817502f234fa040c82f026e019403f40798ca62c3c0248b7100322cd43d389bf109226d46328a2b00f20ee48d480b915f219f46328cd30ca61f441a586410846076c48f9277035501e6125865300922dc43ad8019168a2cd43d389b3191a3eb43a689bf109226f466689bb1cce26d46328cd314561bb423a8395107220bc4288089009a047c208842300fe05b48028b9515f22b1c2da806d009e180c29c82c709ea128c031c4b708e5012600c8b45166a1e9c4d98c8d1f5a1d344df8849136a319451586ed0fa21ac431f8ae1061a012443f876f077206744c987e1235208f43f580808093006459a87a7136a2be44df88491376324c6328a2b076e0b8c16a901d235248841c581ff0652032c3068d3f0846247a017c0170046012457c40178046000423a8653005e0bcc03180e100fa030c00d80171cae276c4ec89dd1be6399c03c833f011e02b4074830d108a1e6410587110166024c33e89a321c6564c46c8531062e06b2047ce5713ba399c4ed8df31d5a276403e80e108ea092c04380930cfa000c4d1805f2b26236418a8317108220ec45189291166081c1188c0f060a0ec2043c6d9004101e6031802f0036005c72b89e110922774733802d00fa0384179800108ea194c0478079010e059a047c01b1cae278442489dd1cce0eec074830d108a0fac38882da80f3395c4f0884913b637cc4ec80c300fa03841258079012619f400189a30132236203cc24b191e368c75683bb018602f407086d9047e0af436481a7088e15ec30f883d105e022200bc063018600bc01180010ca61d343ab875d0ebe024c03c89db13ba27847338849011e0cfc056863f01d20d040558017172a02ca047cc8f1b46006c1dd802d017a01f407084750c7e02b4074830d07d646bc1c5808f034e0d3400b83231aba4aaa047c82f00fe1fac8d5879a80f3008c3ab80930e9a00040ed808f015a01e41d4863f17e203a41a080aa811f1d7c3ae82f91072310c00d8f730c260eec3ab874d03b6008c04980010c7e02b40748079061a06f41d481e51b8e091411986c7020e123433981c3035e4d3c1f881ff11da22348c14089914a46a43f5863b00ca4a12031c02f0002023c179806329823172031c02d020a018c53f8afe80c711d40168d0d02d60bcc329866f1cae0be47e889070f4e2c1c41e8089105e26d44dd867d114a22cc4948cd31cce2f8c35b88d9021a04cc0318130820b041457f8e5713b6331c0c187a918d60cfc0ac8ab6820b343417984750ca619bc72b82f90ffe20044ff861f077a20bc3d3884d125226d44dd89bd18ca399c666831b00c614c47df8799159601341ee90050229023e0178001005a023c5958b3b2566343458294c10e9a0be405f8b61142e1e9c4df8849020a08f49c2863f15ad04163d389b518ca2d84082820f02d218fca7f408f805e008c000808f26121e9c4d98c59005a416c3d389bb1cce26d4669816b05e611d432982f9176a187c0ed87570ebe02fc45280cf15e20d0c1a2810d15b22afc0b6950500da2e54208813a819f02fc452861f0ebe1ff43d389bf109226ec73389b518ca334c8d4810c811f1d340178001011e04ac3d48c5b019d04ae1a1863f15a1033e57f83bb0ebe1d743a682f30f5226fc42480cf15fe0eec806863f0f89023e68682f9005a000401180bf114a1d7c3ae81db02d61d3423a8653011e1e9c4da89bb19a6399c095810d02da01e416282bd1eed043641789290fd6052c211820f021a1a7203ccb95046a01e4ac1412b8002023c17c87a7137e21244dd8e67136a31943af875d105e24a405f88dd03b600b40b5874d000211d432987d10c7e06f40f28dc7048a111c36381071f72123430987fd0ce646a493b81c3029604ac8e880650735043634a86830219023e0168afd1ee6184c0478343068a2b3c15e8ab4811f0eec0ed874d0f5226ec4df8e67109249dc31f8acf037a0c34714824507e2148c0838d78805f00bc04780ac834f07cc0614167877a0c148d7879302bf1ca40a4c20b050904de41e882f0b961fac2118f80822f0ef41828c15235e082c46f402f811e00bc577410589ba4782017c08f022e041401187a7136a26ec4d989bf1cce2f8c4248ae918b23194669800108ea194c016816b13fa00bc09b879d0f9e052419f82c515e23ddc35a95930006111c18e82272a0a10441044149805e076c016816b000211d43298af12b260c740b691a92a0a2e541da84111e4601ec09dc539027306fc27a413798b227f46328c1f1fa2022441788b312520c6c03195050a621e447df868f11b23d44099c1ef0461045e016808f15cd0416011808f005e4102047c02300930e840ed82550092552438082a08093095439e81f480470254011402b88ca18ba011c023005a00ac57c80ad00922f3453f8b0480932bcc2c4871300922b9c57489fb020900ae0118589000211d4329802d005600645158b77166a) (q (ReplayFast.packedGroup 6 0x404010802b001a2c5a010c75f0eba1d345aa912d1652284c3588b390f4e3acc4d98795105e3234486893100421faca82842108361e0422b863f0af62b541a180ce80431e9c4dd8e67136a31940068b170c7e2b540918e28801b35cc2ea929b15d9002e00080d502020084073800b01a629343e480290126011400685770092276c4ec89dd1be6261473380fb1dfa211468982531772292470881ed07fa03ca026cffd0afa175c84e40499cae0122006c0d30016039c061809f018a003405640458042034c0148093000204043e48a4d001600b405e80e700fa172412980450aee01344ed89d91d5a37cc4c28a671c223bf4157890911ea46e2026c02d000204040108029008a034c52687c91f76395c00d80cd0159011603e80d301261a1400580e7018605343f693ed02ae0c3c88189d913be07b41858e45009900a6000810100422934014804513ba399c027800b108a0b2c074404f808a277473389db191e00a400081010042293400580c3029a15ec2238845170603a2022c04500510126011801a80530004080802101a62934005802d028601f402489db13b227744ef8ead1cce39146de80e90f92261437986f5017a039c2e480c514ce1a5c38c80130f22106c0f484f9009a098461280b1028a00a430e8ffc809b1f2405e80e7018605342778ffd11b202ec01440498042034c00080e7020237fc12340458002035401180950049010638c804080732f4433740218002008404a802f9a1a009608082a7040a37fc1524021812a0082011d2d704920804648402180020354011820103c64b643f880230baa0084000802500f60b3496c83291bce48da011c0010046009608080371f8651f45e98cd4804700041d0829a80430004080802d165e2ca40548b24802f03e41f282e50591003606987c900161d5c00680e9108a266c4cc898518b203ec74a8e5704fe0ed4925801a8003025400040158da237b2000c015000200b400b80230042013c01280190036024c17983bb0eae20044ee89e11cce21240568735067e00340748341061a02ac3cc80ff0a4601dc30184372a9241e498084f507160c8425d83ef295e070c09e4025805a000400a8023002e0084027802515f241040174025805a013c39a833f001a0bf407f80770c0614e421b930109ea475425d94af0676068c5ee4021804200640058a4d0036395c4ee8e67015a003415b40218042009457c94a7005f3434a964025801a0a641a18d0d1db9003636f92fd043638c40c78f2919220032010c33f0da200847bb82fd0c6e03fc03b860a8047005c00a800100461cd403680db1eee02b2011c017067e005401180250159008e00b80150002008c3bf80391f861e9c4d98c59005e2be201cc33f004b0e8419182210135008e19f86d1004224147bb82fd007214e41324017802a00040128019002e0bcc022873503b609b401191350159011600c801b0776030c070800b01a629348e689db13b227744f089851cce212402280930d0a03ec42288cd01d202b41b3808b1c620fac1f680ab226a325c2658286808b01240564017802a02340128019002a000400b877f01a629343e4800b005e2774733884501d22e7405640398da20e8431b952b0c16056c5f8805102e1009600a80010072009439a81db04da008c89a8af8804b00e40268b0f005a2cd45a287ab136632344dd8be31cce28ac00084750ca62ddc2c4802519fa2dc43428bb925da30bc4d18719062a0c5c0318857060a0c348f7402580722ddc026802d166a2d143d589bb1cce26d46328a2b002a000423a86530da22be402c863715c22844305816d075200943a68fbf173e01c403340258da240cc362804514ee117c0eb8155004901360168039166a2d1400a804d000101b639a86df1d920762026c7ab136632344dd8be31cce28ac23a8653011a005c5bb8cfd16e21a145dc8c2f0e3201340314067a356019a031c7ab137e21244d98c8d1376399c4da8c6504161e640a48531235224a407c82e1105d01361868ae1173a2be201cc04d002a00e439a8001005a076c1368023226a013c3d489b318b24104a96404f83b61cd4011826d0da2114c7909049227a062c0de81f71b8a12240b18672809b005404680398072013459f8aff0ea24b3a026c01500720bcc00086530f5626d44dd89b3130a399c5f18c59183e0be47e8882f107a24a446288f5009a529c7dd8e572976536c34292ed13461adc38c8d7503de0a22026c04915e611d43a891cd076a013476e830d1f7e082c298404d8da214cc5c182511ab20bd422f8181018d012636881bd042a306c28e40398002005400b877f294e1ea44dd89b31cce316401787c91f860e8412a8e31060500be00b81db0d7e3eec1da82b9185a09b41d192d90a7210dc12e8038802f0acc00b40238a7210dc09c401784da0e742294015812a008c000802d002e006459a8b690f4e26d400a833f15f20a641a28ac70b6a0af4027806d16e2180c29c873b0cfa190420884f5094612ec0314015805e005c00c8b69168a1e9c4d98c8d13762f8c7338023009200544f380ef00e23efc570804d16e219f4617407189f613f47dc404d99c62be200ac023002e2da40178049161e00640168b350f4e26fc42489bd199a26ec5f18e67136a3194515800108ea194c026819701060ee48d4807115c2123c5b880150cfa) (ReplayFast.packedGroup 6 0xdc8a08148808f00ec08c40238e6e008a01bc7af137a33344dd8c93136a32241408047006e05dc0dc817902fa064201bc9b318b20954023827104de172c4d98c591376324c05f883d1e9604dc01b426f8f5626f4666862104dd0a06396830901320ad47af42778e72096a138c72b0a56090c26d92ea84df4164133426d8e5a1e4c158809882a718841e1815280230f240084269812a019603280bc84c70594664422f838a119c25440098012098a06cc00901b10846004821080030004117415180020542133c0091a1d0986000826880bb002402e4075801201d212ec009065d0966004848a84ab00244834091801202420a0c0090281051e000814684a30024528424980120aa2121c0091c4108d6004853c84670024a99412d800204b2114c00906c506ce00481b2822300240884225801222e2110c0092aa9083e00093988413000452042078012499a102c00911a9080e0048eb2840300247e84129800204a20d8c001036107de0008a2883eb0024516413f800204fa0f9c009236907c60048bbe83df002470e41e58002110a0f1c0012ab1076e000950c83b300243124195800206520ebc0091f75074e000944a839700044c841bf800225620dbc001262d06b6000828083570004a8b41a78002574a0d2c0092b35068e004887c833b00246ba419b800217da0cbc00122d900fe000803e8233000408c41938002157a0c7c001280d062e00086388303002466a41758002523a0b8c009285905b6004943e82cf0004a0d4163800252fa0afc0012861056e00491a082af0024753415580122e1a0a5c0091a8105160048ed4827b002492b413b8012307a09cc00910a904de00490fa82670024912413180124032095c0092425048e00489c8823f002489f41178012325a08ac0091971043600488ca820b002476640ff8012327207dc00911ad03de0048cd881e7002462f40f18002289a077c0091001039600080f081b700045ba40c98002032206ac00115ed033e0008ac4819b000459940c780022dba05dc00116b902de0008b7c816b000459040b380022d0a058c00906e902be004836e8153002437e40a780022d9a04fc0090fb5026e00486f4813300243ee408f80022b7a046c0011619022600487310fba0ad434b408180120c5c08888810f2a20f449188570962100a03cc00116ce2dd4a03812d123a36fc8e682df0a06133c0d48a6c80e3073c1014029805a02b4573802915dd01263448228805300a401d80011e8100a601d800115ee2be43928029067e0b147bb834302b22b943d384211ae626d4a8285e119a63224024402980022bdc3928af90f5226d44dd89b3191226147338c591ac23c1c571838b005201b60de8ee1053a0394a12402980522be2034c0090f5626ec73389b518ca26cc60f80671f3a0132032c0010012006407380c9029a01a406140638bc2171a030ca9b0b2a483c170888080a300243108d0f034a3ad2026c0090f5626cc6468c5902220472024c22b1e0d01160e780a708da0b5a004c001001101065828afd1a9e2bea01bc2e105d500a6579947d24a20102000c03b0001008e0df827680430d3448281bc801b0efc1de813680173cd40de400180c602b400080d500160034010874d015e00dc3d489b318b2040472b802315c5008639a87ef1866064c384870705822fbc03d400d80c62bbc3e8802d00020404005800d00c600dc57680d5004201243d489b519a633dc4de8e45136631644dd8e67198e3fb40148577008a187430d87a91376399c7f689b318b2395c4da8cd319ee26fc42489bd1c8a2f8c5789615272e30ac02f8117026e20f43ca8051121a14bc1579504809300dc3d489b318b20122010c001020200340319040801b002c00080d5005a003401080af0fce00dc36886d30f5219844dd8e67009a1d340118e7a809b1cd43848707137251ec83c40219a1a02540104045900e0f847fe83bf077a14a419540218002008400680450016035401480b715dd00a6005800101aa04043d38cc7016e00a43d389bb1cce3fb44da8c65196226f47228e9b100e3ff41df83bd065500a630d852907c1008600680450016000406a8101016e00dc04a874d016e1e9c4d98c8d0d6200842e2844705ad00863d389b518ca32c44de8e450ebe1d7474d80210e5200a2010c7a7137a39144da8c6519623a6c7fe89b3191a334c663875f0eba01b41df87fb105e1e54026890d15d201942bd8061004248ca036c7a7137e21244de8e45136a334c3af875d10061f3c95191dd03960962031c00b0002035405b40518396013e4318664808b0034005800101aa040401680450093025459286170ffe03dc5734045805a2cac006800b0002040402287a70ebe1d743a68a070fa226ec4de89bf1cce3914424802b16221844024897b0e521c9c3c583fb03962f0433287fd02fe0fba024c9bd1c8a26ec684874d0a5e4e444bd8acf017e08fc2dc88f70d9a2ad422381d11d0a44dc46885eb0ffa05fc6a54045964a185c7b982cf15f900a639387890396198a010c3ff17b50036005800101aa00340578aec801b0004080912d005a2ca40058b550f4e26d44dd89b318ca399c62c800d10020ab401080b515d900868968c5910020ed479187ff0c260efc7e88a1316720c7c60f807902da08d403d81e305fd00363a6800116aa00b4594800b01aa)))) (q (q (ReplayFast.packedGroup 6 0x2401680d900de0a6406f8757012a4b443d381ef02d626d44dd89b30c3e32247338c5903b2020409b401f80de0d0c2b940098052001c00f802f00120cfc10d91b6805f00a40048007003e0cfc020823f26a6338c65e831303760f54176804300a603f413a802f250207fc25481948087001c00f8041067e021a020c3450251007e014801f0b720af411f935319c632f418980ed0d9900be0148007067e30143d389b5005e010200fc0290012010c10d808b1c62066c0af86ad003e10f2021c009049609840d685b903ca05ac0218089016d058e0ea81df038202820aecb29164a2f446ce40438f4e26cc6468c59137626d4669815d014e010c06340a38f4e322c04c40438cfa010a044c7a7136a32246328cd3136608cc0ae8b7116d2326433e80a3011209240c3415d99a633dc0a9cc59191204ec0a98478822b0d0c0304103811e0d1c06740df86862b6206cc343159d023611b802880df0d0c047406195aa0f5c567404380c207ca004c029000e0cfc11b4007807600a4003806f0012010c04780df016e02340b180e5012a1ebc4d989bf18b2212472b8f73239a4e143a6819701b60e2c022802d04ee0072037c009000e037c05a80b70f5226fc42489b318b226ec68489b5130a234c66980a7011a03c403c86ed005a03340b18e571ee605743a680b301fa023c037830d0d8a0fc4223819f1cc6036207ec029069608fc67185b926be014c14a810281bf002406f8007016e02c406d87a9136631640b191cc81bf001c05387a9136a02dc4d98c59011a43f44df88491376399c0788009004e023c01680cd02c63dcc1869385022a0fc48d7819f107a20bc11e87eb084638a426b8a8e81ab061405040258ed203ba003c03b0012001c012802d0f5226cc62c89bb1cce26d464480e501fa037c04f809901aa17541c5801d1ace1d448e683d91c3500760148095022e06f4892801d048a35ac5f8855103120304380867b0cea144497440fd8052002401287a9137e21244d98c59136a3224388819901fa0b440ba946f0fb20eec9c28edc81fb00240038025005a1c44072811701f904d6119804c822f00a404a8045037a2fb4135801d260207840d7827a81fb002438880070f5226cc62c8101012a01143a6816681c7010c01440df9a7a08d203dc03715b50056523900b17a231ec61e8014804b0094003802d18e201065238cd3191202646b38391160a19fc020403d807a2faa01ccc571801009601d87a9136a26cc6698c8918b206940128711180202640bf809500f600b401c8b0f15fa2bfc582957902f101ee0048007007601ce04a802e804b00ec3d489b5191226cc62c8c65004a0254016814f00722c3c57e8aff160a55e40c840398f5226d4644803912862da201cc7a9136a32246b083910e4a530403940258076001c0048025005f0a2c0144025839e00a49a98ce327e6576a00ac4210455001e01d8009005e037c00a87a91366316408b89b5191205d4632814f05a200e42f180fd1ee6184c2ea86d1004a001c0e580a0804b0054004802f01be04d43d489b318b226d4632814f022e322416881750072178c07e80250ca611d40718f06800f00a438881bf0d5210dc217821d042a001c03d4135805200bc0218008802b002400a802e822f0024058802e81fb002401780df022e2c3a058c0290da206f4122821524923cb42a8402f807600b407e8095016200ba07ec02d012a03f43d489b519a6322460080d50f5226d46448243013205fc4d98c591ac2045e57e8aff027a05e207ec009004e1c447f580fd07221c9410c94c116d1009e013802881fb00a400481cf069a05ec9f983d501fa097c19c40e3872605fc3d589b318b226d44c280e30ea236fc8e6836504b1038e5978b3f00d22b6a058ca470246359c05894b281ab358458740b18f5626d4632814f136632246b08c5915fa2bfc58282f92af204ec0fa400980760022041c7a9191605b2004c009018e02dc0b180f28013020c5b88a2b161e04041c886530f52419c4da89bb136626fc64488d317c632344248d6119be0b5404a872b168a045c4d1802d166a178c1698cc51186002437887a10d1202bc058884101f2068481d89e7134d020e0718a1b160e536c06a88e3012a2cf409a8b2d0f5226d44d981a3027601346448c59010611e209ac65311c60e442aa87a920ce048c0d1816481c7025401687a9136a26cc6328c8918b2053c09a80e315fe08840bb4135a0b619ba099d1550ced03ee08e878525be0242071c3bb01e5035658394db16ae0e440718133051d02b6188806681031d5c1364061849219f45f19593062e0444abe83c100c204d40404075921620bc03a4029815a03547bb82c50b722ba43d389b5137626cc6448e6718b203ec0144191829605e6100804c81ab00b404a8ae900762be43d489b318b208044da8c8901aa27ec5738177829604f402640fb80762be412a80d513f603ec299874d1e9609b40168ae703b2243a0b2c72b0bc9002e0b283c9001503ee01d80fb0159058610089fd04aa20f207dc0fb15f1045e3da835502f2172a07dc0d5005a03ec0b08af115d227ec8208ae70f4e00d408b89b51366322462c81d9026f243c7a540fb805a27ec578904115ce1ea401a80f3077a26d44dd89b31912399c5f18c5903b2052c48786af01f606cc0f88c43009104660168268817f) (ReplayFast.packedGroup 6 0x26fc42489bb1cce2b5c959830d006a02fa00ac009025206ac08081d1044a024407b820100ae01d2002c03b002a092c004805b148e26dc00b8041000a1ea404182431b920e641cb89b30bc2061c0f5810c802b03f4046400596c22da40028b628013002400a801f007201bc3d489bb1cce074c3a680070346002401d80950412083c01080db0da21cdc0224039802a002400f80e3018e022c05a87a71376399c524824b0076025405b80b300a2027200fc009014e0054084803b016e0254059802d019a00fc4da89bb136604ec6698c65130a399c6498be318b201e4100820310721e144288c43129e007c037808f03a60c3471481b723563f2402593911ae6408c0be85e8803f03ec003824b0086007c11f80a51bd208bc116401f802a002410480c7231e56ac0f38230802b002400a8007034603ec01d80b7003e01bc04787a9137626cc7338be318b2080404a80b30276080c3ca893100ee0024059803b016e132c003820902a23efc30b80230a6211d40c9401f80121c4400a801f019a04842288188803f037c0034015801200b406680a701e2042401d80b700aa01bc04787a9061a26ec4d98c9318b2080404a80b30276080c41c882f10a21faca8284210d265632004c007001200e407d80a5002a068c0de813702f20914a31815f024a0dec0b14015800e002405280fb002a00e401d80950ca601c400f80531ce21a1c14c8b45145605cc18689b502d2028c1888c651912047c1c590230196054a029c01f002a00b4029816b0f4e028c4da89b318ca322462c8c8d0276469c0ec808680a7025459d8a0b03064b4456881b5061a26d44dd89b3137e17842f18c891cce31644249579108a38a4100875d04ba243c09883f0803f005401c802d0076194c50380d9159e2cac59a87a9048626d44dd8c891cce0264abc838514a50056004800701da067c125802d007605640ba83b507921e9c03889b51366028c6698c651912316404f817f00a600f400a80ee8013002400f80fb01460e2c0af8137037900be59e8b45000a2cfa00bcb2d166a00145974009805a002400f80950072194c01d81e5035a05ac3d389b51376334c6448e671a122f8c0448e7111621a1c0fc81b88013005c00f8008802f00ec01c802f0496007c04a865303ca06b40b587a7014626d44dd8cd318ca399c6848be3234e005c0448e71116207e4226839707c6019c3cd40898f4e26d464481d9003e028c63291a71366323462c813b010f04441008300802f00ec04a81e50f4e26d464481d9003e028c63291a7137e21244d98c8d19a6001c1b08311010e39c445880170cfa326405c815503d6061a043c01f01461e9c4da8c65234e26cc6468c59022208041cb811c803f001c00f81a3010e1c4404a80390076008ca368089086e0702043c01f0e22025400380ed03360484045819902f61ab40658411086251ec3d380d7136a26ec91f8c6517c61574249401f80aa025401d802d03ca06b47b4816b0f4e007c4da89b3191231640a582030e5a080408e405580b6062a004c009034100e602a80fb000e00e403bc1bd026e09140af81fd06f20cd201cc00700aa029403b802d010e0a7c0df810100c21e9c4da89bb1366334c6448e6718b200e403880a31d3e53f40bf811501ea2ca41008397009903d630b80ff20c60efc1cb8b8c80e31c44038818a814b0f240c24077805a015407d8007033e05d40bb85b91bd208fc3d383b507960f244d98101038a316413380ef1f5e1d343a881390d9a4f942338043295d015602a8095000e0a7c0df8101005a06ec0d787a7136631640b889b518ca053c4dd8e67191201847f38b2916720d0c1de826d02690156003829f012a06fc0dd81af020200b403080550f4e26d44dd8c891cce073a02ac095005a03ec003829f037e06ec0d181af039601dc218843700aa03d405291750322035a0e7c8bd20b621120e5c095000e0a7c0df81bb0e22070601481bc837f0f2c7b58e39030a1a820d7c02d035d06ee080802d012a06b40d583d703c906e62268228835f001c07681a10242022c0cc838b02f6028c10387110d5a1c54a3d843127ca48fc06b4029a60200a20d2ce310051068e132802883432754014408b811600a20cfcc050051066e3f1802880b30164014419993e200a206bc0d70051065e8db802883233a040144189a5fa00a20c2cf8b0051060663b802882f720c40144179a65e00a20bbcce3005105d69a9802882cf48ec0144165a47a00a20afc3230051054e1928028826f08540144121843600a2089c20d005103f61a5802881f70d3401440ed86ae00a2010c02100510226014802d0f4e26d4632814f137e21244d98c8d18b232243298109000e0994011808901de16146a6814b06860c1c07d8b3d022203b207dc76d009a4c52044c7a7136a31940a789bb17c632244d983bf01da3bc41a1808881db316459e8b2d16d604ec0fa8723072e0262044c3bf077a1e9c4da8c65029e26fc42489bb17c632244d980ed029602245899315167e060410b862281db2c445928a33281e254a06fc0290242197a044c13b01f501860308ad080b7001c029c1bd008700a41068112805f016c01440078076001a004c38b0145001e003800905fa0a64037802d01b200bc0218053010f09040144053a5a21e9c0b589b502a626ca021c009000e0d0c565402f800e)) (q (ReplayFast.packedGroup 6 0x2c019801b00321c9407480950186055c108816f0bc2178c1c8907d04fa0812006c0070002000c016801b003201f4392800b01d203941dd894307220c348e189cf13a605043a68e6710920d0471483ef0156148c0e1802b00ca41f42da811a801700ec003800d0015003e0038001025e05d2005c00700e6009c003c03b0002000c0028093001e00643ab802d017a00d40088361000e087c0698253001603a407e8121034a05941c584cb0132051c12689c71be631642ca80ef03da0efc04b400b80060004003821f005a02f404980190eae002a003c011005a001c00781bd026e064408586268023000c00280010032024c00380c5005a00d405e8757003604fc1c883bb1cae17842f189db13b202542be8c8f1be6234c061828d089e187c3108e990d7620bc16e80ae800f00ec000800f012600643ab802d017a001c02c80e900170c34422899b1332322462c8003000a0004049875703b200d48bf83990b96058412340078002000c01680bd0016194c04980190eae11d40078711043e1cb402c80e9000e00040118279025e0042003c001000600141868019003604fc1c883bb1cae178c00389dd13c22264733884902920fac1f780850521002e23a80130006000400c80e7017a005400588bc802b00040028003012600d405e80e70eae003c346872b012a030c0a68d9d00ba276c3578da31be6240c43b91c08027000c00080e7012600643ab800f00b203a418680131dea093a009c4390e2200a40c6400f8002011a005c9c718b2274472280950006000405e80e70bb20064061814d00ca0f6c07f40098002006407380650716000400180bd0bb222f441f89cf076a26241c0827f0135001e00180050bc2178c2e5400580020382001c0c9000300ec00280090002033c01680cd016e03c400180e3011e040c3d689b5137626cc4df8c651cce31644248201061a008406d820f239a36fc7df8719041622ec00f85ca800b00040638009019e02dc001800706c231ac4da89bb136626147338be318b20884104815103620ed400280db03c6076c34287190a0e22ac46288f5229202a41fe819c800b00540034001800a0004001800905fa0cfc0908196800b000419f80030012001c17e8121034a05941c5843b1e2e028a000c02500121ea44de8ccd000627cc4df8849136632344dd8e67136a322404a8001158e2ddc5a2802d166a052ca368013062200140e380f910d60fc4065830d03122b82000c00f004a000c01680e5000e025400481bd026e091407581fd052e2f1436880c10002096c12b86710cea138c13940018006003c01287a9136631640168007037a091409b81fd052e2f1436880e3012a00244de8ccd13e626ec73389b519120574361814b00022ce45ac82030276002c0024001801200046ff807b158100060008fdd167d0096001800f0043001c00bc1bd048a0602007c7a91376399c4da8c8918ca025400b8cb1001e00bc1198021021e51b40808cfd08ea4534188865304da019a010c7a9136a319465889b318b232240eb813b202604f4487400f812a002400b87a9136a319465889bf109226cc64689bb1cce32240108b71158e2d1419881d9027a15f42e58009158e000c003802302ce0694570830d00220ed41e383c907e207140e38279072a1c440074021812a005c3d489b30042002462c8abf167a0cc409d90130406080409e8d5480431ea44da8c65196226cc62c89bb17c6399c644814b04420764040875701e607bc2be85cb121e22b445d81b3009207c200bc021005a005a010d0db0006001c0168b2d01e60ed400ac0230023059c0354005905e20f439082430246178410940038076002400280cf014e001c1b080b718d626d44dd89b319a626147338c590006036c0058195041e063c096891d1b7e1c64008400b877a0092001c0050012033c053802d019a0d1463589b519a626ec7338be3136631644de8ccd0006002c32980b7040226fc4248c6501e20054047830d012a02cc09d8203105e252c00f87eb1c5246ac2f48d7300fd007e0e691a707e50056003800d803e06f2001c0b701e2031c104867d000606cc0d8822700be0ed400681cd01a232ca005c005016e00b40668009019e31ac4d98c590402001c4df8849137a39144dd8e67136a31941a280a701e202ec0fb822502b620bc01080370016023c00a8fc6806f08040ad8225107a03bc1f8830b0f1a013a010c0f104123fb411d8326802307a447d400b876a05d2002c03b000a00b43d389b51912002c128816d071600444dd8e67012a001c2ea800901ca06f4122803701ba00c40fd91551d76008433a94250a26041a01bc101034e018478487511b79008607281328017001c002800b014600561c5806c8017001c002800b00e1004600280110029007e0898238802b08fc003800901fa05dc0ba83c924fa088a008c005005a1e9c4d98c59136a334c00380fd047e05dc0ba8de900220ed40e2846b19ea4dd43a680ef004e00f2002c03b001204a4002809503ca1e9c4da89bb136626f44df8cc719a631946448e671a123164722884919ee00b40d6823305fa0054329801f15c22da45b88f6920e248740568e28803f002409480050f4e26d46328c890466334c67b801f15b204f401b8068803f1e9c4da8c65191208cc4d98c590442007cabc804c803f1e9c4d98c590256) (q (ReplayFast.packedGroup 3 0x1282004c00b001a000c00880070002004c04a8019149a050c0168009017a01f40bb8175001e0ed40ef883f239a319c2ea89db095a0284756803121f20af406240138016003400180010036006452690ae8023002c00080d2801b002c0018001043d002e003800d002e002a006c03b0006000400c801b0022003407283bb0722000400180070032002c0168117037a1c448928137048a32bc0ee81fd0c26007438180d480230004001801b07220462006c0070162002e01d8001001a002c09780070ee60724093400b8002001c001800b01d20c3403e82e70e9a2fb41318144801b00040018005005a02f403e800d018a) (ReplayFast.packedGroup 2 0x1d800b000e000400180050022003400480e301d2006452681bd026e09140fe827f061a2114082866d13360e5c1cc8c89130a09647214009801600040088003000a050c03e8019149a00b405e809501860024074830d1ae2018c0a2866d077a06a41cb83990c3e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  intro h26 h32 h44 h45 h52 h56 h58 h59 h64 h91 h105 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3233 u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z849,Z3912,Z849,Z849⟩,(R u1 Z1659 1),Z2368⟩,⟨⟨(R u7 Z287 7),Z3432,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1006,Z3991,Z1006,Z1006⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2496 57)⟩,⟨⟨(R u91 Z512 91),Z3633,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u32 Z1168 32),(R Z4081 u45 45),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1971 7),Z2730⟩,⟨⟨(R u70 Z661 70),Z3792,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z2854 u120 120)⟩⟩,⟨⟨⟨Z35,Z3296,Z35,Z35⟩,⟨Z894,Z3930,Z894,Z894⟩,Z1707,Z2401⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3479,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1846,Z2580⟩,⟨⟨Z554,Z3668,Z554,Z554⟩,⟨Z1312,Z4111,Z1312,Z1312⟩,Z2005,Z2761⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1514,Z2257,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3331,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z935 91),Z3951,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1743,Z2424⟩,⟨⟨(R u65 Z399 65),Z3515,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4027,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1890,Z2627⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,⟨(R u32 Z1392 32),Z4129,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u121 (R u105 Z2093 105) 121),Z2797⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,Z1549,Z2273,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3384,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u52 52),Z3969,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1777,(R Z2459 u64 64)⟩,⟨⟨Z463,Z3606,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1926,Z2693⟩,⟨⟨Z618,Z3760,Z618,Z618⟩,⟨Z1428,Z4147,Z1428,Z1428⟩,(R (R Z2143 u44 44) u58 58),Z2817⟩,⟨⟨(R Z790 u96 96),Z3886,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1595 32),Z2346,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3237 u59 59),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z870 u26 26),Z3918,(R Z870 u26 26),(R Z870 u26 26)⟩,(R u105 (R u65 Z1675 65) 105),Z2374⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3437,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z3995,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1827,(R u57 Z2503 57)⟩,⟨⟨Z527,Z3644,Z527,Z527⟩,⟨(R u56 Z1176 56),Z4085,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u7 Z1977 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3806,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2200 105),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3315 u96 96) u120 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z3936,Z899,Z899⟩,Z1718,Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3495,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4013,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1850,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z558,Z3689,Z558,Z558⟩,⟨(R (R Z1320 u89 89) u122 122),Z4115,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u56 Z2019 56),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z706 7),Z3835,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1526,Z2261,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3339,Z162,Z162⟩,⟨Z947,Z3957,Z947,Z947⟩,Z1748,Z2430⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3524,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1099 70),(R Z4032 u26 26),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1901 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z580,Z3724,Z580,Z580⟩,⟨(R (R Z1399 u26 26) u27 27),(R Z4133 u45 45),(R (R Z1399 u26 26) u27 27),(R (R Z1399 u26 26) u27 27)⟩,(R u121 (R u105 Z2102 105) 121),(R Z2803 u120 120)⟩,⟨⟨Z746,Z3874,Z746,Z746⟩,(R u91 Z1572 91),(R u105 Z2309 105),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3390,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3975,Z986,Z986⟩,Z1786,Z2468⟩,⟨⟨Z471,Z3614,Z471,Z471⟩,⟨(R u71 Z1139 71),(R Z4053 u26 26),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1941 70),(R Z2698 u120 120)⟩,⟨⟨(R Z627 u69 69),Z3764,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1438,Z4152,Z1438,Z1438⟩,(R u105 Z2150 105),Z2821⟩,⟨⟨(R u1 Z798 1),Z3898,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1608 32),(R Z2353 u45 45),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3257,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,(R Z3922 u45 45),Z876,Z876⟩,Z1693,Z2381⟩,⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z3999,Z1035,Z1035⟩,Z1834,Z2551⟩,⟨⟨Z532,Z3653,Z532,Z532⟩,⟨(R (R Z1214 u96 96) u120 120),Z4102,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨(R u70 Z677 70),Z3818,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1485 32),(R Z2221 u123 123),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3319,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z919 u27 27),Z3941,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1725,Z2414⟩,⟨⟨Z368,Z3501,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4018,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1876 u5 5) u45 45),Z2594⟩,⟨⟨Z563,Z3696,Z563,Z563⟩,⟨(R u91 Z1356 91),Z4120,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2033,Z2771⟩,⟨⟨(R u71 Z720 71),Z3854,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1531 u96 96),Z2265,Z3095⟩⟩,⟨⟨⟨Z188,Z3353,Z188,Z188⟩,⟨Z954,(R Z3961 u45 45),Z954,Z954⟩,Z1760,Z2434⟩,⟨⟨Z434,Z3540,Z434,Z434⟩,⟨Z1105,Z4038,Z1105,Z1105⟩,(R u6 Z1914 6),Z2676⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3749,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u91 Z1409 91),(R Z4138 u45 45),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u121 (R u105 Z2109 105) 121),(R u56 Z2808 56)⟩,⟨⟨(R u32 Z758 32),Z3878,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u91 Z1578 91),(R u105 Z2320 105),Z3158⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z3979,Z992,Z992⟩,Z1796,Z2482⟩,⟨⟨Z478,Z3618,Z478,Z478⟩,⟨(R u71 Z1148 71),(R Z4057 u26 26),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1950 70),Z2707⟩,⟨⟨(R u6 Z641 6),Z3780,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1451,Z4157,Z1451,Z1451⟩,Z2158,Z2843⟩,⟨⟨(R u1 Z809 1),Z3902,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 Z1612 32) u64 64),Z2358,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3261 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3926,Z884,Z884⟩,Z1699,Z2389⟩,⟨⟨(R u71 Z312 71),Z3470,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4003,Z1043,Z1043⟩,Z1839,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3660,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1237 u26 26) u27 27),Z4106,(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,(R u71 Z2000 71),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z688 7),Z3826,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1497 32),Z2253,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3324,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3945,Z928,Z928⟩,Z1733,Z2419⟩,⟨⟨(R u1 Z379 1),Z3509,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),(R Z4023 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1883,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z569,Z3712,Z569,Z569⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4124,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,Z2048,Z2786⟩,⟨⟨(R u71 Z727 71),Z3861,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1537 32),Z2269,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3965,Z972,Z972⟩,Z1772,Z2444⟩,⟨⟨Z453,Z3591,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1921 6),Z2683⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,⟨Z1416,Z4142,Z1416,Z1416⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u56 Z2812 56)⟩,⟨⟨Z772,Z3882,Z772,Z772⟩,(R u32 Z1589 32),Z2341,Z3178⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3422,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,(R Z3983 u26 26),Z1001,Z1001⟩,Z1806,Z2486⟩,⟨⟨(R Z500 u27 27),Z3625,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1155 71),(R Z4062 u26 26),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1962 7),Z2724⟩,⟨⟨(R u6 Z648 6),Z3786,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1456,Z4165,Z1456,Z1456⟩,Z2188,Z2847⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),Z2363,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3234 u59 59) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z852,Z3915,Z852,Z852⟩,(R Z1661 u41 41),Z2369⟩,⟨⟨(R u7 Z295 7),Z3433,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3992,Z1013,Z1013⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨(R u91 Z516 91),Z3635,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u56 Z1170 56),Z4082,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u7 Z1973 7),Z2736⟩,⟨⟨(R u70 Z664 70),Z3801,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3302,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3933,Z896,Z896⟩,Z1710,(R Z2404 u45 45)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3488,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1847,Z2583⟩,⟨⟨Z555,Z3670,Z555,Z555⟩,⟨(R (R Z1317 u89 89) u122 122),Z4112,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2011,Z2762⟩,⟨⟨(R u7 Z701 7),Z3831,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,Z2258,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3333,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3952,Z937,Z937⟩,Z1744,Z2425⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3517,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1093 70),Z4029,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1892,Z2630⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,⟨(R u32 Z1393 32),Z4130,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u121 (R u105 Z2096 105) 121),(R Z2800 u120 120)⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,Z1550,(R u105 Z2303 105),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3385,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u52 52),Z3970,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1778,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z466,Z3610,Z466,Z466⟩,⟨(R u7 Z1129 7),(R Z4049 u26 26),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1935 70),(R Z2694 u120 120)⟩,⟨⟨Z619,Z3761,Z619,Z619⟩,⟨Z1429,Z4148,Z1429,Z1429⟩,(R u105 Z2144 105),Z2818⟩,⟨⟨(R Z791 u96 96),Z3895,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1598 32),Z2348,(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3245,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3919,Z872,Z872⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨(R u71 Z301 71),Z3439,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z3996,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1828,(R u57 Z2505 57)⟩,⟨⟨Z528,Z3645,Z528,Z528⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4087,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3808,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R u105 Z2209 105),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3316 u96 96) u120 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3937,Z902,Z902⟩,Z1720,Z2411⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3496,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z4014,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1851,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z559,Z3690,Z559,Z559⟩,⟨(R Z1321 u122 122),Z4116,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u56 Z2023 56),(R u56 Z2767 56)⟩,⟨⟨Z709,Z3837,Z709,Z709⟩,(R Z1528 u96 96),Z2262,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z163,Z3341,Z163,Z163⟩,⟨Z951,Z3958,Z951,Z951⟩,Z1751,Z2431⟩,⟨⟨Z421,Z3528,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4034,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1905,(R Z2645 u123 123)⟩,⟨⟨Z586,Z3742,Z586,Z586⟩,⟨(R u91 Z1403 91),(R Z4134 u45 45),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u121 (R u105 Z2104 105) 121),(R Z2805 u120 120)⟩,⟨⟨(R u32 Z749 32),Z3875,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u91 Z1573 91),Z2311,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3405,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z3976,Z987,Z987⟩,Z1789,Z2470⟩,⟨⟨Z472,Z3615,Z472,Z472⟩,⟨(R u71 Z1142 71),(R (R Z4054 u26 26) u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1944 70),(R Z2699 u120 120)⟩,⟨⟨(R Z628 u69 69),Z3775,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1439,Z4153,Z1439,Z1439⟩,(R u105 Z2152 105),Z2823⟩,⟨⟨(R u1 Z800 1),Z3899,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 Z1609 32) u64 64),(R Z2354 u45 45),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3258 u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3923,Z878,Z878⟩,Z1695,Z2382⟩,⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4000,Z1037,Z1037⟩,Z1835,Z2560⟩,⟨⟨Z533,Z3654,Z533,Z533⟩,⟨(R (R Z1215 u96 96) u120 120),Z4103,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u71 Z1994 71),(R u56 Z2754 56)⟩,⟨⟨(R u70 Z679 70),Z3820,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2250,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨(R Z924 u27 27),Z3942,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1727,Z2415⟩,⟨⟨(R u1 Z370 1),Z3505,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4020,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1878 u5 5) u45 45),Z2613⟩,⟨⟨Z565,Z3707,Z565,Z565⟩,⟨(R u91 Z1365 91),Z4121,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2038,Z2778⟩,⟨⟨(R u71 Z721 71),Z3858,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1533 u96 96),Z2266,Z3096⟩⟩,⟨⟨⟨Z189,Z3372,Z189,Z189⟩,⟨Z956,(R Z3962 u45 45),Z956,Z956⟩,Z1763,Z2435⟩,⟨⟨(R Z442 u26 26),Z3560,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨Z1110,(R Z4039 u45 45),Z1110,Z1110⟩,(R u6 Z1915 6),Z2677⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3750,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R u91 Z1410 91),(R Z4139 u45 45),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u105 Z2112 105),(R u56 Z2809 56)⟩,⟨⟨Z761,Z3879,Z761,Z761⟩,(R u91 Z1579 91),(R Z2326 u125 125),Z3166⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3413,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z993,Z3980,Z993,Z993⟩,Z1798,Z2483⟩,⟨⟨Z481,Z3619,Z481,Z481⟩,⟨(R u71 Z1150 71),(R Z4058 u26 26),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1951 70),Z2721⟩,⟨⟨(R u6 Z642 6),Z3782,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1452,Z4159,Z1452,Z1452⟩,Z2161,Z2844⟩,⟨⟨(R u1 Z811 1),Z3903,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1613 32) u64 64),Z2359,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3263 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3927,Z886,Z886⟩,Z1701,Z2390⟩,⟨⟨(R u71 Z313 71),Z3471,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4004,Z1045,Z1045⟩,Z1840,(R Z2566 u58 58)⟩,⟨⟨(R Z551 u44 44),Z3661,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1306,Z4107,Z1306,Z1306⟩,(R u71 Z2002 71),Z2758⟩,⟨⟨(R u7 Z691 7),Z3827,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1506 u26 26),Z2254,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3325,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z929 91),Z3946,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1736,Z2420⟩,⟨⟨(R u1 Z382 1),Z3510,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,Z4024,Z1079,Z1079⟩,Z1884,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z572,Z3713,Z572,Z572⟩,⟨(R (R u91 Z1373 91) u123 123),Z4125,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R Z2060 u120 120),Z2787⟩,⟨⟨(R u71 Z729 71),Z3862,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1538 32),Z2270,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z973 u52 52),Z3966,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1773,Z2450⟩,⟨⟨Z457,Z3598,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1923 6),Z2687⟩,⟨⟨Z612,Z3757,Z612,Z612⟩,⟨Z1417,Z4144,Z1417,Z1417⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u56 Z2813 56)⟩,⟨⟨Z778,Z3883,Z778,Z778⟩,(R u32 Z1590 32),Z2342,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3424,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,(R Z3984 u26 26),Z1002,Z1002⟩,Z1812,Z2487⟩,⟨⟨(R u91 Z503 91),Z3627,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1156 71),Z4078,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),Z2725⟩,⟨⟨(R u6 Z650 6),Z3787,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1457,Z4166,Z1457,Z1457⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2849⟩,⟨⟨(R u65 Z830 65),(R Z3907 u26 26),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1650 1),Z2365,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3235 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3916,Z858,Z858⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨(R u7 Z296 7),Z3434,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3993,Z1019,Z1019⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2499 57)⟩,⟨⟨(R u91 Z519 91),Z3641,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4083,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R u7 Z1974 7),Z2742⟩,⟨⟨(R u70 Z667 70),Z3803,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R u105 Z2197 105),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3312 u96 96) u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3934,Z897,Z897⟩,Z1715,(R Z2406 u45 45)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3489,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4011,Z1057,Z1057⟩,Z1848,Z2586⟩,⟨⟨Z556,Z3672,Z556,Z556⟩,⟨(R (R Z1318 u89 89) u122 122),Z4113,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2016,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z703 7),Z3832,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2259,Z3052⟩⟩,⟨⟨⟨Z141,Z3335,Z141,Z141⟩,⟨(R u91 Z939 91),Z3955,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1745,Z2427⟩,⟨⟨(R u65 Z405 65),Z3519,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4030,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1895,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z578,Z3721,Z578,Z578⟩,⟨(R u32 Z1394 32),Z4131,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u121 (R u105 Z2098 105) 121),(R Z2801 u120 120)⟩,⟨⟨(R u32 Z742 32),Z3870,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1560 u27 27),Z2304,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3386,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3973,Z979,Z979⟩,Z1780,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z468,Z3611,Z468,Z468⟩,⟨(R u7 Z1130 7),(R Z4051 u26 26),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1938 70),(R Z2695 u120 120)⟩,⟨⟨Z622,Z3762,Z622,Z622⟩,⟨Z1430,Z4150,Z1430,Z1430⟩,(R u105 Z2145 105),Z2819⟩,⟨⟨Z792,Z3896,Z792,Z792⟩,(R u32 Z1599 32),(R Z2351 u45 45),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3246,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3920,Z873,Z873⟩,(R u105 (R u65 Z1681 65) 105),Z2379⟩,⟨⟨(R u71 Z302 71),Z3441,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1029 u5 5),(R Z3997 u45 45),(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1831,Z2541⟩,⟨⟨Z529,Z3651,Z529,Z529⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4088,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u71 Z1988 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3816,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1483 32),(R u105 Z2211 105),(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3317,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3938,Z905,Z905⟩,Z1721,Z2412⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4015,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z560,Z3691,Z560,Z560⟩,⟨(R u91 Z1353 91),Z4117,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u56 Z2025 56),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z714 71),Z3839,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1529 u96 96),Z2263,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z164,Z3351,Z164,Z164⟩,⟨Z952,Z3959,Z952,Z952⟩,Z1752,Z2432⟩,⟨⟨Z425,Z3531,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4036,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1909 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z592,Z3743,Z592,Z592⟩,⟨(R u91 Z1404 91),(R Z4135 u45 45),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u121 (R u105 Z2106 105) 121),Z2806⟩,⟨⟨(R u32 Z751 32),Z3876,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1575,(R u105 Z2313 105),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3408,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z3977,Z990,Z990⟩,Z1794,Z2471⟩,⟨⟨Z473,Z3616,Z473,Z473⟩,⟨(R u71 Z1144 71),(R Z4055 u26 26),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1947 70),Z2700⟩,⟨⟨Z633,Z3776,Z633,Z633⟩,⟨Z1443,Z4155,Z1443,Z1443⟩,Z2154,Z2824⟩,⟨⟨(R u1 Z804 1),Z3900,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 Z1610 32) u64 64),Z2356,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3259 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3924,Z880,Z880⟩,Z1696,Z2387⟩,⟨⟨(R u71 Z310 71),Z3463,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4001,Z1039,Z1039⟩,Z1836,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z538,Z3656,Z538,Z538⟩,⟨(R u57 Z1234 57),(R Z4104 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1997 71),(R u56 Z2755 56)⟩,⟨⟨Z682,Z3823,Z682,Z682⟩,Z1491,Z2251,(R u56 (R Z2882 u52 52) 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3943,Z925,Z925⟩,Z1730,Z2416⟩,⟨⟨(R u1 Z373 1),Z3506,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4021,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1880,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z567,Z3708,Z567,Z567⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4122,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,Z2039,Z2784⟩,⟨⟨(R u71 Z723 71),Z3859,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2267,Z3097⟩⟩,⟨⟨⟨Z190,Z3373,Z190,Z190⟩,⟨Z957,Z3963,Z957,Z957⟩,Z1768,Z2437⟩,⟨⟨(R Z446 u26 26),Z3583,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u7 Z1113 7),Z4040,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1918 6),Z2681⟩,⟨⟨Z607,Z3752,Z607,Z607⟩,⟨(R u91 Z1411 91),Z4140,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2117,(R u56 Z2810 56)⟩,⟨⟨Z766,Z3880,Z766,Z766⟩,(R Z1584 u96 96),Z2329,Z3167⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3981,Z998,Z998⟩,Z1799,Z2484⟩,⟨⟨Z487,Z3620,Z487,Z487⟩,⟨(R u71 Z1152 71),(R Z4060 u26 26),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1952,Z2722⟩,⟨⟨(R u6 Z644 6),Z3783,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1453,Z4160,Z1453,Z1453⟩,(R Z2169 u122 122),Z2845⟩,⟨⟨Z814,Z3904,Z814,Z814⟩,Z1640,Z2361,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3291,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3928,Z889,Z889⟩,Z1704,Z2392⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4005,Z1048,Z1048⟩,Z1841,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3663,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1307,Z4108,Z1307,Z1307⟩,(R u71 Z2003 71),Z2759⟩,⟨⟨(R u7 Z694 7),Z3828,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1512,Z2255,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3327,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,(R Z3947 u26 26),Z931,Z931⟩,Z1741,Z2421⟩,⟨⟨(R Z391 u41 41),Z3512,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1086 70),Z4025,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1886,(R Z2620 u59 59)⟩,⟨⟨Z574,Z3715,Z574,Z574⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4126,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R Z2061 u120 120),Z2788⟩,⟨⟨(R u71 Z730 71),Z3863,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1543 32),Z2271,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3380,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z974 u52 52),Z3967,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1774,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z459,Z3599,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4045,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1924 6),Z2688⟩,⟨⟨Z613,Z3758,Z613,Z613⟩,⟨Z1421,Z4145,Z1421,Z1421⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u56 Z2814 56)⟩,⟨⟨(R Z786 u96 96),Z3884,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1592 32),Z2343,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3425,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z3987,Z1003,Z1003⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2490 57)⟩,⟨⟨(R u91 Z506 91),Z3629,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1158,Z4079,Z1158,Z1158⟩,(R u7 Z1967 7),Z2726⟩,⟨⟨(R u6 Z651 6),Z3789,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1462,Z4167,Z1462,Z1462⟩,(R (R Z2192 u41 41) u44 44),Z2850⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3908 u26 26),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1653 1),Z2366,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3236 u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z866 u26 26),Z3917,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨(R u7 Z297 7),Z3436,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,Z1826,(R u57 Z2502 57)⟩,⟨⟨Z522,Z3642,Z522,Z522⟩,⟨(R u32 Z1174 32),Z4084,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1976 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3805,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2198 105),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3314 u96 96) u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3935,Z898,Z898⟩,Z1716,Z2409⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3491,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z4012,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1849,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z557,Z3675,Z557,Z557⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4114 u45 45),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u56 Z2017 56),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z704 7),Z3833,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1525,Z2260,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3337,Z161,Z161⟩,⟨(R u91 Z942 91),Z3956,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1746,Z2429⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3522,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1097 70),Z4031,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z579,Z3722,Z579,Z579⟩,⟨Z1395,(R Z4132 u45 45),Z1395,Z1395⟩,(R u121 (R u105 Z2100 105) 121),(R Z2802 u120 120)⟩,⟨⟨(R u32 Z745 32),Z3873,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u91 Z1571 91),(R u105 Z2307 105),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3388,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3974,Z981,Z981⟩,Z1784,Z2467⟩,⟨⟨Z469,Z3613,Z469,Z469⟩,⟨Z1132,(R Z4052 u26 26),Z1132,Z1132⟩,(R u70 Z1940 70),(R Z2696 u120 120)⟩,⟨⟨Z625,Z3763,Z625,Z625⟩,⟨Z1433,Z4151,Z1433,Z1433⟩,(R u105 Z2147 105),Z2820⟩,⟨⟨(R u1 Z795 1),Z3897,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1601 32),(R Z2352 u45 45),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3247,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,(R Z3921 u45 45),Z875,Z875⟩,(R u105 (R u65 Z1684 65) 105),Z2380⟩,⟨⟨(R u71 Z303 71),Z3443,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,(R Z3998 u45 45),Z1034,Z1034⟩,Z1833,Z2547⟩,⟨⟨Z530,Z3652,Z530,Z530⟩,⟨(R (R Z1213 u96 96) u120 120),Z4089,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u71 Z1991 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1484 32),Z2214,(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3318,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z3940,Z911,Z911⟩,Z1722,Z2413⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4016 u26 26),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1874 u5 5) u45 45),(R Z2593 u122 122)⟩,⟨⟨Z561,Z3692,Z561,Z561⟩,⟨(R u91 Z1354 91),Z4118,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u56 Z2028 56),Z2770⟩,⟨⟨(R u71 Z717 71),Z3840,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1530 u96 96),Z2264,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z187,Z3352,Z187,Z187⟩,⟨Z953,Z3960,Z953,Z953⟩,Z1754,Z2433⟩,⟨⟨Z428,Z3539,Z428,Z428⟩,⟨(R u70 Z1103 70),Z4037,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1912 6),Z2675⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1405 91),(R Z4137 u45 45),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u121 (R u105 Z2107 105) 121),(R u56 Z2807 56)⟩,⟨⟨(R u32 Z755 32),Z3877,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1576,(R u105 Z2315 105),(R Z3129 u45 45)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3410,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z991,Z3978,Z991,Z991⟩,Z1795,Z2473⟩,⟨⟨Z474,Z3617,Z474,Z474⟩,⟨(R u71 Z1146 71),(R Z4056 u26 26),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1949 70),Z2703⟩,⟨⟨(R u6 Z635 6),Z3778,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1450,Z4156,Z1450,Z1450⟩,Z2156,Z2832⟩,⟨⟨(R u1 Z806 1),Z3901,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1611 32) u64 64),Z2357,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3260 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3925,Z882,Z882⟩,Z1698,Z2388⟩,⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4002,Z1041,Z1041⟩,Z1837,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z539,Z3658,Z539,Z539⟩,⟨(R u57 Z1235 57),Z4105,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1999 71),(R u56 Z2756 56)⟩,⟨⟨Z686,Z3825,Z686,Z686⟩,(R u32 Z1496 32),Z2252,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3322,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z926 91),Z3944,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1731,Z2418⟩,⟨⟨(R u1 Z376 1),Z3508,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4022,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1881,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z568,Z3710,Z568,Z568⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z4123 u45 45),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,Z2042,Z2785⟩,⟨⟨(R u71 Z726 71),Z3860,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1536 32),Z2268,Z3098⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z3964,Z963,Z963⟩,Z1769,Z2439⟩,⟨⟨Z450,Z3589,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1920 6),Z2682⟩,⟨⟨Z609,Z3754,Z609,Z609⟩,⟨Z1415,Z4141,Z1415,Z1415⟩,Z2135,(R u56 Z2811 56)⟩,⟨⟨Z769,Z3881,Z769,Z769⟩,(R u32 Z1588 32),Z2340,Z3168⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,Z1800,Z2485⟩,⟨⟨(R Z495 u27 27),Z3623,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1153 71),(R Z4061 u26 26),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,Z2723⟩,⟨⟨(R u6 Z647 6),Z3784,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1454,Z4161,Z1454,Z1454⟩,Z2170,Z2846⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),Z2362,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3293,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3929,Z892,Z892⟩,Z1705,Z2399⟩,⟨⟨Z315,Z3475,Z315,Z315⟩,⟨(R Z1051 u69 69),Z4006,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1842,Z2579⟩,⟨⟨(R Z553 u44 44),Z3665,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1309,Z4110,Z1309,Z1309⟩,(R u71 Z2004 71),Z2760⟩,⟨⟨(R u7 Z695 7),Z3829,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1513,Z2256,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z933 91),(R Z3948 u26 26),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1742,Z2422⟩,⟨⟨(R u65 Z396 65),Z3514,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1889,Z2626⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,⟨Z1375,Z4127,Z1375,Z1375⟩,(R Z2062 u120 120),Z2796⟩,⟨⟨(R u71 Z732 71),Z3864,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1544 32),Z2272,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3382,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z975 u52 52),Z3968,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1775,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z460,Z3602,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1925 6),Z2689⟩,⟨⟨Z616,Z3759,Z616,Z616⟩,⟨(R Z1427 u96 96),Z4146,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R (R Z2142 u41 41) u58 58),(R u56 Z2815 56)⟩,⟨⟨(R Z789 u96 96),Z3885,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1593 32),Z2345,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3427,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3988,Z1004,Z1004⟩,(R Z1821 u44 44),(R u57 Z2493 57)⟩,⟨⟨(R u91 Z510 91),Z3632,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1163,Z4080,Z1163,Z1163⟩,(R u7 Z1968 7),Z2729⟩,⟨⟨(R u6 Z653 6),Z3791,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2853 u120 120)⟩,⟨⟨Z845,Z3911,Z845,Z845⟩,(R u1 Z1656 1),Z2367,(R (R Z3232 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
