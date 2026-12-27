import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2438054 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980484331) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 15704342533) (lf 3422904355) (lf 3422904355)) (lf 68723839311931) (lf 51132995624981)) (node (node (lf 253969) (lf 1071986469257216176) (lf 253969) (lf 253969)) (node (lf 3837174995301750308872) (lf 102264782405656) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9371810785588751483038) (lf 51133398294605)) (node (node (lf 99516339658901) (lf 3293443) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 138553095848026) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 999920078052524192)) (node (node (lf 4093878299) (lf 3211591) (lf 4093878299) (lf 4093878299)) (lf 828761849185206420) (lf 129207314800843) (lf 9076870068535266394310))) (node (node (node (lf 1597603) (lf 1957999) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 12482723847) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 990910679573102740)) (node (node (lf 1695903) (lf 68726792364093) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 125355600674856) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 121510733455517)) (node (node (lf 10671562903) (lf 3293455) (lf 10671562903) (lf 10671562903)) (lf 8781505959783715651750) (lf 12027736546106338197510) (lf 15772459235)) (node (node (lf 14832345237) (lf 3162463) (lf 14832345237) (lf 14832345237)) (lf 4362543145) (lf 14027432139) (lf 7047028777))) (node (node (node (lf 1122439) (lf 16040911023) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 16912449543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 5973385241)) (node (node (lf 5570207763) (lf 8523726942) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 14967070927)) (node (node (lf 101715631349911) (lf 3244321) (lf 101715631349911) (lf 101715631349911)) (lf 1466419) (lf 3837319124235667931144) (lf 486445941139456036)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 6375989323) (lf 59930565173291))) (node (node (node (lf 237573) (lf 16040927409) (lf 237573) (lf 237573)) (node (lf 127005338443943) (lf 14227767313) (lf 127005338443943) (lf 127005338443943)) (lf 4228341791) (lf 51133398278219)) (node (node (lf 46731190509587) (lf 17249067261) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 116561655005256) (lf 11611234469) (lf 11611234469)) (lf 46734143692867) (lf 17248805085)) (node (node (lf 10404369013426501156891) (lf 3326251) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1482805) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 106113677910169) (lf 12080021509) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559963) (lf 114912858317001) (lf 1071986469458690250)))) (node (node (node (node (lf 286739) (lf 130307900350669) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 17046683653) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 414379549934633028)) (node (node (lf 385031) (lf 811091) (lf 385031) (lf 385031)) (node (lf 101716168335497) (lf 119856968712216) (lf 101716168335497) (lf 101716168335497)) (lf 35738356260897) (lf 68725718605853)) (node (node (lf 6641530511650192507012) (lf 3211529) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 1153042465383121056)) (node (node (lf 6241394717) (lf 3195211) (lf 6241394717) (lf 6241394717)) (lf 4228276247) (lf 1053962173398221003) (lf 9076870068535266164902))) (node (node (node (lf 172037) (lf 69826438324303) (lf 172037) (lf 172037)) (node (lf 88255274414894044026257412) (lf 13422362631) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665325) (lf 16577667223)) (node (node (lf 139273) (lf 68726725247036) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 139649252048936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 16980353237)) (node (node (lf 18143619768341) (lf 3227925) (lf 18143619768341) (lf 18143619768341)) (lf 11215841098488869093392) (lf 127007486189767) (lf 15504007363)) (node (node (lf 2214846491) (lf 3293535) (lf 2214846491) (lf 2214846491)) (lf 466985) (lf 14027432133) (lf 15638257865))) (node (node (node (lf 1122313) (lf 131407411994831) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 14564368537)) (node (node (lf 3422773267) (lf 69826371108926) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (lf 5570617411) (lf 2089183)) (node (node (lf 6789122479188201341064) (lf 3195173) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 128106595147973) (lf 130307766132963)) (node (node (lf 12819095703) (lf 57349) (lf 12819095703) (lf 12819095703)) (lf 105565532881064) (lf 7449862223) (lf 495455339820105802))) (node (node (node (lf 630813) (lf 17248919785) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 15301640209) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8523341871) (lf 423388948615282714)) (node (node (lf 46732801155093) (lf 17249067201) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 128656283091016) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 14967054497)) (node (node (lf 102814874558611) (lf 3260721) (lf 102814874558611) (lf 102814874558611)) (lf 33538930286629) (lf 58829979639883) (lf 61029808365607)) (node (node (lf 10805813401) (lf 12885426181) (lf 10805813401) (lf 10805813401)) (lf 105015911276699) (lf 14027432137) (lf 1071985919098699946)))) (node (node (node (node (lf 1204357) (lf 16980484325) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1105937) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311925) (lf 414379549934518292)) (node (node (lf 9961593105864873607174) (lf 2023651) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 138548666662936) (lf 128105521160357) (lf 128105521160357)) (lf 292768064398032928) (lf 12839492372788972978204)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 8412670170696942895236) (lf 6778806339)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (lf 34088618967062) (lf 5167996997) (lf 57731273498697))) (node (node (node (lf 1220741) (lf 13503516619794991923246) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 14630469639) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 122060287819926)) (node (node (lf 1187977) (lf 140754468831452) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 116560312827956) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 139103053717709)) (node (node (lf 18143619751945) (lf 3227927) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783081) (lf 15503777987) (lf 1876069)) (node (node (lf 2080595991) (lf 3244397) (lf 2080595991) (lf 2080595991)) (lf 4362543157) (lf 15906480325) (lf 15638241449))) (node (node (node (lf 79791760605864921497911300) (lf 140203773452463) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244511) (lf 14564368585)) (node (node (lf 12013707411) (lf 140204310257855) (lf 12013707411) (lf 12013707411)) (node (lf 7315234859) (lf 109964048269376) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 14967070927)) (node (node (lf 7969822190145161576584) (lf 3211559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 128107668906181) (lf 125909316706469)) (node (node (lf 1318945) (lf 139269) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 14966972619) (lf 495454789460115498))) (node (node (node (lf 1679505) (lf 17248919729) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 15704342545) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117051) (lf 122610379350219)) (node (node (lf 83418980840616371454885892) (lf 2105537) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906349229) (lf 125358553464916) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 14832836817)) (node (node (lf 120407194820755) (lf 3277117) (lf 120407194820755) (lf 120407194820755)) (lf 252230719546621972) (lf 12175328519692063703115) (lf 495453140528414758)) (node (node (lf 1335331) (lf 14227767301) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 6107603027) (lf 59930565189677)))) (node (node (node (node (lf 1335431) (lf 16980484269) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 11274616839) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 990910679573102740)) (node (node (lf 1302663) (lf 17114783975) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 105564391079976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421857) (lf 16980353243)) (node (node (lf 2080563219) (lf 3162383) (lf 2080563219) (lf 2080563219)) (lf 16040452267) (lf 56629748359235) (lf 6913024035)) (node (node (lf 10805813397) (lf 3277139) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 7315529805) (lf 57731273269289))) (node (node (node (lf 73735) (lf 16040943823) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 15435874311) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 135254830006422)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 128654940913716) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933327044768) (lf 69825364451407)) (node (node (lf 3246879176145877778440) (lf 3244315) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 11879686313) (lf 40136939708425) (lf 59930430971973)) (node (node (lf 6375858207) (lf 3211631) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 5436465223) (lf 1925227))) (node (node (node (lf 7379454313395251101828) (lf 16040960209) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6912598055) (lf 12885426193) (lf 6912598055) (lf 6912598055)) (lf 8523358271) (lf 1794139)) (node (node (lf 801725406134829203) (lf 1153061708849987774) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094009381) (lf 126456722931776) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 140202699612319)) (node (node (lf 50031738740763) (lf 3195179) (lf 50031738740763) (lf 50031738740763)) (lf 12148170899) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 10625473221738958618640) (lf 10200743941) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 279256166205636634) (lf 16040845519) (lf 130307900137643))) (node (node (node (lf 1417373) (lf 15638077617) (lf 1417373) (lf 1417373)) (node (lf 2066251531580122365960) (lf 17046683665) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200551866527) (lf 999920078253801626)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 139652204838996) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 14832771233)) (node (node (lf 981871590655615122) (lf 3195205) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973625493) (lf 129206375243971) (lf 495452590436827174)) (node (node (lf 6644080675) (lf 15301640197) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 6107586579) (lf 68726792429613))))) (node (node (node (node (node (lf 286725) (lf 15906726093) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 15704563818) (lf 6644129827) (lf 6644129827)) (lf 33539064504365) (lf 46734814781461)) (node (node (lf 385041) (lf 1153052362329948336) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 105563317338136) (lf 97318121824421) (lf 97318121824421)) (lf 1144019871287591070) (lf 68725718605909)) (node (node (lf 117108525703317) (lf 3326211) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 139652607492186) (lf 7449468971) (lf 7449468971)) (lf 125908377182403) (lf 1153043565163249824)) (node (node (lf 6241361947) (lf 3227975) (lf 6241361947) (lf 6241361947)) (lf 846776247694688404) (lf 129207314768067) (lf 9076870068535266394278))) (node (node (node (lf 873787397950718084) (lf 69826438324327) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 12483354682) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 14967054535)) (node (node (lf 1695919) (lf 8389492828) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 126455112319016) (lf 58827831877675) (lf 58827831877675)) (lf 106115691323553) (lf 139103053766861)) (node (node (lf 10671546515) (lf 3326223) (lf 10671546515) (lf 10671546515)) (lf 1450033) (lf 13490512067) (lf 15369789635)) (node (node (lf 14832607389) (lf 3211615) (lf 14832607389) (lf 14832607389)) (lf 4362543129) (lf 13758980293) (lf 15638257893))) (node (node (node (lf 1237127) (lf 17114718415) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 16912539772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697964) (lf 5973286937)) (node (node (lf 1812127763) (lf 8523726910) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 17114587355)) (node (node (lf 88520954912905) (lf 3277089) (lf 88520954912905) (lf 88520954912905)) (lf 434227) (lf 3837319128084159971336) (lf 468429893160960036)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 7449731147) (lf 59930564976683))) (node (node (node (lf 368645) (lf 17248936145) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 14228267092) (lf 127005338427555) (lf 127005338427555)) (lf 8523341883) (lf 51133398278171)) (node (node (lf 46732801122323) (lf 141304359002305) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 119860189937736) (lf 12684992683) (lf 12684992683)) (lf 55530236715075) (lf 14967087265)) (node (node (lf 87421711769747) (lf 3178801) (lf 87421711769747) (lf 87421711769747)) (lf 33538661834789) (lf 50032947060803) (lf 1062977070777794724)) (node (node (lf 10805829785) (lf 12080685108) (lf 10805829785) (lf 10805829785)) (lf 103916399648923) (lf 14027448525) (lf 1071986469458690218)))) (node (node (node (node (lf 548883) (lf 130307900350637) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 17046741118) (lf 12013838499) (lf 12013838499)) (lf 68723570860061) (lf 414379549934632980)) (node (node (lf 647175) (lf 811059) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 125354526933016) (lf 128105521160359) (lf 128105521160359)) (lf 35738221944865) (lf 68725718556749)) (node (node (lf 7822122132367603810436) (lf 3227913) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4058562945784431853606) (lf 139653278580836) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 125908377247941) (lf 1859683)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (lf 3422871575) (lf 1053962173263995074) (lf 9076870067985174806694))) (node (node (node (lf 303109) (lf 69826438324271) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 13422878792) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 16577716423)) (node (node (lf 270353) (lf 68726725247036) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 14832803997)) (node (node (lf 18143619768329) (lf 3277077) (lf 18143619768329) (lf 18143619768329)) (lf 11215908654132681342992) (lf 15503794375) (lf 15504007331)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (lf 466969) (lf 14832771277) (lf 15638257833))) (node (node (node (lf 40134926082057) (lf 131407411994799) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 10201735192) (lf 2751782947) (lf 2751782947)) (lf 9298023808193998979228) (lf 1777865)) (node (node (lf 3025491222364862709779) (lf 141304358887615) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288703019) (lf 128655343566906) (lf 3288703019) (lf 3288703019)) (lf 5570650179) (lf 1826975)) (node (node (lf 7969714099905612644488) (lf 3227941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 483379) (lf 110514274869385) (lf 128108474425541)) (node (node (lf 14966579351) (lf 1105925) (lf 14966579351) (lf 14966579351)) (lf 105565532881048) (lf 14966989007) (lf 495455339820105770))) (node (node (node (lf 9887797121271134814212) (lf 15906709713) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583015338118) (lf 15302008932) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8523341855) (lf 423388948615217178)) (node (node (lf 46732801187861) (lf 2105597) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 138551887888456) (lf 15906250925) (lf 15906250925)) (lf 46734412161093) (lf 17248805073)) (node (node (lf 120407060603027) (lf 3309873) (lf 120407060603027) (lf 120407060603027)) (lf 33538661720085) (lf 58829979607107) (lf 56631493189671)) (node (node (lf 12953329821) (lf 12885991488) (lf 12953329821) (lf 12953329821)) (lf 105015911211163) (lf 14027432137) (lf 1941613)))) (node (node (node (node (lf 1335429) (lf 15906676941) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1187975) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 121510599237829)) (node (node (lf 1302673) (lf 2023603) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 139648178307096) (lf 128105521225897) (lf 128105521225897)) (lf 292766964886405152) (lf 12839492372788570325020)) (node (node (lf 17044108140563) (lf 3260685) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040468655) (lf 138554169589866) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 6778806307)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (lf 30789681332246) (lf 6241755211) (lf 57731273498665))) (node (node (node (lf 1351813) (lf 13503584176538449985582) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 14630838362) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 135254830153878)) (node (node (lf 1319057) (lf 140754468831420) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 139103053717661)) (node (node (lf 2066179465188917542920) (lf 3277079) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 11879702697) (lf 15503843527) (lf 59930162520133)) (node (node (lf 4228112411) (lf 3309933) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 15906611405) (lf 128108474212521))) (node (node (node (lf 110512261243017) (lf 9372022478413690945710) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912548903) (lf 12080783412) (lf 6912548903) (lf 6912548903)) (lf 69823350956091) (lf 14564368537)) (node (node (lf 10403111059) (lf 140203773386943) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 116561118134336) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 17114587355)) (node (node (lf 7969822190145161560200) (lf 3227943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840787) (lf 128107668971721) (lf 130307766132933)) (node (node (lf 35736342749213) (lf 1187845) (lf 35736342749213) (lf 35736342749213)) (lf 34638710399019) (lf 16040714443) (lf 131407546245323))) (node (node (node (lf 1286277) (lf 15906513073) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 15704662122) (lf 26940786663433) (lf 26940786663433)) (lf 140200686117039) (lf 121510733373595)) (node (node (lf 83418980840616371656237060) (lf 3162371) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926090784102505085681668) (lf 17248788697)) (node (node (lf 120409073901723) (lf 3309885) (lf 120409073901723) (lf 120409073901723)) (lf 270245118056103956) (lf 120410416455883) (lf 4058752127208773959718)) (node (node (lf 2617548835) (lf 14228168788) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 5704933443) (lf 68726792478797)))) (node (node (node (node (lf 1597575) (lf 139104127590605) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 11275395112) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 120960776315028)) (node (node (lf 1433735) (lf 2089207) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744829) (lf 14832853149)) (node (node (lf 10256524826167014998022) (lf 3211535) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819226791) (lf 56630151028807) (lf 7181459523)) (node (node (lf 12684894365) (lf 3178845) (lf 12684894365) (lf 12684894365)) (lf 4362543157) (lf 6241755205) (lf 7047258185))) (node (node (node (lf 188423) (lf 16040943791) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 15436144742) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 1777753)) (node (node (lf 1543675923) (lf 1153060608667254972) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 138550545711156) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 69825364451359)) (node (node (lf 3246879176145877762056) (lf 3277083) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12953460909) (lf 3837319128084159971396) (lf 59930430971941)) (node (node (lf 10805829787) (lf 3244399) (lf 10805829787) (lf 10805829787)) (lf 4362543145) (lf 6376005711) (lf 61030211084363))) (node (node (node (lf 237585) (lf 16040960177) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 12886089792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956079) (lf 52233044189267)) (node (node (lf 1220629) (lf 1153061708313116862) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 128655746220096) (lf 7315234853) (lf 7315234853)) (lf 15235375299) (lf 17114587343)) (node (node (lf 50031738707987) (lf 3244331) (lf 50031738707987) (lf 50031738707987)) (lf 12550824099) (lf 8560262138234951729288) (lf 1062977070778040516)) (node (node (lf 10625612834976808796176) (lf 10201636888) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 279256166205571098) (lf 8781650092566125297862) (lf 131407411962059))) (node (node (node (lf 1679517) (lf 17248690353) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750325284) (lf 17046839422) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 864796144299262110) (lf 120960977551514)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 14564335777)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (lf 103915996881045) (lf 129207314784459) (lf 128108608643271)) (node (node (lf 2886000675) (lf 15301910628) (lf 2886000675) (lf 2886000675)) (lf 35738222026805) (lf 12470404363979179180050) (lf 13429720636300764741676))))) (node (node (node (node (node (lf 548869) (lf 15906726061) (lf 548869) (lf 548869)) (node (lf 3615787041520735256611) (lf 16912449541) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 33539064504349) (lf 51133264076869)) (node (node (lf 647185) (lf 1153052362061512880) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 109961363914776) (lf 92919941079177) (lf 92919941079177)) (lf 1144019321196232862) (lf 51133398294557)) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 1153043565163184288)) (node (node (lf 2214830101) (lf 3342663) (lf 2214830101) (lf 2214830101)) (lf 846777897163456660) (lf 981897982156300482) (lf 8781695141208057757862))) (node (node (node (lf 1089541) (lf 61030076833871) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 12885426183) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187741) (lf 16577716441)) (node (node (lf 927837191354318982) (lf 8389492796) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 128654135607336) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171377) (lf 139103053766813)) (node (node (lf 711652314142883974) (lf 3178773) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737416622121) (lf 127007083520195) (lf 15369789603)) (node (node (lf 8117414157133615939732) (lf 3244383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 532537) (lf 14832738507) (lf 128108608659657))) (node (node (node (lf 1368199) (lf 17114718383) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 17046683655) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697948) (lf 1777877)) (node (node (lf 3422740499) (lf 8523595838) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 14967070879)) (node (node (lf 101715631349909) (lf 3326241) (lf 101715631349909) (lf 101715631349909)) (lf 3959857203) (lf 3837319128084159954952) (lf 486444291670442020)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 6375989319) (lf 61030076801099))) (node (node (node (lf 630789) (lf 17248936113) (lf 630789) (lf 630789)) (node (lf 783718705347707014) (lf 14630469649) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216705583) (lf 52232909905947)) (node (node (lf 29139004497941) (lf 2105599) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 125357748158536) (lf 15906218155) (lf 15906218155)) (lf 46734412128323) (lf 14967054545)) (node (node (lf 102815008792731) (lf 3211569) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834773) (lf 58829979623499) (lf 1892455)) (node (node (lf 12953329823) (lf 12482723845) (lf 12953329823) (lf 12953329823)) (lf 103916399583387) (lf 14027448521) (lf 1071986469458493610)))) (node (node (node (node (lf 548899) (lf 139104127639757) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 139271) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 396363501956268052)) (node (node (lf 385055) (lf 679987) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 126454038577176) (lf 97318121808009) (lf 97318121808009)) (lf 292768064666533936) (lf 68725718556701)) (node (node (lf 7822230220957683957892) (lf 3178765) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 128658296356966) (lf 11879702699) (lf 11879702699)) (lf 7822338331541218279556) (lf 6913040483)) (node (node (lf 6241361941) (lf 3293515) (lf 6241361941) (lf 6241361941)) (lf 4228177943) (lf 1053962173398212802) (lf 1908841))) (node (node (node (lf 565253) (lf 69826438291535) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 14227767303) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 14966907031)) (node (node (lf 401425) (lf 141304224653501) (lf 401425) (lf 401425)) (node (lf 10994736881380318609451) (lf 105565196386356) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115288670369) (lf 16980353229)) (node (node (lf 48930482233367) (lf 3162391) (lf 48930482233367) (lf 48930482233367)) (lf 106114751783085) (lf 13893165251) (lf 15772442819)) (node (node (lf 4228128799) (lf 3342687) (lf 4228128799) (lf 4228128799)) (lf 35737953542185) (lf 15906513101) (lf 128108608430249))) (node (node (node (lf 79790579942186610048679940) (lf 140203773485263) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 1777817)) (node (node (lf 10134659219) (lf 141304358756543) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 6644392003) (lf 17114587343)) (node (node (lf 7969822190145161576596) (lf 3309861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 417827) (lf 128107668906183) (lf 128108474425509)) (node (node (lf 14966841503) (lf 1089543) (lf 14966841503) (lf 14966841503)) (lf 101716906541208) (lf 16040730831) (lf 495455339819909162))) (node (node (node (lf 1286289) (lf 15906709681) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 15435874321) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 414381199000682522)) (node (node (lf 83417800140907063963435012) (lf 17249050817) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 139651399532616) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 14966988961)) (node (node (lf 120409073885339) (lf 3178813) (lf 120409073885339) (lf 120409073885339)) (lf 270246767524986916) (lf 12175256455500821782594) (lf 61029808136231)) (node (node (lf 12953329817) (lf 13422362629) (lf 12953329817) (lf 12953329817)) (lf 7010609527555859234970) (lf 1712333) (lf 68726792478821)))) (node (node (node (node (lf 1597573) (lf 15906676909) (lf 1597573) (lf 1597573)) (node (lf 24741763391523) (lf 10200743943) (lf 24741763391523) (lf 24741763391523)) (lf 68723839311901) (lf 121510330671253)) (node (node (lf 1433745) (lf 1859763) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 98967321215016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 14832853205)) (node (node (lf 1677910035) (lf 3293453) (lf 1677910035) (lf 1677910035)) (node (lf 11745452199) (lf 139653681234026) (lf 11745452199) (lf 11745452199)) (lf 8412670172896167501956) (lf 7181492323)) (node (node (lf 12684861595) (lf 3244369) (lf 12684861595) (lf 12684861595)) (lf 34088618868758) (lf 7315497035) (lf 7047274569))) (node (node (node (lf 1613957) (lf 16040943847) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 15301640199) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 135254427353238)) (node (node (lf 1450129) (lf 140754468700348) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 9298154428528259072156)) (node (node (lf 3246879176145877778452) (lf 3162395) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12953460911) (lf 8486430125394151096454) (lf 59930162520101)) (node (node (lf 6375596059) (lf 3342701) (lf 6375596059) (lf 6375596059)) (lf 3825639465) (lf 8707854109071898132676) (lf 15638012073))) (node (node (node (lf 6198790635083801870468) (lf 16040960233) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154436131) (lf 12482723857) (lf 3154436131) (lf 3154436131)) (lf 4362592303) (lf 119311307448473)) (node (node (lf 12013723795) (lf 1153061708850118878) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 119859653066816) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 14967070879)) (node (node (lf 1269787) (lf 3309863) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 35736342749209) (lf 1089553) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399003) (lf 14966972615) (lf 130307900334283))) (node (node (node (lf 1417349) (lf 17248886993) (lf 1417349) (lf 1417349)) (node (lf 57727649128487) (lf 16912449553) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117023) (lf 122060556427466)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 128657088397396) (lf 1433647) (lf 1433647)) (lf 97926681079912863791333380) (lf 14832836769)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524872212) (lf 129206509478091) (lf 468430992672604198)) (node (node (lf 2885984291) (lf 14630469637) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 5704933395) (lf 68726792478765)))) (node (node (node (node (lf 1335443) (lf 139104127590573) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 12080021511) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 118761551593620)) (node (node (lf 1695879) (lf 2023655) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 121510733455565)) (node (node (lf 87421443301523) (lf 3244303) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 56630151012419) (lf 7181459491)) (node (node (lf 14832378013) (lf 3277149) (lf 14832378013) (lf 14832378013)) (lf 3825639449) (lf 7315497029) (lf 7047258153))) (node (node (node (lf 319495) (lf 17114718439) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 15704342535) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 5973385289)) (node (node (lf 1812111379) (lf 2089087) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 139650057355316) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 1576312102422429726)) (node (node (lf 88520954929301) (lf 3178785) (lf 88520954929301) (lf 88520954929301)) (lf 12953460905) (lf 3246987285079943315464) (lf 59930162274341)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 4362543129) (lf 7449747535) (lf 61030211084331))) (node (node (node (lf 368657) (lf 17248936169) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 13422362641) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956063) (lf 52233044189259)) (node (node (lf 29138736029715) (lf 1148553160883421374) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 138551351017536) (lf 7315365933) (lf 7315365933)) (lf 1017924579749298371) (lf 17114587295)) (node (node (lf 10404224882845128286226) (lf 3260715) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824083) (lf 8560262142083443769480) (lf 1062977070778040484)) (node (node (lf 106113677910173) (lf 11274616837) (lf 106113677910173) (lf 106113677910173)) (lf 270248416591036442) (lf 1712209) (lf 131407411765419))) (node (node (node (lf 1679533) (lf 1153052362330144976) (lf 1679533) (lf 1679533)) (node (lf 3837174991453258285064) (lf 92369177608216) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1144019871287689390) (lf 122060489179290)) (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 17248755873)) (node (node (lf 2214830107) (lf 3342661) (lf 2214830107) (lf 2214830107)) (lf 846777897163571364) (lf 120410416439491) (lf 131407143526599)) (node (node (lf 3422871587) (lf 15435874309) (lf 3422871587) (lf 3422871587)) (lf 35738222026797) (lf 1744981) (lf 13429788191944845393964))))) (node (node (node (node (node (lf 286727) (lf 139104127639781) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 16912523388) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 51132995510293)) (node (node (lf 253959) (lf 1153051262549885104) (lf 253959) (lf 253959)) (node (lf 101716705222823) (lf 116558433779736) (lf 101716705222823) (lf 101716705222823)) (lf 1581121) (lf 68725718605901)) (node (node (lf 117110136348821) (lf 3178761) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 1153043564894748832)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (lf 4228276263) (lf 1053955576194228418) (lf 9076843046387410583718))) (node (node (node (lf 73733) (lf 61030076833839) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 12886007872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472891) (lf 14564253847)) (node (node (lf 1187857) (lf 8389361724) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 138549740404776) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171361) (lf 14832804045)) (node (node (lf 1253401) (lf 3195157) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 13893181639) (lf 15772475619)) (node (node (lf 1302559) (lf 3277151) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 15906480331) (lf 128108608659625))) (node (node (node (lf 1630343) (lf 140203773485287) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 17046757502) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401632412) (lf 14564368585)) (node (node (lf 5570224147) (lf 69826371108926) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 125356808634426) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033746499) (lf 1827023)) (node (node (lf 119309428007061) (lf 3178789) (lf 119309428007061) (lf 119309428007061)) (lf 3557187619) (lf 114912455614661) (lf 486445941139210276)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 7449731143) (lf 61030076801067))) (node (node (node (lf 368669) (lf 16040730801) (lf 368669) (lf 368669)) (node (lf 1035920284480454790) (lf 14630920282) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 69823216705567) (lf 423388948615282762)) (node (node (lf 46731190542357) (lf 17249067201) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 126457259802696) (lf 11879686309) (lf 11879686309)) (lf 55530505150531) (lf 17248805081)) (node (node (lf 120407194837147) (lf 3244337) (lf 120407194837147) (lf 120407194837147)) (lf 29140480991253) (lf 50033081278531) (lf 61029942616103)) (node (node (lf 106113677893785) (lf 12483338298) (lf 106113677893785) (lf 106113677893785)) (lf 105015911276715) (lf 1712335) (lf 1062978719843958954)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127639725) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 1187847) (lf 12013854883) (lf 12013854883)) (lf 35738221977629) (lf 414377900465750036)) (node (node (lf 647199) (lf 6577340466) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 128653061865496) (lf 128104984289445) (lf 128104984289445)) (lf 292768064666533920) (lf 12839352759550854397980)) (node (node (lf 7822230220957885309060) (lf 3195149) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 8412634141899923931268) (lf 7181475939)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (lf 34088618967078) (lf 1679437) (lf 7047274597))) (node (node (node (lf 1122437) (lf 69826438291503) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 14228185172) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 135254830153926)) (node (node (lf 663569) (lf 139104127525053) (lf 663569) (lf 663569)) (node (lf 96218878664867) (lf 109963242962996) (lf 96218878664867) (lf 96218878664867)) (lf 141300197630113) (lf 16980353181)) (node (node (lf 48932092846103) (lf 3211543) (lf 48932092846103) (lf 48932092846103)) (lf 11879702701) (lf 127007486173379) (lf 15772442787)) (node (node (lf 6375612447) (lf 3178861) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 14832738501) (lf 15638241481))) (node (node (node (lf 79791760533807327459983364) (lf 140203773452495) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154452519) (lf 11275477032) (lf 3154452519) (lf 3154452519)) (lf 4362592315) (lf 14564270233)) (node (node (lf 10403094675) (lf 140204310388927) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 139650460008506) (lf 4094009387) (lf 4094009387)) (lf 3615931174303144902723) (lf 17114587295)) (node (node (lf 7969822186296669536392) (lf 3162407) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 417811) (lf 128107132035269) (lf 130307497681093)) (node (node (lf 8191210140627843104918) (lf 1106053) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565532782744) (lf 13893198023) (lf 486447590205374506))) (node (node (node (lf 1417361) (lf 17248919761) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 15436226662) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 423388398255423514)) (node (node (lf 83418980732527781374738436) (lf 17249050817) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 119860995244116) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 17248805025)) (node (node (lf 102815008776339) (lf 3195197) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524986900) (lf 12175328513094859710530) (lf 495453140528414790)) (node (node (lf 7084274890716363292816) (lf 13422862408) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844221098) (lf 1712329) (lf 59930565189709)))) (node (node (node (node (lf 1204359) (lf 16980484301) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 10201653272) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 120960776315076)) (node (node (lf 1695889) (lf 16510632114) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 102265856147496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421873) (lf 14832853197)) (node (node (lf 2080579607) (lf 3326221) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 6913024067)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (lf 34088216215574) (lf 5436448837) (lf 7047274537))) (node (node (node (lf 1105927) (lf 17114718443) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 15301927012) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 1108007568620961942)) (node (node (lf 1712273) (lf 1153060608667254972) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 126455917625396) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 3246879172297385738248) (lf 3195163) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 106114751766697) (lf 1646665) (lf 55531981545509)) (node (node (lf 6375596055) (lf 3162479) (lf 6375596055) (lf 6375596055)) (lf 3825639449) (lf 1695823) (lf 1049465172316979368))) (node (node (node (lf 7379382255801213173892) (lf 17248936173) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912532515) (lf 12483436602) (lf 6912532515) (lf 6912532515)) (lf 4362592287) (lf 14564270233)) (node (node (lf 12013756563) (lf 1153061708850118846) (lf 12013756563) (lf 12013756563)) (node (lf 7315267629) (lf 125357211287616) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 3162411) (lf 50031738724379) (lf 50031738724379)) (lf 12148170915) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 35736342732825) (lf 1187973) (lf 35736342732825) (lf 35736342732825)) (lf 279256166205636650) (lf 16040714439) (lf 130307900334251))) (node (node (node (lf 1679493) (lf 17248886961) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 16912621692) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866543) (lf 122060556427418)) (node (node (lf 99516071190675) (lf 3195139) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 138552693194836) (lf 3288719403) (lf 3288719403)) (lf 97926681115943859833552900) (lf 17248788689)) (node (node (lf 837756402579759250) (lf 3178821) (lf 837756402579759250) (lf 837756402579759250)) (lf 99517816152213) (lf 120410282221763) (lf 495453140528185382)) (node (node (lf 3422855203) (lf 14630821978) (lf 3422855203) (lf 3422855203)) (lf 855786745484361882) (lf 6107586627) (lf 68726792429645)))) (node (node (node (node (lf 1597587) (lf 9298226494919463764140) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 12080701492) (lf 55528357437477) (lf 55528357437477)) (lf 95509714816837451367415836) (lf 120960574849172)) (node (node (lf 1433759) (lf 2072701) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 139103053766869)) (node (node (lf 10268893331) (lf 3260687) (lf 10268893331) (lf 10268893331)) (lf 16040583343) (lf 12027628456416746422278) (lf 15504023779)) (node (node (lf 12684861589) (lf 3342685) (lf 12684861589) (lf 12684861589)) (lf 466997) (lf 7315628109) (lf 57731139051561))) (node (node (node (lf 581639) (lf 16040911055) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 15704580202) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 48933972287513)) (node (node (lf 3422724115) (lf 69826438225983) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 105565599039546) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 1827035)) (node (node (lf 101715094462613) (lf 3211553) (lf 101715094462613) (lf 101715094462613)) (lf 7084346957107568115856) (lf 3837283095438648967176) (lf 486445941139456068)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 3825541145) (lf 5302214727) (lf 59930565173323))) (node (node (node (lf 630801) (lf 16040927441) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 13422960712) (lf 127004935774371) (lf 127004935774371)) (lf 4228341807) (lf 52233044189211)) (node (node (lf 46730922074131) (lf 17249067261) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 139650862661696) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 14967087313)) (node (node (lf 10404368998033204142098) (lf 3309867) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 837768498751226002) (lf 8560262142083443753096) (lf 1044961022799544484)) (node (node (lf 10805829789) (lf 11275378728) (lf 10805829789) (lf 10805829789)) (lf 279255615845777434) (lf 1513254010252525584) (lf 129207851638955))) (node (node (node (lf 918828892453732484) (lf 1153052362330144944) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750325256) (lf 98966247473176) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1144019871287689374) (lf 1810525)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 128657491050586) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 1153043565163249872)) (node (node (lf 1946378261) (lf 3162439) (lf 1946378261) (lf 1946378261)) (lf 846777897163571348) (lf 129206509461699) (lf 131407143297191)) (node (node (lf 6644097059) (lf 15436128358) (lf 6644097059) (lf 6644097059)) (lf 35738222026781) (lf 51132995625029) (lf 15906726117))))))
set_option maxRecDepth 524288 in
private def p2438054 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4341860e980701844ec8111020a186c370863297f311644624bf78056009c129879904f92ece60f89fc975322445cfc23b0f621d724b7c9c712dd2e6e5cf89e49723114c46249a187f20dd247fc43f087a23fa13cc721112d018603083b7177d04be11d87b100cb1c843ff875c80c716ec5fc4061822204bc4f0811700c601941d58029004e268444e889b13fa282409d81d1075627a408b806113a209e45c88ba8934304440978063134228241d58029004e04ec0e88b9a97630f045ea4b9b973627c4364802d0052009c5d98bf69343278403189a097430f045d849a1804e00a41d5812f0222045c03289e90276074403089d104f2230c46285c903b624f447a89a10d7a2df460a42798056009c226838d08c6279421084b7096a0c8c1e0827891ff205c03f406587562e8444e889b13fa282422c806513a200b401480271752246448f88f511fe26444d388c3118a04ec41686b703a21af42ef8b7d13e2191431887070a2e17bc6014bbb938a26825d0c3ab005a00a4013813b03a22e8450486c917362fdc4f88bb38c9618444f6867f0c721c1428b85dd0a792e861d5845917662eec44689f116fa2e82031c9e100c63072610c35508420df260fcb9513f1307647889e897df0f0419e84b080c7045c097811100c623ac5024063875600b401480630c8a27c43068b7d111a2e844728a08974327444e48459118623141c785c90d7a0c1c4d68923812224144914063804e00a41d5813b03a2019403189d1005a2fdc50484591742231460e86b70b92224444e863113fa145c5d488231232247c47a88ff132226bc4d385df0d7a14f45be89ed13e217bc5f78701172a19fc3fd88a297ef226c5cd8bf713e130765fb8c15977627c25f8c40707b12f9644a87e297bf05d433e4b1d911a18321c4c4d10a6904be097863b022219043218bdf13e227b45048be513d223c45f88c15112222744fe838d07122c725d1c42711692c760158029004e2e8c1b88b9504fa27844fc89dd0f5e2c725d1c5ef13a600943c687970f1e27744fc833d0a122e8c3af888703d608e460cc81300fd30564e989cb022218cc5bd85d50d96029429589fd0d6e145c4f485ef066a0e344608821110a1e343d787750e1a27e25f8c8f117e12f960888bdf141211640888bdf1412190c4f6864113e204bc096863b17ca224444e89fd183217bc60a4c1b905a230260ccbef182f2efc4f04c1591862e542488821104627e41918a010f5e1ffc4404c138ec21fac4524c118a121d6a607c813110d303640b8bf498171c343b74c098e1a1dd2603c6db180b213c46a4c038a7a27b2600c52b0f012ffe41788c297fb0c6c0524bfb8d7220a44644bf98b7a23025fbcb7d13ea2fce35f863297e30444320864313e227b45f8863b17e52fd640c807e97e7274c4e5802517ca224444e89fd118a230c35b8821104618c450085270a4617bc37f87070d4e1aac34a81e50b0a01fc05282b30fd12fc65ef8a0897df1e343c7879713f22c744ee4bed90461de25f5c6a717d3141430b4be786960e3a49ac9c512692f963198be38d6e23125f0c35507e12f7e44d8641173627c25eec8c50b92230a5edc09102be246c49bc9c7126d2f6622688c497af10dc45a4bd5867a12e213cc27913b92f4e38a877097a3142c03f4bcf8802229a5e6c6d10b0219f25e5c4ff0c2d2f2640e807e978f226c5cd4bc58d6e23025e1c83d11ad2f0635888b096fb00b40148b7c977f00ac0148bbd86860dc25ddc8c50c8a2ee635b8632973719145cd4bb7973a27825dac6d50c712ea64e889c9118a230c2e48ba8976700b4014860d13e2191431986b70d9223145044bb1867a12ea5d7c6450c652eb6015802906e92eae34a8676975320bc0484ba78d9602925d2c43900fd2e8e4e989cb004a192c2f788f1110a1c1c38488870d8e1b2c4098815014a01fc18f81a3096d2e8647288c314112e7e1a28b9d805600a41b84b9b8d9218ca5ccc6a90c2d2e5e1e0823b052d2e563868b9497232e4448c4b95805a00ac3a14b938da618e25c8c8f5127a076a5c7c51b0edd254e4e18952971b0d044474b8b8a562dea5c4c5090abd2e1e40388b2970b14ac3c349839386260a5c1c715111d2e0641188c296ff23ac4584b7d8be218325bdc6470c692de641e888496ef23a432586c90e0d2dd62f889f096e724ec4aec9bd12b92dc61a2840706d92dbe277874296db1c343a04b6b8be2223a5acc5a516b12da63af875d0b62205403f4b678ebe1d742d8850c96bb175c5ae4b6585821fa25b1c83f01492d8641a87e896bf1c3c3f687c896bb0c7c0524b5b8e1e1f425acc5a711610f8e1f1867696af210c46f88d496ab084c1b64b5384261d825a8c89b08f21b7446e4b4f87e2073433b4b4d82ea19da5a5c46f07e12d26129838e968f1c9c44b4b4581c6182a407c00f0446203a351c6a300fd2d0e1ad835d00452d063f187e905e2169c03f4b3f8c9e18d259ec91b121f01ac47c890e967709841904b3991e6003a59bc72d0b061f9a59ac0eb1667003c407c06b11e62714486480d901e203403f4b318dae19d2597c35508420fc2596c46311852cae20888a4965314ac317457d8afa1372593c25704b22c96007809111ee271c48d4b2392360242590c34b111d2c7e26a84d30fc12c76284823b0ebd2c6e1cf83a515592c660bb801100fd) (q (ReplayFast.packedGroup 6 0x284c4eb80db115a0e0425e835706b2008a649c70f0fde13c439f4c8f8c7602dc05988eb0c96297c27786110c1a19fc2f887050d7e299a48dc06d13ae0df41c28359021523e6387873f0c2218243f785f3115b283c4e980a701be039c59947738ee629bc10980b501620254037891b0f560a64124825f058a0a7c53987310f5623e453d8399016e02d404a809300e201bc6478c9314b6120c22c838f11860d041a5882114ae2204442881f115a0fba649c1110f561c3c398807113ae2274649873f0f36297c323852b16f218e428986b709aa23044108780992702dc05a87eb0fda221c4768a76991f0e641ca839308b20d0c6474c8583ae039409a48f7938e23da5bcc0b701621eb46424b3d967a02424b0c8a514ed246e63a84ef18d924164b0856d120a263a47cc0b7016a01c4037883d16f2207c44048f586860e423b9c21314e61c3c3c788f50ee6294c10d8223192629ec4118a0f13a602d405880a70ee21dbc12482990f6a297c28c851b1182230c18281b90122246c47c88f712b22624007834908c6223c15485f9192f1f443e585950ad9324e46f88e714ee296c3f68b2a8ee729cc649870f0e6202dc05a80b100e201bc1e08a5b193229ec46f8a77103e1fb464b873f14be137c3da855905321dcc4404c999046305264bc70f0fda31ec63a4c938e1e02d4058829504921dc44118c8d91ca29ea47ac21314e61c3c05b80b501621e3c64687eb0fda1fc43f7873d1106221c53b88210f6a22cc45888f519120a5247ac3f914be1e3c136870f07321dc43b781f30a32324c34f864914ce292c47a888f0686294c216834b14ad23d650789d3014e22342fc800f11e623d4486894700d6089464ac0e506dd324e33f863b14c618242f8869914cd3236539870f0e7e29cc387821309be323452f84ef18e932461fd848e991f294c1e08a5a991b02dc05a80b10f6a221414c85590ee7208412485170ee5322e14c8821191309243b84c8787620d141fd836c96f302dc05a88df16f132162958558990724340354c8187f2229a63fc407114d31f63f68c7b8f36318a63cc303055131de1a48b3898eb19145314b3991ea2ce2639c44d18e30fe425b4c6f8fda228a636c64b14bd31ae074860a98d31fac4514c678822229a632c0e906dd318e277873e937f02444188921135626fa4c3c9c5130d111626985a30a25110e222807908852f064768c61174a205c5e04c61916a22cc3598c0c981f17b46074c5f81aa04925d2c43b174931762d685a90eb5316e42082630f05315e62b8c598d5a206c4584c579792315645888b30d5e2e92629cb590b09314646a88d908ea2d72616c5331859313e2d9807f0d5e207a626c5af0a19312e44e80210a621e043c3884104c931262d78512988f21044424c3f8e3e1d7a61ecc3d1032205c351807f087622d261ec8b1116610e43514c39876630c6025813a984706f40e484b68d471a943514c17908617944424bbf878e07b40a84ba78cae1c1a257cba713da308c4ee87a1095e01844ec8111005a009c2a08517188a27c45be89f50d7e18e25d3cc2313ba0ea461e44af8c762efc4f48c2300c2276408889d31396009425789ed00b218f44f881ed186205441e18c16895f308c4ee83a9174e18ec5df89e918462774257806113b20444016802b0052009c61c89f117e607b44fa85f10c1e09f433f87030d6e1b24504838d118930e65d38111171630e44fe4bbf977e308c4ee8c3f13da1e8403089d9022200b401385410a2e31144f88b7d13ea18e435b86d317f22822622c6490c692efe01289cb13a6308c61f805913da27741dd806113b2044431d863d13e218cc5df89e1020a186c371814a98871b1c37f4c41846a008a5b1c84116c530f603089d90222193c61e4c3f80c227643278c2313ba0eec0888c3d974e30e44fe8c3b8a5618d261ccc2313ba00ac013825304f92e9e03089d90c9e308c4ee811113a6272c3c6879d0f2e27e44fe871f0a561e0431b8841107e2e9a611c06113b2193461189e1073e308c60b4c2b8d6e2fe2611c11117e627d461589ed184627c431e8b7c984701844ec83c518452fd60ce85b317e930d627e875e985730ac619c9e1073e2efa617c337053d30ae03089d90222014c1e2864f029e03dc0a881e3185e1e346154c2f985e15743768636985f274c4e580250a4e148c0528023045a300e12e829a895f300c2578c32983b19340a844af895e30bc4f044af80c227643268c35183a0444257863513da145c61d89fd0a6230e44f680250f1a1e6c4fc871f04762d9a61dc795187112be601839900c22764088805302a2053c07b863500c227640298c030732274c4e580250a4e148c011822d074a27a425781e1052a09740524c39805a009c2a04c379042230a61acc03073201844ec81110c9218cc61789e1020a1bbc0a64c2f873e300a60ecc03186630bc4f8863d13da18ec601839900c227640888c1c98670ea44ee4c31873201844ec811102a2053c0f6810513d20ec44f04c2f822218ec3198c03073201844ec86ef029a04141cf89e0985b20fc3c04c2590422302601cc17184a300a615c7b30f5a2eca614c249071d309e50087ed13f13096030864d13b1308e0888105029a186c3718632983f0bb403f4c1d80a605443778632982b11644614c038222300c4f88bf311d627d450285f1005a) (ReplayFast.packedGroup 6 0x21144424d5d806200d430e4d5b8be232fa6acc2e90881355e36e88d89aab23646a9c1c90c713546386870f161924664e289189a9f134c2c34d378062067c60648ff93f623fc55a4cff806200d430f49b7938a26da671c34506d9334e1fc88a8999f1c343c98cd487db34ec1f64cb18c8e33fa1f6ccb114f629dc33f83ed016e02d405988a3114e1fac1fc88831042230c226845919c50fb66588a7b14ee1f1405b80b50cfe334c667889d07da298c37988f10c6618bc52d81110a56116452f863d1146230c1c887eb1042223444086090f4634da1f6c69507d9333e6588a7b199e11646994cd78e2a208c6644cd3874a34ca667ccd3022229bc6588a7b14ee02540498cd711e2296c241889311220fb433f8cce99af1f14379863299a729bc6588a770f8a0254049867f19a623c452d84830de618cc31783a5179e295c4538c6707f2294c6958355072a29bc05a80b11426025c1248253149e0f1414e87b519ad334e4498891196229ec53b83ed012a024c33f88f114b6120c667cccf0ce6229c5e783f919a535361a1839f072133ae08886389963226c1f687c5016e02cc0498a13012e01c447287071a2e192c3268821107a33ac41b8a5f14de1e543b785170c72049400f80d31961352e63988c29a93024c03680d702ed351e07486109a8b13bc29d4d43913a007c29881250c7135064238d169a7f20843f14d3d89de184269dc69907d934de2778a6a9a6b11344614d2b8126284c693c12518be347606983f0995b113424843ed8f8a02dc059806d00e232b41f68d1d0d69342e30a814a87db1aa41f64cff913a2ca2674c22106e1323646f883d1a153106537882314e5243612f878287db1f1465683ed14d629dc33f80b701661c1c5338a0f014e274c47888e514b629ec63388a3114e2f3c52987f90fee1fb420a8a5700d629cc1aa890d138a116448c88c3118a172435d8091105e29bc5c4c89d168d0fb665687c5016e02cc3838c8d195a349c03680710d6a29dc3e280b701661c1c33f83ed1a6a294a1f6c67f0f8a0fb45378d2b14ee02dc05889d7142633fc448889319d2228c45387eb07f22e2452f85090aae18743b0852301fe31025c4ca6f0f8a2e2469b8615020a1d8452582130476293c1298d39809609f269bc61d0eae0e0a5c4ca6f13ae284c5c4875b0eba18c42818213047608d4527802304a6047c13e804b149534ae3c687951a55333e22c88a31932230c3f58cce99ff0fb431786331a6e134467f4d379426025c29a850919ff33fc30e43ed816e02cc3838a77113a18bc31985311a6e294c3d183ec9a6f02dc05987071a6b319c699c8f114b50fb644e871f14ee02dc05a809500de275c50988f114b62f3c45188a714ae1fac1fc835504f222043ae8821046a230c01182c5089a034c1f64d3180961502697c4df0a812e26509809717120e243ad4d2d979e295a695cb8914bd34a63a688969a4f32b43e280b701663472692c0b701661c1a5c4c0b701622e22691c359112d34863d78c109a3b23ac3834d15913618ba656ca670f8a0254049806d00e219fc37986450c96193453186b514be292c2f88d1514d632b444d88d9102232bc6358d1d14a5347e38f823b0f4e1d7a68ec437085a11ea656c5f1195a29ea68dc4df0c1132b640888b318d6294c21b842d14b632b452b4d1988a6230a68bc89b11a9345631d8cbe9a271ebc4434d118e1e1d0248ec91d0121343e3d1875a9a1b1c744474d0b91322352684c811195d341e41088829a0b208c4604d0388c62312680c89b11b133fe0498a13020a03fc0924cfd86aa225a679ccf314dd33ee00f8175196133e633f88a299ef0dfc1c1823b079d33d6088839099e71c7c5354cf187f233be33f88a699db084c3a04ceb907a20dc537871514e51f1637086c90f8a29dc53d86b70cfe02d405988c517f2113452d8c81096d33a605980b107320e7c1d58a5314961924673c10502a51f1635487c499cb1c543b74ce3896e296a5b2c72f16c933861a1836c99bf113446b4cbb8a2e32ea66dc0db19b533761e48105079d336e26f861c99b308845b64cd7912e136429a47c58d921f1266ac2210e85334e1f88a5699a31fac39f4ccb81d20dc2664c2530ee122be110836c8f8b29ec6658a531856296c1a186bf14ce1b846648a630d6e19fc05a80b30f8a22bc5ec84b698d7190463547c58be21adc333888f1182158438587c5199f20843f08a72999b1c9c3f04ccb8dc2332453d86b7016a02cc5fc88c514b6113421b84b6999301c403686bf0d69331e1fd83d8998b0d0c4474cc388421212660c22106e932fe2778608997b19fc3824cbb90421dba65cc79b16dd32de44d8896996b1a6445a4cb38be2182a658c5870cf932be46f88b29727226c5c94cad816e02d422988c3104223ac4414cab91be22c2654c8230edd329e1a58390994b208c3b84c8f90421dc2636c4ed0e7d23e61a9888e8ee71934539870f0c8a298c3b98a770fda31b245dc8eb11751dce3b98a4f0442087c10c8c8f0c8a298c5298a4b149e1e74539863b0c96297c27788f90cfe329421b83ce994b22d447683ce9947137c30f4ca18fda229264fc2530ee9323e539870f191e29dc3f6864514c631b663d8c6c991f323c3268a4a993b17cc2fa8b329937113c1c84c8f8ee6293c53986450f3a08845298219043e084c5318c93191e))) (q (q (ReplayFast.packedGroup 6 0x10402c410980620422085c03102150436018810c867f02d419f41ef816607ba02ac04100a9015e020805696bb011c5ae412580860492134c04504d1099602282648a1b00d4286410f8062043a123c033048d099e022826684d701141354513806a144a287c0350a1d145601a8514848b00cc122424180660902121c033048508fe019823e9a9f168c6a74445806a1112479c70d0e2e1c64007822711e627144a34df780fa112a6edc5810ce92d8e36886748cb7196c5178a6308da11bc05288f11bb60cf45b187ab0bce22126fac5330f15376e57988f10cb611c457c8a2f14c611b423780a50b6e11342f38df91bea0f1c1e08a871562230c1a1833d15e629844f88a2d1042376c6df888511062b843d887eb15e21c3439f88c5071e0e4427181b7022a2c9a6faca2f14c6196c236846f014a179c19e847115f211346fa8df7118537e61cf83ab15622a1c21081ed174137de53189f31042208c4418de515e937d621281eb097537ce40088b29be3079c25d45cb8bb2172c4424ded90fe17344434deb8f362b826cec5810e4e21243f04d8180a615725a1c78f15e1196e19e8b4315c237ac5798d810cb61e345178a6313e623c43cd8af116c636746f683c115620d0c6f783f9084a108c1b68c1900fe084c44385a90ec537be0f284b69bdb36045a18ae11bd62bcc5318a2f16c623c46d0c1e509712d0e19e8b4311e2196c3c68da096870cf46c08b4311e212dc5178a6316c6308c0e08dcd913a14ac31c4d8d8c9615726c1c4691185347602981529687196c3c68a6313e62bcc5a18d1d084a108c03f878f067a17ac6c18af09a3b2d0c579865b0f1a298c4f9878f067a2bc46c684b696872bcc6c0865b0f1a298c4f9878f10ae2bc46ce8b4307f210842128423156201fc1a185071b992d0e579865b0f1e2bc46c088570f1a28bc53189f31a3a22445a14d1d8cb6239c579878f15e2360442b878d145e298c4f98b43112a1c94390872307de008c18c8d1d10a617642eb863896871d6c3ae8b430a0e08e403f4d818cb61e3453189f311e23604570879b15e20cf443f8c19084a370a616c89d185937ae3ca865a980322746004d81867a196c3c68d8496871d6c3ae84fd045e2d0c6c080229b3b0e641cf8d9c9bd3227444b4de79132235a6edc8210f1a2bcc411878f10fe2bd43ff8af09b8f0ac41904d9b8a0e1d8a693c1c707e1196e4788a6313e60cf46f58de91b36376c4788a6313e6230435b865b07f210942538423114e01fc33f8b3b8bda1c1232dcd2715c2376c6cd8399078e2a1c1e08ab1067a37a432188c308d623041a188f1145e298c4f984b703a207ac0f28dc7167637b457987eb1146298c4f98de70cb62bd26e3c343145e29844f88a2d14c637bc57a8b6315e61c545c187710ede13241c6851b164e037409a465b8cfe1adc38a8b830f92196c2b08dc69bdf20ec41c80a49bdb220c43f85ed0bce0a4403f80a505620bca6f4c33d11e2298c4f98de91bd72bdc21384b717eb22cc5fa88b49bd3208419e88f114c627cc6f483f9084a108c452807f0fd617b44414de990420cf46ed88f1145e298c4f984b703d6079459d8af31046379c57a4b3b8f5622146d1887f0bce01fc05282e51675379e6f2888317ca17b415c807e9bcb200c402807e9bc720344594d9b91e2349c5178a6313e60cf425984b907f210842138425084607b45588af700fe015c1a1839f0bda22941b68d9b0fd6084c3d887ab11060a545788af31042092439a87709bc306344534919923202426efc5750fc1377617282c49bb7364457c4dd98b5e1d8227bc5430a8a12fc27b4dd78832229a6eac309060e0e3a6e9c0e508320dba6e8c343073e373e20c8dcb114d37365aa87629b9706341b74dc98c9a054a6e3c67515dd245603589ab12293716444873e9b4721fc2d688849b3b365c5584d95838212e2693c8f11b1e2be46938af30a5622746df8d949a4f36fc6d183c711e2363c57c833d0f6a368425b8a2f03ca230435b8d271b39368653189f31b41370e0f584b69b831c345784dbf904236f619e87b51b0923de47b800e9b77226c46b4db981ba032a6dbc6b70c712f965f283ee92f7270c4bd4db585f60be41c74db3857e0fba6cdc4b31b360a7a4bcc9c712f1083e107820d07dd36c616283ee9b5f0b841f74dad908e23726d5c82111b936a61f883f306b60b126d3c8211789369612b87190ee136764f98a2f0c96367453183ef0c62145c293876f014a1c5415f8af49b47298c4f988f1067a1ed42598da187f2109c212842315ee01fc2f588a50fd6221a6c7c89b1b1d367e16083ee9b3b224c5a185230c69366e1fc8b549b3313f43ad4d978476308268ec35d1a393656460864b0d6e18ba6c9c5230c5d364644d88e91b1f1b2446c4d8d8bde07ac6c14d8b83ca05cc0e74d8987f222926c3c57f09b9361647885ef1109360e60c88869b0305a41f84d7f8a0e1d6a6bec3f707de06545a04c19902a30624bfc9c512fd35ee3a087470e2213ca6bcc34b08c60f6223fc6770cea0bc40ca8b5900fd11f623f809f08f935de18c82c49aeb1acc358807e9ae71ab4357807e888301ec03e84409ae31e3c3ba4d6f87020df40cf810a9adb2b2c2008ada96cf2d9c6b5c0350ebd35a63868c629acf0d2c6b2c44f071d358e117875c97fb01145fe4d61908a11dc46b4d5f8666) (ReplayFast.packedGroup 6 0x294c00b801b0032271a779c407068a31fc778c3d90cbe2312777c68318fd003e2b7898f00d628340074eed8362030c0af4eeb8e1a1e4c3a14ee98d1e240c4ce4ee7803226aa728ce5101dd3b9619d88869dc71f0415540618052009c03081369dc314243b14edf8a12185a201cce308063b7610b8b329db7140c30b4ed98806243a2fdc009001a17ea76bc7c705553b563fb8b329d9724647658b229da71c3c55c4ed181ce04ea767c8b5116620743514ecd89de1502765cc8309ca23da764c94f16453b1e3d48c009d8b1c4c38888f69d8717cc2fa88f69d8308341614bb982222ee268dc67f1a353afe2278ade9877193c61d4ebd89de183275dc0a9015a0a0275cc4ef0f3e18244448b6e9d6f0bf4183827a9d6b182c3088e8309e2320a5a2c5f5168913962f984e50c11392e1c88dd51c96046a759c3f911693ac6277874696e7057c5b982aa9d5f1cbc15b87e29d5b0d142028eab81d60dba754c1c1096d3a9e00d801700893a96025827e9d471f2c2ca87d09d371c7c3ff8e9a9d431c8440587609d3f012c2a24e9d8e3e3a6e3d1875c9d3314c43c54e5d8e1e20ac72e4e978442338a74ac2210e8d2f6e1818bda88ff22d423f88b09d272e445694e918ba2353a747c4ef155d3a3641588c29d1720d43c04e89876a100e1a284029d0f0dc4742c8890c061d0a741c5f30bea2ce2740ce75111e39fe2fc88fa9cfb1ff403589b49cf712fc2904e7994da28e459e4e778f422b9266dc74319b60dc273ac71b1ce717dc4474e7184a209345924e6f8c92185a736c213190d39ae3af875b05de08fa201c4031cd308741b64e678ade261c6414e6588c62d22731c9291271398623183909cbf1774410887c9cbb1d0459187ef121d396e2338465167939661fc836c9caf1c3c4474e5591fa24aa729c15b16653946494891098ab167c64146b39c9a1acc358880d18a9299e533801b002e00644cc4e4f868a223a723ce4702b9393645888b508762032725c9311239392627886089c8f24dc5914e439c8639161dd83b11529390e54c83b5155939061d4839f152922be1fd88ae9c7f0acc3f24e3d9c36136431a4e3b889e10042464e39858235f271bc9bd1942273a71ac107086a0dfa719c3ab075229f2718c1c702f138be1df804b050138b6585879d155138ae60c807f0a161d82714c319063a0842713c2630f1538961608de50fc5388e6f287e09c43028c2e88e1f8fd2289c1614e1d8f521e0270dc047008618d2652c715194938466818e109c2b385470ccb150fda2c2a70bc1c702ed385658a8e0d1615384e6a887ed0e7d38465fc8abe9c1f273c4de8e0d8e1e1cfa6b5c0331ad5382e5858aa916221c3464f4e098e5e0d5c44b4e0790ba21a43f04e058e5a225a701c5050aad380639487809bff0dfc1c283570481016605880589bfb05dc33d4dfb8022004c1af4df98c3a068430b4c5785be1f8a517c01d06b228ba625c031006a1862523c07b02ed290e0198031070928fe02380450f1528ee3f18a378ec2288e1048a22946708845b84a2f81fe28ae1c0837f05da0902457c345075a22ba513c7e105ca1fa2511c2e1047d287e1a5844f07422d2250dc21f16d9285e3948c4a942723bc62b402393e6008a508c9eb1435281e5038a1693ef282c50949cf940628424e5c9ef1395271e4f189c6938b276c4e249c393fe270a4dec9fb137926ae4ef89aa9353279c4d4499993ee2662052c9d7014926364eb898c931327544c44041805e010201bc9cd006d25d6012897480b300bc02c4055805e015202bc02f00ad013e054804e809b02a4026405181520142027c039009d013601c804c80a300e402840a5939e029200dc01b0149006600c80a4802f005c0524023945e008a50dca270045285e52180229427291c0114a11947e008a4e5ca2b0045271e50f8022938b285c01149c39476008a4deca37004526ae50d80229353288c01149999466008a4c6ca130045262650880228137026c01140998132008a023c047004501160228022808301040114037806e008a4bac9cb0045027604e80228087010c011406b92ea01aa007c975001d25164ba8944812326ac0484901935624024b4c9ab131925664d589a8922726f44894903937a240a47ec9bd11f9255e4de896891f7270c47d494b9386252a498c9c3126124a64e189289217270c485494f938e26224a4c9c712b124b64e38948924f271c4934921938a255a48fc9c5129d245e4e2892c8bf726642fd409192420242489c91f012101ae48b806a922324440354903922601aa007c903001d2406480800e91fb23f400748fb91f6003a6b4c70f16d51e463c88d689897006c6254b27807a2c9a5fac0b317e9350e00d8d4298a3011c6284c3d91da30f2479c02b11e535c63868d7091ff204447f4c85875e32125f6c71517d92f0e44c8bc299b31e4c66c4c5b8e56316a08dc03b02350cae056832a96c31c9c5b04329815a0ca20edc0ab03b5076605581d881df00a407740f1805203c2114c02b045108960158224844f00ac113425b807a096a28fc03f0a3d148601f852089eb00b427a44f3805a13ca027c027009d0136013804c81e700a407945df815e177a028c02700a103b601480ec9b2f0f046cb4389808e0e22626c0351899312601a8c4898bf010c62f4b8b913a2e2a29ac0470a69144601a851080b3)) (q (ReplayFast.packedGroup 6 0x26a42388d6111ae236425a8843038202926e4c015002600440be89c7073e004c008801502a6071c44a802f006637247ff87b1067a1ed43d589fb052a27bc4e1824909de1c3465287710e7e273c41087eb0fc60c541354fff8026004400a817d138e0d0444a8035006626ac7ff83f906da08844fd87610fd62044802c8a5140d3ffe0098011002a05f44e38153038e37244d58fff068212ec0e89005138a03a43208c3906e2272c11087af13f540160a98013002200540be89c7038e37244d58fff200707b425d4fff802a004c0088341112a27544e68035004a00cc191886d0ec227ec110836d06e20a041fc80e901c603ac74288b3140e3eec4478fb70e223b1459c89091906013c345863d1d7137260098011002a05f44e3815306822254018802f1ad627ec7fc89ab04420dc407489db03da37227fcc02f00663ff20e3c895005e00cc3c68d6b13f61e747ff4153802a004c008817d138e27ac0a983f908220fec50389a911661fac4008811140627ec0e38a0b08b2005400980110e1e225463d88c31932272c4108ec713fd2d5e3ce82210e81071e4598801112601d40098d61058a2d5c052847911b2071c1f94ff5814a35846fd4b578d9a2d5a7f9c1c90291290e4498ff28a9b11e46fd41538026004400a817d138e27ac1d8834102a631944e241538026004400a817d138e27ac2a68a0b076219344f58d8f089a054a2a6c3b1068231944ed8341006200bc22c8391091e04440e8814882a700c4017815282fb01d40398031005e0d5452189e707f23fd42a68a0b1ff227ac2238e11074a3fec4f9817d0c7619044ed815382a640060e8848e82fb0e941a089d5139a00946bc83d711862f745f38391091e12340da830303f6030c0be82cb1646243c76589370d023bb27fdc03500621aa430f4ff98a9a282c7fc80150026004452183f906aa279c21b8ffb140d3ffe4ef8ffd867a0a7a7fdc015002600444538d790cfe055467f867713e61a0c4cc4ff986aa279c7fbc6b71a051536364801500260044449889511b22354410883d108a210c41b89c3014a280c0e487150c6618e428b85350a9a35ac4fd878f0edd3fd61aa89e7112611342318a0b1fe7235c46c884510863fc636e80a49fdf3a0c7f6c94704493fae3c08787108209927f4c7110e262ce27f3c8d71fcb1b7436d847301493f8e12989aa9fc30c2459e4fdf89e213a45994fdd8ba219ea1afc013002210dc213835e9fb71fe420988aa9fb3191430d4d11844634427ebc80b101201fa7eac07b00f2207a7e9c7990ee93f4621e843f00fd307e45988b10eba068c60f4fcf885e10c46ba807f0b6222c27e6c19707e93f2e1f882e307ed3f260dd87009f8f0bfc0fd82a89f8b2f841fa83171bb93f0e11d875c9f833e4439f4fbf8e823ef6445836c9ccf07040f744cd911e19a433684cd0f7e1ae42ca8e66901f086c4074e8b8e4e3a2a7ddc4171f731fe44524fb78e260d1c4474fb5807e243c7d34c5198a218ba7d9c88f07220e3c38b81151f63045c5934faf880e0dba7d6c3c318413eae0e181249f531ca439589ce9f4f17140dc8b229f4b0e4418283929f4703741a4836e97a3186c30e81a317a1387e44a8e1e9e4b14147924fa18cfe1adc37f4f9f8032006c0214f9d83da054a7cdc6b918353e661a28f1c9f2f20d43c14f95876a3a5a621c5e718853e4e39088529f23137c30b4f8f8a16343a7c6c0af0152151452e4f8b8d7223027c4c2210f3a34427c3c5ed0e113e1619d84b69f0717c43344f818c863a7a7bfc33b11053df606d861a9ef723ac45a4f7987ae3dde0fa82cd05553dd60fc82269ee703a409b4f71836a0c0c5914f6f87ae1ef44614f6d83da1c0a7b5c3af18c93da62a484d10a1d3d9e34a861a9c9b1abc45a4de39c9a1abc6f14f658d961b1c7534f6381b618327b0c039007a28d4110827c9ebf02cc05b83ed0e092f2640d8bc89ea33aec1108a689a4b3d443908807006600d43b047c58f8a3492310c031006a27cc35486208f8b02cc05b87c50e113d76354861a9eb71c546544f59913a18ba6f1ce4d1bc610e46b94f578be20d14071815b01953d56140827d05f20caa7a9c6990d7e1c0a7a8cb870876284a786c71f1e19269e4898b23134e1af42f8890f1e9f13ac7a6c6810c113d2e03185c50a853d260748ce89e8f03a43064b298c962ca27a2c40b114d3d0e17e830704fd3d0616d88a49e7f10244524f3d84fe09f4169832a9e771fd44524f398a6618e279bc719049a1dc279ac6171e67134c798c5a30a1d3cbe48589109bb31c846ec87210ec21d7442e87af163e1432796c5f10c113cae30089111e53223c38d88fa9e4f0dbc06d861e9e4b191c30b4f238176046a790c6490c353c7e34f861a9dc7191c76f420384063b8a78ec3b318c93c6e0258e9f0a8613842904ed98766325476c4e179c2e19ea78cc5cf0b0d3c4e78986749e2f1ffc3ad4f158f461c7c408875c9e27071c33d4ef98f42012c77c4f118326033c0844e7b8a8639ec2a24f0f84a62f9a6e5c3451b953c363d28c0097b70d141b783d907ae038c0da8bda9e17244c4d386bc9e13201c45c4dcb880a372a783c59f121d3c1628b85429e07085c1b84f01900e1d8264ac345080a325277fc2a10fc53bf620488a505a20f5a77dc46708ca2c8a77cc0630b8e150a77bc7f9143539861a58e609deb) (ReplayFast.packedGroup 6 0xa527fcc3b718c93f9e449835e9fbb193c3194fb381d6182a7b8c8e111b13b562f88c6a9d6b2fe44f54e8188d62c8a6dbc407114935ae32689da9aaf3f7433b4d558c92357267fc9db06bf19343194153802a004c008815306be23ac5034caf844610341b6435f82a600d40188015002600441af80231aba1bcc30f435f995e054c47889eb074a0d7c5058015002600441a089d5139a009467f89a906aa271c2088c67165611641c8838f06da123c0c4868b11862f740d5830705b62cf267fc9d5139a009422984011a322f3c77e8bdd07b20f5c24781890d16243c7b84caf82a623c44f5835f17f2282a399c4691baa230a2a6c9d5002a004c0128011104220d446188c1138611a47da878f18150d7e472815285ff0afc3f1417d99fe008a0a9c2ff1126054c50586c911a9054e17f817d13d6054c1cc80150026004444a89d5006a00940198caf06be27ec3af87610f621e8c3f587ff102226ac4e18a03140e329438a88230f92229445184131182094465488c3082a164c7da435f82a60e640be89eb05fe00540098011195e0d044ea89cd006a00c4399845907220e3c1af835513ce38445968bdd036e3754591892313821534011861f1ff619fc5e78a068a9b0e646ea838f139a00540098025002215344d58253049620c47618e568a9b0e644ea89cd002a004c01280110f560f144e189c504ae3b0c7d9435f85fe05f44f58153073200540098011138e0f242a682930f6a1eac4f989ef138618f4277870d0e7e1fac44185dd0a761db41af4733802a0044009889305fe22540a9817d13d61ccc3c189c307320d04017803308b20e4464c838f139e094c12c89df05320c8c248848d07f235541e289c7082237cc5034d5583a2355409681ab030e27ac22c89d5139a00941e5835513ce19143258e1107fa27cc4f78bdd134d35560888893006200bc0a583cb06aa18cc35b8e10825b07440888031005e18ec096814b13b51cce1cc83410e6532be4498341112a1e346b589fb0f1e27fc3c187338492180e22c838e85ff05f44f582ff1416208460a435f8a2e224c1a084590722231c0888db685ff208400a80130022224c44a8035006620f44228843106e270c0528a030e2a0bfc3b089fb0f1e1dbc28b86dd1aa90bfe4228843014a069c41b8a03002a0044009883d1386208444a87eb10aa35ac4fd878f1c1e22546b589fb0f1e1c543b88b6d03e61dbc1a089d5139a00945c687cb0f92130c17f85bf0b222c8c48e894f1d0215b20bec89302fa282c1af88451086029423a8d5686bf224c7f388d482fb32bc0a98399002a004c0088341112a27544e68035004a00cc0be8cff13e60d7c5038fff0ec227ec30189df07820f1c4e389c51f7603a46e983711ff2086c3458eb48c0727ec1cc83410f3a40243dc8603111e402c3998ed511491cce346868b0e261c441cc834113aa273401288a10ff21cd43998c8306da183459c89e301be0f0c4ed500b9a7e228a301c79d068227544e68025201a228c45387f90fee402c39e860306e2278c1aa89e70816118c75a824b17cd402e44489d5139a009430887430316402a806c88913aa2734012868b0d1a17fc39f87430ff2402e10c8c9ca01327ec00a80130022280c3f6870f1146383c803c5ff111d3ffe00a801300220d0444a89d5139a00d401280331ffe27ec3af87ff0f1a1ec43d18a031356270c652871510461dbc128824d111e230c4608ec31f4d3ffe00a80130022281c1cc87eb114a228c0c7868b068201d403b8731103e1ee47fc89ab0f3a3b527fcc39913aa273400a8013004a00441e083c7138e27147dd80e919060dc410d8e83111e3fd639b860c9dab063c345834113aa00946fd89e306aa279c2048d0308c62cb448785c917ce37544dc8253106137ee74a82211b93181c1b8435f82fa0d7c45a417d82fa32be00a8013002200d4018802f0c7618744f9863d0c82272c4ed85ef0aae07b40a581c18c5a1c1a0bec67f002a004c0088153068227544e68073004a01dc0be89f3038227ec6578a070d6a228c45382dd0fda1fdc4e78d3f0d7e37246fd873d0c22062c1b58c8313c63a0c1e08219135537ee0088015002622240a9839911260d045b78e8513960dc42f7864b13c61c1c31983c303ca317a6e4c0150026004444a878f0f3627fc4e58d95906a3b1a69fc88f0e661822657c17d13e632bc1af88b2995f19fc00a8013002207044fd83411002280c387888f0be21a644cc41c1912a00d400a8013002200cc3b087eb1022228c503417d8c8a35720a9c0150026004444a8035006200cc0be89c702a6008c6ae861f0cfe0704505854d142232bc50388a3114e31fc3f583f913521d844fd87ed139e365422683e71a7e230a6cac6f5096932be00980150022054c521cffb0045153600a8013002200d4018861f0cfe071e6338ffb140d07060be8893148615347fa889310861b6c46a415382fa224c0a98dc9141607040e388d711b22114421885b1b2a02920e3c4711bf507060a98dc9141607041af8cae8383070444a803500661d844fd81530026004400a817d138e281c1cf81c7002a004c008834113aa2734017802500660db41b782210436088c07180eb13be0cf47fc87b50f560a544f789c3049213bc38687750e7e146476a41c19b92282c0a98013002200540be89c711260fe44598a07080e)))) (q (q (ReplayFast.packedGroup 6 0x29618c80a5109a0b120bec34300ee27ac1cd8015002600440e3867f1406281c69e817c9ea723846c74a0380ee27ac1cd81c70cfe280c1fc8f7a9e1327544e68ef1918a2f747854a03868600c400a8013002231947ec8022838f00540098011038e27cc5018ed51331280e0088013002a01dc4f5839b0686071c4f98d3d140e1a6432080e9024e01cc6328b450c160fe4206840f07f622242f989a90c220dc435f86770cea05cc2b081ef1406272c3258eb591d63d4a501c9d5139a009431084eb13f6244478488fb1172280c0fa87eb0f9d3a0632286189bf701dc75a41c7802a004c0088077038e27aa6dcc5cd014934f62088c64919738c4052831907ed188631f8d3c8617173c31c40779196054c018803300ee278c210838283831fb4707407780ee282c46580150026004418589ab038218844fd4d6b90522462310c035006618844ff8a438f4630fa310c4c3006a005400980110066094c65289cf0e421ffc3b044c3806a00cc3c68797201907061e88015002600440e08a07084e130c4b680110026005450382210f3a0e7c1a1848706e20db40c5841d05ba34444e784f391de37ca261c011002600545038221073e0d0c4e6802506e2130c4ed84f316ae1c4c3888b3901c618822a6c8c10b8619ba279c0110026005450387eb11da22ca261c39f068608841b88015002600440748a42838308843ce839f06860f4424389d5004a3eec1b8836d083227bc4878c831222259449a897b1a7e070407480dd02ba15344448743098613cc7178db5065534fe235839117b706dc46249ef8fee3a54485c59b114507061cf822106861e741b6841906e20f4449a890b0382133605e815c83830e7c7dd802506860db420c89d511461fdc488892906e2276c0f688f1099a3a140e08d3e899b276c4ea80350062005400980250022008c0778653018213344cc86950c31242e4ed839f04420d0c3ce836d08320fe41b88fbb02a627544e68031005e00540098025002222845ab8dfb1d2a1c3c38987110046166c4e78b39121e02ec1c88fa5089a2c8c1f783f10b6e0afc0f68653014a070c0a5454d86862734012888f1f6e1c4459c81151b710c2e2a68bdb11963a04322807714162f6c2a688cb1d02242c1cf867f04da0d0c0a989d5002a004c012801113e61a2c341868d133219344e28f9d18ca03a435f83f9082e22841b886750cee320c488856102e6252c11381f303f207d41c7888f0f9e113418589cf07de16dc80b490b873e18ec48589ef06863eec32289f30d1a40846b54e81921627bc33f839f0686005400980111d0227143218dd3067a407c4fd8fbb1de240864ea89cd004a1a2c074837109de320c10d8e830c19407e1cf834302a601d4017801300661ec462a87ff05321fac12488a5071e0fe422683ef062a0b127cec46b022e0e42740c3c71f39242e3da8035005e17bc325855e8a9b2f6c46583d100ee282c01a802f002a004c0088033067a23c42a689cb0f6a17bc14c8d850ab20c743bf826a8a9b15344fd8c6918a91536136839f0686275400a8013004a00443cd88a711463eec20c87eb0fee1fb46418911121e273c485854d110621fc2ee87ab13861c34447901f06e2086c39e8e810a7614fc321804c9d0327544e680250a36146459c80c707223e94740501f8e1a24841a189cd004a03041b5874309c62ce412b8205071e0c041564c55806a00cc3d8876297b7232c00a801300222f6c4e2801100260054503842718a90c2e4ea89cd004a3a0c48c81f303ea11a46da8dd5061531560088013002a281c4778c549fcb10747f1c90312e1315600a8013002232d445a89990cfe1aa476a89f297b70f1c80f48cb80ee279c5ed88ca838300d4018802f002a004c008863b0c7a07040a548cb98aa276c5058015002600444658a068383272c2f781c10aad232e0f680130022005446589c7073e118c1a58031005e0e44088864d0295188600880150026008c329862098ab00540098011140e290c50580110026005450383ab1196271c231834b006a00cc32080e9071e31544fd88111d3a1d8c4e187b11fc531561b8824913aa2734017801500260094008803303e6088c11089df067a0a643c687b50f5627bc4e184ef0e1a1834308873f1d5a3a0c62a4bdb93ce01dc5ed89e314163f941cc83ab13b6407e3268f9c9fcb118c1a589d5139a230c6818bdd07220e3c6ea81b70122257c7f250158fee1a2c4514fe58696118c77e815300620054009801100660e041c183c107f226ac45283d704963dbc1554bdb94160e7c5ed4ef19896008a5edc40708c60d2c4ea89cd004a229463f8efd1186340c5ee8ef11b96167c5ed8ee89f3b00c40178f9c80ef40547f28076a03b0e0424a8382a03713042b6501998fe271a03bc8e900ed405e15f80a480ef01dc6dd501580ee23a468b501386960e4a808c90312e2106a807c6390c8e14d2806cc3f13fd402600a80130022224444c89c3006a00cc3c6878f0ebe27ea7ffc0e91f5d3406640838280ef01dc44d8c518dba11d447488d880ef211403b48cb82a600c40198437070501de05285d900ee232a58cc42107dd232e4748d0080ef0294426807700ea213c00a8013140600444e185d30bae17644eb807308e2232c46789e716320d2c5c189d7002a004c008867d133217c40118c510c7219240924ffb8732) (q (ReplayFast.packedGroup 6 0x2db450d9008a03f39c4591827b05ae243a80bc2511d6e1dc26f1c8ef1bc5403610f900984322cca802c21b068e0dc2780c3451cad3ad6393884b05fd290e1248a429d0b237c46b4db9932635560258d551d3d36563fc8d0188262292647c8590e0931563938d9493b71e7c4ed4c4b881a088c1ba4c138a6a18e2521c327043e09ea4ffc4ef1a6104b6025812c93f710544f9c689114d27ae35d88c481cb1064072837493cf05dc33b49e38be2277e341860893b70884674888b16dd275e41f84c293ab0c8c44049cd89c61c443a149538646123247fc6bf0ce9130e2f3887c82a7018c2ef412d8a32150203bc45d167901d641c87e080e719d42ec87e0806b06b40d788c48067237442e88d8806303a4734402f83da12c2012c349111d005618282f90919004e3908f008023054c4eb8031002a004c008803300ea278c01789fb07060fe401289df18aa1fac47f9004804b00540088013006a270c03a89e302a600c4019802f13f60e0c1fc80731b7201dc4f589d5139a0094261848d091e0c9c1928253071e222c1ca87750ee206ac68089e70b8e06242cf8b3c806b00bc4fd80350066290a017c0150026004401789cb0c9604b213bc34f0bea223a017cdb900ee27ac0398c13091a1e6c13b89e705f200bc4ed84ed0e8e1cfc0f9826f0e1a096c194895312cd00be609827713ce09243cd8db900ee27ac039848d064600bc01982d3064e2db44ef89ff0f560a624edcdb900ee27ac0398c13091a09dc4f382f90f36123c4ea802518960624487896513b60ca44f9826f1d61279e00a8013002236e4039807513c62f9c4d488a5191d09de3cd807713d636e4039812d0c76304c247848d00ea27544e6802505ae279c0c4859f1222320c4a58e85072a0e3c0d5888b069e0d3447d84e30e86089413b83250a8a15042dc89189d0b27544f3859f004a36e403b89eb00e604b431d8c13091a0b5c2478189121e264c4b2879b05f2276c19489f304e613bc71bc5451aab15042dc85de93cf36e403b89eb00e600540098011025a18ec609848d05ae1e6c247807513c6054c01880331a02312c27685990fee15145038273203e277c1c089e7078a0d2c4e2812b0721312e00a80130022304c680807713d636e4039848f091a312c4ed80229a03005400980111b7201cc03a89e317ce26a44538c8fa03e281a4edc9db05f2323a4edc12d00ee27ac0eb865313b5323e0a98031006601d44f1838100ee2754012890f12ca0ca41368d55079d312e3cd807713d636e4039812d0c76304c24789d5139a009427786110c12061444685f50be63a14488838f03e623ea609c07513c6054c01880331fe1282e2708b32919713bc63d88890c1901ce03a89e302a600c40198ff10022004c00a807513c601dc4f5844f1352407c5038459141611340a9807311962244609883711ca312c46d900d202d312e4728eb511b5304e00a8013002200d40198c131c6d232e03b89eb08b2282c47288ca825b01d44f18153006200cc1c183f90022004c00a812d069626a480f8a07114e01d44f18153006200cc1c183f90022004c00a807513c604b41a589a9203e281c33f8c4b13e61a2c346807713d6323c50584591b7227544e68025114a230c5ee88c5091e123417e81af05ae2cf2647c0110026005403a89e3025a0d2c4d4901f140e222c680867f189627cc34189990d86408c1fc9021089a0e1c4728bc31196236c4e19009191d40863619020a04701d44f18153006200cc1c150219b7201dc4f5848f03a22394381501f82a600c40199001885a0e0a680c07513c6054c01880331a013fc61fc83829e1313a4304412d80ee27ac096845914162394096807713d61164505844d1b1d3ad63668ff0825b04b46dcc077074a27aa6aec683114d04b61c8811100ea278c03b89eb02a600c4017801500260044019838107060fe4247848d03a206ac0968db5029627141e7812904da35744f98f09140e35744f98153002a004c0088eb5133217c46dc888f14161c2c65b4f09802200540098e6913322fcc44d8f09141539a62f886830c1537ee2068e6899ff10341b68cf585a6123264dc6490c3905f63d5878282830d0c1cd8c9a814b17143b7407580ea01cc1b080770282112c6fd8a0b11361b240be89db19fe33d403b89eb02a601d400a80130022113422789a907de029446e4cff8c9a00c401781e30242052a67ac34300ee27ac1cd8011002600540a08a0702fa276c67a84110c9a00c40178cfe9bf701dc4f58011002600540a08a07082205f44ed864d06860e6c018802f08b20e440888cffa002052a0a0c141141633fc35b8dfa99ff23ac03b89eb0282282c22c817d13b6004400a80130c9a0d0c1cd8031005e33fc44e89c319320e444e781110296074424783f91be533fe03b89eb0282282c22c8343073633d40be8cfe9b7327544e6888f11862f741c78d3f0ed224740ff895304b518de18f8482828305f44ed864d11361b2447088d511b2232c18f901f0c6e05040908db90e0d18de32689d7006200bc0a5863703c62d7280fc17d13b619341a1807713d60e6c018802f19ea053a465c07713d6054c039801500260044226844f11b2235c4d486cd0d9e1b0c4655017857e11dc1fb500d8d8638c27bdc67f0e053b763418c669d5710442464c91843a3b72501c40f1d55071e1cd844f1921) (ReplayFast.packedGroup 6 0x161c33a8a670e3e1c944c6863b1916292c63a85f10d061c7c53788950e1602dc05a860b01b603a452986091aba228c2ce83f905ba1fac1c1874d0476220452788210f2e3cdc3b784bf11590ab631d87d7113e0254049809716f21dcc393872f0e5a2634156839909523bd45178a631916292c0748e6914ce2d3452b83451f5d322e448864f023e304a517c097012a024c2548ef500de1dcc3978245145e1cb44c687d70c3e03346454cf38d0e228a645c72d0e4e22448074a2f94d61dcc3938a6f113e2de438580b7016a02c403884df211a1cfc3a185510fd608845278c8b110112a631d87730e5a1cbc4c6889f16f201c467984a90c3e1f56323908c89531cb4397898d14d61c9c5378cf3055a1f5c44f8895016e02d404a809300de01b404b807114c64244517824107060fe46ae8a670cea2d343ea87db088e12a44414a2f99e61f5c44f8895012a024c037806d012e0f04517821307060fe42238b4d210b35745334a2f8e1602dc05a80b10e822dbc3f59084855b29ac3938a6f0e5a1cbc4c688950e1602dc05a80b1055a28bc679838104261d043a187eb09be187c5318b6f210b297c3da855919762202679c7d7012a024c04b80db019e03fc33b8a631cd2299a517c7d7112a02540498097145e28ac53180db019e39a484242ad94d61c9c537872d0e5e263405c87b90e160254049806f012e3bd41228cf30fee1fe484b8a4f076a28cc1108743202e378415684bf193d0ab64e980a71222283c156824d11f5378620c8de106e90ab650780a713a6244464188fb12420d1c1568204a12f02d4058809504d60a52679c72714de1cb4397898d01721f5c3858a0f016a02c405380950126274c04b88a30e821cfc66c82230436137c2cd8a4f052a09243ba84bf1672320c346868914c6299c30f80cf0ced1dce44f8b7914d61c2c539877318831fb43a04b7994d602dc05a80b100e21e343cd878f14be29bc84b88810efa156432890908faf1c2c03886c919e6310453587d70e4e29cc3b987ed0e821e6c3ce8a5f149e191c8488b788faf02d43648a7b19e631045358a6f016e1adc46088210f1e231460d882314e61f5c695c6e711051f5e22688950e16283c05389d30fd61f5c45188a50e7e1d041fc818f05b2166c1f78e5b14ad310653d86b718822302679d09914be34ac3ca879b19e534ae84c8a5f0d9229ec35b88910e1602dc05a80b1012a025c46088c51042113484e861714c631045358c7b16de1fac3f682131106220453987270e5e1cb429a87b7131a18d408f826b17f2340c14a8a5b14ae12a46954c418e3e1c84620509d816e02d4038908d0e961d3c440509b8cce1eec46050998166410c52d86c9185629ea84bc06f00e21c9c38f881ea12b05d452b50938d06228a848c4d50a25423e0ba867aa11b1354287508b89aa40ca7afc6c91ebd422610782649e070d1c781478991221e22843c3bf009604da674c3b519d1421633b8a66a107041430d50818e86222c1b8507f867a21fa83ec63d197d3cc658f8f30a0f72b3c66b8acaa0f30684626801f021541de16087e6a0df0e041be819f20dd41d61aa837d20e710a4215807ea0e30d5c392838106fa1d743af819f0b6241be178807ea0db22443f1506b91260fc41fb81a305c601fa834c4e10c0e0dd41b782db03ee0d2459950678b66068c03f4e7f8bee39fa832c19102f1418e41f86c70bb541863338f83118a170c0d980bd02fe0c24489891d164624ec47d8ec502ba417e1a8888ea0bb20343578d73181a10bc4594e478cde199c0d981831c8d203645a88b10862303221fc80d087e22d282dc61f0eb20e0a82cc5ef0ca21bfa82bc7ab20ab09843c14c6d8fee31b2829c47511b141464718851209f11cc46b504d91da412e19e8886a0931a547ec504791862f7401a82fd1645359656e8d651599387e1ac872711260d5c51f83551c3e135c3c0878b0f560992465c63d11954116082837ea08717bc4788708a08300b40158746a07f09dc1a688faa07b01ac4da87faa0771cd47de50399496006400d8017138940de1a1839b071d3f3e2a88c4c802300447e74fd180223f427b2c0111ec93e7e0088f9e979300445e44fd780223f5a359c0110d65307e0088c1e97a300445e8447f802211fa767c0111d9d3a9e0088ea69c5700447154e258022389271cc0111c71026e008809a9c470044711409980220262021c01100850276008809c808b00440224e1b8022386a023c011008d28fe0088a3e9c7b004471e4bf580222fd26bac0111ae930660088c189ae700446b94d7d802235f26f2c0111bc935be0088d6e98c300446304c4f8022313a606c01118192f060088bc0942700445094ba580222e9261ec01118791a8e00886a296d300445b4407f802201fa5a0c01116812036008880ca06b068c0cb83f2a06716c428750318b461612817c6a916fd40b617082c2971b10dc4768b8d205720644594b8d91da10dc45a801120560f044c68c3d133223b421b8d75004617c44598801181a20444e781a1137a09043878b8d070540ae4c688ed086e40ac19e833b1166004460688111bfe068445a502b802223b421b8bf5097540a61cf8ce0a04f238445a50258e4e22643c550238e4e408644e878a9bc700446f148ab882222aa407c4f109d2203a80fc727106a1e12804c70d201a402480b901ea013))) (q (q (ReplayFast.packedGroup 6 0xac806480f8056203a6ecc7ff1bb139c601e8e709fff0d147ff4e7993fa39e269ec3af1a7937ee1d68dfa9f1f204c7c74a1b8f26286a710c5d91c4138be3d08e2e9def1e4c77b4c079136301a82bc84120ad3e9e01f8fa69877227461d4e278e56389a83bc72f20ed4096423902485a319147ae420385a2080a760c3151d810fb62e783ec8e9f1d3c845502d841240b27d5c0d31f553ea63938fa8a13b01b400c80170036270a84cc06d0032005c00d8a10a12f01b400b801b003228fa5fec06d17f93a9e00c8ea6a12b084c26f8762a10b0d2c5c1506988c62f9a670c39b19c1418622c900f84a640da7f1c35b112d3f8606e83709f73353c33a4faf80960ee41404f5f803a04226e2c105078a0e026a4c459206d34ce16c82d504f534b61048240883f3f8c20f4c758c22036c1c24bff85821f8a5ebc6550c35043600e810c96f3113c6534a7b891e124c17d832894ef1e3c5b64a7391c62f5a537cdc50c1129ae1a1839294c7045c09c40b78e2602da52fc82f11860c145074a5b88123ee252bc01f0211294e16b82dd0925293e16a8328949711744624a0f8e1a1dc23e2c70d0f2633221f6c4d70a690ab640088b0816f07cc3a040b58312123a059c65d0f9102c6208834306dd01b605a83ed016e02cc03687010d6e02c4156406d80da31d205acd3300da298c32287c480db02d452d806d11e219343e240b580da193405a49d3882a263634688a692c3104c45282d70925246e34584eb0c1102d605a8a7b016e02cc1f68c2b0e0102d605a806c915b0e941ca40b58c9a02c605b80b307da1b2438040a781b604440a54097a01613d204ac44d186d024e074837480e308d41c1406f88b62ffa036ca4b00da29ac03883bd14b6024c0378a7a812723a47af406f80e20ef452d83ed16f229dc05b80b50166024c52f806f0fd623c43828da71105024e1f680b30c96410a038c64116f229dc50780a7012a024c4e9809700e21adc36486bf14f6299c34185f10c16182446084e920c101c63208a6f07da2de453b80b70166025404980970e02192c52f879b09de239453d806f0fee1fe44788a5b1f5e01c465c80b113c6299a058cb7914ee02cc1f680b70e02192c52f84ef0fee1fe403887ed14e6283c05389d30cee19d40aa858301621884306868d114222342f985f5122223ec0f881f5131a0f7484a40b196f229dc05389d301ce01ac48a8997129a054c74f822503e207dc4c6888f02ea1804696407191121c4438988ad0c1901be277879b18f6232c45288a30e8e1c44389868b05b222b2036ca4b0c820fb45bc8a77141e02dc05980a7012a024c4e9809700da192c38086b70d921afc53d8a670d0617c430580e70c1235744518f830cce2304462859112c101b65258a6f14be23c452585fd00de246c0498095012e01c452b8a4f14ce0fb45bc8a7700da296c7d78a530cee02c44498ba9079e0dfc067810a816302c433b889706aa35227d7c641141e029c4e98411163a319c59584eb0d1a41a2527cb7914ee17c434186410162182c0748a530c12357445184df09d6138416e875b0ec222b43c682130476293c025827d03fe07f44474a578c822de453b8a0f014e025404989d3012e1adc36486bf14ae29ea537c64107da2de453b8a0f016e02cc05380950126274c04b87c50e0a3d7c32586b70d7e29ec52f8a5794ce1a0c2f8860b01ce18246ae88a31f06199c46088c509d6258616e81b30b863f82037c3ed16f229dc05b80b3012a024c04b83f914ae0fe40388a4b07da2de453b85fd016202dc0598095012601bc03680971f5e25846ae88a714ce1a3434586bf0e02192c52f900f14a623c42238355112e19dc44e8ba902ea29bc52783cf1ade1e540258253042609f2807c641141e029c4e99069163925861fc896080e301c41fc87eb12c32de44b04faf8756292a52bc7050d7e4212038c7eb07da2de453b80b701660254049809700e23ebc38240718bfa1fac5bc8a77012a024c036809700e21ffc4788a5b114a10042088a5714a60d54451868314ce1afc67d810b19ed3ebe35f909314cd34ee20088a49953042c1c1491b94960e641db83bf14a6293c11d891a9917104c2464b7991d62de2632c5830ce92de67af8a7b16f21fac05b80b31a761c1435b87c518ca29ac32686450c96292c5318a5f119603a45298bd717f2296a632c81116f334ec45847498ac219d2156ca7b08b2231453d40b18e9229ac0588a6318ca0ab453b83ed0e16192c52f8b7918f531961568a7711d61f1258ec3b718ca03a458e4a2f89b214d23eac2d7091902c63a483ed112201c451784d5211a1f5430d8c8b0e5e26340668b7b0e9229ac04b809501260fb43ea861b145e1354645872f131a03fc77a870b0e4e29bc3c784df0e860884527806f048a01c484680b50162145c2a48d7104920a62645ca7319161d240388a2f211a1f5405b80b10aba14ac53785170e9229ac3c782ad14ee1c2c05b80b519521dbc53d882111be2212645c78d145e137c3a48a6b055a29dc1f6870b0e7e2de63f58b7e8fab01c43a487d5145f0fb43ebc6450c2d1d2638f8721055a29dc3a480b7016a025404b88111102221c46f88528e931d241f682ad16fe29da3b9c1d5091d0ab61f682ac8e9b05d41fa42ad816e02cc3eb82ad0e0112a606d8e68855b024c04a80970fae01c415687210e46) (ReplayFast.packedGroup 6 0x42a8e9c70f0e85474633c83e11171473e1a1838ea39b0d0c5a44c05913230128e5c5a90a19472644e86349ecf1a5482c86510bde23c47b390f10e01471e15c889100f6471603f857b1c45437647890dca3871e3c50751c188be118459151bf84760f041c24e4d880e2b3a509c8ef1c9a284a8dec71f0c6a18cc2ea8a2ea37709448dcc8270ee146de36586c722ff00648bf4f8791e23e1a815c33d0f560a7259ac4ef19262dbc5a28611166a182221ec43d205540061aa9000a36b355c6a7867aa36720e441d8f9ea363220c43e830d05be1ec419f515d80fe3c1c8ae51af845a43025d3c5ef174d46b63d89120a357225c1ab8359008d46a644a8380a34f1c7c3c0878b0f4e09928d2c71f0f4e08bc5b351a389be347a8d0c6492105467e11b8384a33b34543198533233704847cf51998e3e1e9c3c14e5382ae394a8cbc105193545ae295916aa32b0c6c13251938dba1b6c75351918d9232328c7c0db1fb13a164228e84a1cf191c873518d92d629ea8c5c6e70dc2185a0bec83d02f946262988046a30f190431e8a84a3031044247517da2fa46028c2d08b0f0d460e1888882a30307342ec831f22ff005c00d89f6a2fb17640e6831f003145ee67a832705013b460eb8ed0a2f3212c4248f9ea2ef252c4885175907a239c46d51738b0644128b8c5310a66005c0235131833607ba3bdd131212e1dec31c516f80fe142c30b516d8e561ca40214d6f9ade042c03c82409a730efc69c516b8f5a1e128b4c653220e186a8b3c67f179d45962938630a1f31b1487c516390760ccc440516186b20d5c4fb4d6b905635aa8afc7ab20994576080837ea2b71a0c336515990ee21a41794f07886a10cc03f4eab8cee19d40b6857b00fd0b5e2088eab091e2cac63382d7208e062478350278d52409a8a7c3ab074a2a0a733c7091cce1bfa358cc61229e22cc45886b11fa1455e1ef83db06a20d4c2058409166545563558de4a2a708b41be5151916a22c48a7c8171fa145362008453179e34ec247848d0d0e1a243ea890f208d452e3448b3c857b0af400c514990a2235a8a3c8750e054516212842300fd35d6218842f00fd20364068c61085e35d2406c8df1019450e1be8cdd07054176475905ca283230c5ee89be8fab0b743ea4cf585b233d21d0c3a1069a092c301513f907220ec00b513d91222ca25ebc0f917ad44ee89d8aa10f2e2c1289dc78f0f3a2a8a833cb090f3a2a9a036c06d20cd41ae036906aa0df01b4837507580da41d282ec06d20b92036036880ca0e301b48384de380da378a008c06d00213f460368fd09ecb01b47b24bc980da2f227ebc06d1fad1ace03686b29a4b01b46924c1f80da307a5e8c06d17a111fe036847e9d9f01b47674e2b80da38aa712c06d1c4938e60368e389c4701b4711401980da006200bc06d002d006e036801a9aeb01b46ba4c1980da30626b9c06d1ae535f60368d7c9bcb01b46f24d3780da34da630c06d18c1313e0368c4e981b01b46064bc180da2f02509c06d14252e960368ba4987b01b461e46a380da1a8a5b4c06d16d10156036805480af01b402b4b5d80da2d7203fc06d00fd2d060368b40a2730b7480851378be617d459351358f1e088c5b682dd06d944ce3d4883f0a521e12898c06d1d4e005c00d8019008e1e12897c70d0f1e1cfa896c06d0d421a7403f4c418e1e3102895c3af1f4544a64728d8ea24f0bbc1c1512591ee243c1a38dfaa24716c42d9861ea24301b411d8fc30ebe16c4837511f9fa644764458392a237224487f511980da1b246c78d1708f22d7468a507380da41ca88bc1a3088d445617882ef070937fe08083c31bfd249e493893ea22718bc31c864f0249323e42b8c8e9dcf01b400d8ee6a22319f45c98675032e42ba887c633221b03340924d27839a349a885c893112a1e1c700831d04c9442630d861f0ca2143a883c06d0d4e1aac03f51058fce1f8418c82c2a20701b400c8017003626a2880c7e10fca1cbc18b82c2887f01b421f88b0a1ff01b42848edf0eb61d7c6fc85b305de01fa7e9c2531fa543f62e784d70b0943ee010857f058943e6036857b00fe1a6c87bc1670ced2e163d68b84a1eb0d741ad89c6a1e7214446e50af838642ba437c70310de1c02831c5330bce418a878c19903dd43be0e690e2a1db1e8c3c14d458c7a1e6c6a250eb889a2f8a874c78f156d439e293862ea1cb208c55c509f8f6a427a871c1c50ced4386478907ea1bf10046ae50dd83da1c1a266c66d0cce06d426650db8f6a221a86cc33b0975435e3878c7aa1ab383455c50d380da21fc43e833b0bda35cc5d288b6a1a3048c04c50cf83920362866c46306960e5a865c1e51de943260f28702a18f0b7c19f50c580da1bb40f58de51105430e064815ca183097c14d50bf8baa2ff285ec2ed07dd42ee41187c4a173231446086670612170c4df50b786962aaa85ac5a50b0d42ce0e4847aa16319f433a819702ed42be0698176a14701b446c90a311a93e7e03680171f3d2cd62f9821b166942b60908632a157067c22550a98db6213446a50a780da006400d8017140d42962ad855d0b52144a851c1c916b94286029829ea13f014c14e508b863a3a9e0368ea69e930ecc7a44e138f72384a688c7f11a2138f64488e3c8f1301b40c9807e8f0b1e243c2503f911640fa78dc63f1e352c763208b1ca01b)) (q (ReplayFast.packedGroup 6 0x30dc8be52018fca0fac33d50e3863e2c7c04d4d579aae438c281862321de035c3a5920d240238842269215242f005c0e05215a1c643bc06b8d570e96188c28186d3240348342428ddb23f7010c0238b92a1c7035c6ab874b241a188c8718e21039a005c00d86b7089a1b4c91b50e381ae355c3a5920d0c46319479885510a92438c6ed9101808618c26edcddb002d3cc691892150a19355e90b862301ae480487792212202007c00b8d570bb2484c8fd8f30a2031adc31180d7240243bc880844d245213ec91b52299e6619ec0bb807b00f2423488251018c46035c90090ef0d864882798cf312202143a910c6750cee3ccc90991faa42f188c06b9201063e48348e88b1f1e62224404d85510a92186c0668b7aa403111490091d1242e19d471085d92122440603e9100a42f111490b521580fa44128e8c31f1c7e44020e0cbe313ed035e31181c10eae035c90a91d10e96113491492330d6e48d49109237918a27da90ac0a3062e0c446a7908f0cf6026c1f0816d0a02485291ac0170ba2423a919cb4d148e19d2916cb8115920d142038f6f1b6d40765898b0f19ae2a9a24dcb831591035e91691d1090a028c6a7849b03821d5c22680d7112619d433d9213203a1adc3d887a3118a48ca83dcac920f62a5a919cacf0696481a06bc6bf03821d2c31180d6a463168c269850ca45f42bc33c522d8382188c3a59229913648a2915cf07070548a636980d6a42b0bcc03f449b8d7e126a8f5cb1323d62c5a030c06113b147460508d4f2401331e1a28cc6a36b2b6c5c08ad89e3f2be45678adf157a2a4c1a28d3c893719dc33a81c51a9e028c23d40d7912e19dc33a80d7148d070624d8623236a05d4523867507c222e4877844d09be48543c684771662006c0e04a479a9e134c04e449b948e43bc8e888b9236a22c4909849b1e3e15447998675119a11f2872d0e5156d489e1cf836ea4070e7c55e51d1a406291c22684df242a4742912c0171c35488e90991b49a571b946954f898fda3e2290ecb132437208c58752038da6291c8e8d1b5038a484c33a85a309a6480a523ca47088a48748e888b1119a486c90088ed09054886368801aa43f090c1794cd596162c543878cd4a43b486c311921d088a113426f878d243d4876222920109be1e34598801b002e070685389cf038226f290dca47088a113423b867b0cea0f8445c84df242b1adc8f65211874a2b4a523c4452402385c908921b242a120490e8a470cea17644769219092e22da90ac44524022cc452392150cf1486e2229201089a137c3c6921b243f47bc33a521d888a19ea90dc4451662485e33d8a478036005c5238512a423385c18f83112422485c90cc8ed1105485e22292110cea11f490ac8cd1161484622292110ce9484e06791f6a4230c4418f8e1709be220c3c6844d119a47ba907cae90c7a2bd2457c8af154d385e2a785a90a29231e10988c71c2d475e03d807d088d37f62a484d10a21188e8eb90ef0032188c90792131bf9483e3928757241d482656b8411156947fe11882f29bfb188c8da83e11172475c6a786750d6e43bc00c8477089a137c8f64623a3ae37f48778019062e0c7c90887250eae1f8c8ff8d4f0cea2ff400c83170e4a0844449831f0c46389c1ab8341089a1b4c35b87b1241147fe00e91ff2369484690892138e5e4832908c09f1bfa008400e91b502ee47dc03d9203a3f6143a6fed1d7004237f490187250eae483c00c8173039a19e46a7857b0f5e1432907c35b0636482e15d8210a40737f48eb84df088a19d40e6801908ee482c90148c79aa21d0c8f088c6a41722e41f0867aa4071e34226907723dd385e58591d3162937f6010801d1bfa1d2c289844500f6385c33a4dfda3ae480c2a485511bfa1d5c3d287b32416353c9068019039a483400c81c90c61483618f83170fc5482e22686750d6e073400c8bfd062e08441a083570da64826462920795522af41da8aa916922c426fec0210a26111403d8dfca3c735448f1520591e2220a8f1c74323c62c2a901c0210a1a01ec2d18dfd9bfa48060e681c50cf137f600e8dfca3ff186c8fbc19302ed475e8eb91f723fb02848fcc0a3090947b63c691eca3ef47dc8eb80a1003a1b5c33a8d570ae6173c0bb819323f247ee2a8861a97e30d145f851f98042143c392861b172632dc3248c5ea3ef475c05180a1004247dc2b985cf0ba214342a88d15090947de8eb80a101462cc424251f5974a22e28f9c5510a9218ba8f8cb171626329458751ef8d6e47b646291e8a3af028c1ad8d5707d6475c39287570f621e8c1348210a3cf35448efc7431c262ae41108aa4a3af355c1f088b923ae174483b878d09be477c87591e8a08b0f0c82251d7a3ae355c1f091df07d600843c686750ae6173c2c0850f0aa21ea43da80210a1e22e41ad84df23cd47ae5c08b0ea3d3385458b51e79aa2028c050801d089a439c318861b1122049413481050422477410991e2a3cb478446151e39aa2230c3a191e1960e208c58251df80421b5c59885730b9e143c2a88d14a3b3239437f51d78da247648eb4cd599aa2af28eed1dd162d33565548cd5161547765548b0b1c322d5c55e51db96122c3c5538ccf157535466a88b070e2a2c128ecc7570e4a0d6c0518021112e19d433b889d0ae60fac28682110f6609a28ebc44516c547561be8383078a) (ReplayFast.packedGroup 6 0x46c292fcfc91e62142c94a4d2b9a563dfc171833b242f1bb425b4d2b8586497c19a8d2b0c3546c603992970fc6498c94d8e2b0cee46c430d927f2132440c2299216a3631b9c37291b09c574a1471582b323054a6e03992630fc645fc4fb927f061a0acc30d8d2b1c564a660b58676a52f208441d9099220634648bf51b1a3621f8a94ac6c50cee49740dd885d10be1c12798cfc90f5e1d2c9188f310fc21f9c41c8f1305794a4e081916880e71604039529185660cb41794e6586960ea4732528f957a0ec456f528d87620b5a8f9d169079d2d8e2c08b628daf19dc33d86d71a9d3ee649086d987ba0f6418082aa83874a3436c8677012a3f247dc81c31b5a02848f985090a6a2e4a7dcc6d901423ee2946d1f30d8619dc9099048a517104455f5289906e236a943ce3b14a94a1603c816b01360b0a8f9c6d3113619d48f99230a50745dc11252818c1a06343044a3fa12e389c51f5221819a010a877c3cf14553f2687792210d8a494c33b85510a9e3f22910c6bf244149fe93e857b24c61f8c159925ea4fb1f8418c87e6a44343bc33a9221088949ee5968ac6a4f3340c564527784ba084293ac22b042149ce15987e2a4e305c404c4dad913236b2937c23706f949b68be88a4a4d7174c6a7526988b22afa933c1e52085499620383dca4c71cbc15e87e2a4c31cbc15b87e6a4bb059c0b8925d00fd497e03f82c301fa026a666cf330f6e20d4666525d9d5e026285bc343216d486e90d88c0a4b7210419a9204a4b33094190525788c62b3292ac82316593d9e563845315ad152684186750a923d9a929cf330a1e16bc33a524f959a114c56e52439596114c56d523984422aea900c3351105460e00b8176a1df1a5462448d3959a2a9c56e83a9089e43ba2a4c0a11a9d0fae2a8854924750f9e11091d287c319c44538c6f1ad90c461aa924281af0c5c18882f2812b234c3ab80d72472460c1f384d109a602542d7869b00fe480433e83eb07c20bcc43c9252a307135426987e7241a2c7c1f5867d039a460a8f1c6d10bb5234e04a86952472135426980d7012a234c35191e3247f0ae43f351e391a6035c04a86a30b5e14543d485511c2e48e426884d309be30f4217924f0f1a48fc22683170622478c17948d3812a16bc28a87a901ae48e426984d11c2e493c22684df0f1a234c33e869b02e60fac1f0807f166e494c8f1c21323c5494e8ac82f31bfa2184928c5db0035234e06b923909a6134470b924f09aa137c0e688d3241a2c7c41c801aa49f11dc23c801b0dae210c2ed5239812a1a5491c524d8f621ed428743e7839a0f9a925c89d112e0d741ad8e1aa4932c348e68aa4a48f2e043f9882b1cf1481e55e8343240d49167d58630a4870d6c12151b39f3e46cc2c087e4a4831f9c3f185811042230c8bf523f890607240e68630a47b1b4c91d8b5d1a2d48ee3698d1497af0d545eb5239812a48d691a8c48a46f07247cf4e21879a12ea250c2b905e5035e04a80d70e96128490692370042188c71081cd003548de04a8695012a035c91ac7af18993f3e3098fcea4532f3c569521987522d2290ac8971c120d6404c4623803e160c31152018d821b8436f8dfd0035128635f84a0a3f71a6c03f51f98da200628f6c89306ae0d6470d48cd95ea47b457c44a18942134c4668094a3df439459651ed97022bca8e8c1a103460e0a6abcf07237d128604a8695012a31347e785491a2a355a24fc49f09421c1a6abc69b1aad460e2ec801aa2fb101c2008aaca1df2b345878f0f154d19c65638bcf15ad035e04a85af1ed2035c44d86d30c5e154487740d781ae02548be81cd0ce24744242517d81ae02542d78f6921de15443178631112207249068484a1df16bc28a8f330d42184c46350e39e0e0dfa6fec31f2305355e46386311a9e07248fc48c78c6242bc33e44818e161e2c6a840d781ae1a5404a43e7814207146a7867c81af02542d784df088a37f470b8c492122007c06b83e70cfa1b4c0e686a3118e006c24085d911a30cec90c48c78d461e3435b831f063640841888317089a11f45d288c705e50f9e04a8c491c2e111422684df0f1a0f9c8f788d091a71adc22691ec91a302546248445119b007c311c0d70cf90f9e00f80d70cfa073446688d30dae460c00d40d7832e07140bb4095889a188c06b8d57012a1d2c3ab920d21c6140c87783e711a248d40e048d19d5619dc15c83e10fc6233e43082f287cf233c46988d10fc60f9c44b48cf9d5619dc15c83e90fc6233c13c50e381ae02543a5920d1aae188c22690e322fa073491a91fb09fa07028fdd17d039a355c06b80950e9648348718623089a48c4900517d812a19d43d79230a1c702543a58d5701ae438c46988d10fc60f9c13c50e39aae035c3118c65169a47ea5ebd07307050256871917d21de355c04a8bd7246a035c311844d242a13ec0e05215a1de11347999201a402176400d9216a1c71b4c04a4bd7a2fa43bc6ab80d70c460c7c90690e32402224479985510a922f5c30d910d16f502568be8d5701ae188c26f8c65169a3aac33b8675137a0ae41f08f33242a02543f1870b2452416204ac09513ed485631180d71aae2d34632809b013a43bc33b83e1008e3aac15c80450cea137c812909d0e1a485444887db11aa48a63c687430426456290ac8370fc545f66ab80d7089a111433a920111a6))))) (q (q (q (ReplayFast.packedGroup 6 0x111428a85511ed2231c1f185af248204fc84884450a261afc34d807f247e14542a88e171ed2025426f86310cfa3eac010878d21ba1ed48f4826723ca494442e8ba7027a291c8f391da827f0f8c34c813e90eb118c71547578d361bd43798f8500fd04fe09f807309a2134c35f9111027e01cc26986bf0cfa007c1f1819702ee06ec92085af00fe13f42688757012a1ec443a8dd9163e2cdc42f886105c61c1c25b8197215e19fc31c864d112641e48d888d290eb19f40cb8177013e028442985af032e01fc857867f0c6218e437986f10c9a224c7bf888320f2234c17491b0865f363c379923a828f1be425b413fa4821afc1f185af012a1ec43d7813f24621434019802109a241ac9658267032e05cc00d807f108a0cbc6e3413f8eae490435f83e30b5e1ebc918850d003e134433e819702e601fc09f8ea3085e3b3c43a885d2586456209fc75717ae41d40858147027e18c2751d24107c616bc3d792310d7e143433e81970e9601fc91f817309a200843d887570cfe025426f878d0cb2099c96792511042218492c88a707f20bcc7518ad918ce2ada751c2c9097a0a841588ea30b6e006a751c8a7259a1c545e98ea30ede1f442b6898b130e260c968851f132218f47c68e370c22009c0c58c82a5a3094c54e52cd9572319c56d52518cfa05cc92892cd1b8e006a967c8f10676451425b84b303da0f32966c5e723c5494643c832f24a1291e5eb835505c2291a965c84311b621d42ed52c98e2a1dd2963c7ed15ad4b1659886d2a5870ac49285101808e4402960c33b228a0bca95ac2e30fcd4a9e1298aa4a54b45141f95259a03a2c5a926cae70c7a2bca920c69507c547e636086c50035435686a8e0d1d2a2a928a4c3ef061a12ca8a3c335096d3c4e5388ee89c532ba45528d39151d367e8a387009a9f1fb45654cd58b3e2292667c89922913336558822115392cc646088c510464aba188c31122b1291e83983ee86230c441f743e387c6134c47f48cf97f22b5a43bd0e510462c3c2088ad88daf0e941d48a988da72fe456d454fa54a4a9c8e243eb86b6367a1f1c6bf07c50f961ad8a4687c719d42d1924d07d6153c1f280731d560ae433b81730cea1604666809509be0f8c1f78be50622233a1f1cb4d07c60bb4369872f1c7238a400c46d3938e26f44e18ccf13550fae03983e51d560ae45a6809507d60fbc449835b0a23011c021863887d70f9403986750b0219dc0b98eab05721d2c3f1908b0eae2d341f184232566284404d874b0fc620dc4fb845924810f963698d4f00e6025436b8e910cf63c4c59883eb0f6a144445c801107ca217443b91f904ba0c821f5c6d70d6e33341f58d4f0a9e137c3c68cd51aa2230495590e50e860884929caa310462a92598c0730dae3a4478986d306b6025459883ef057647e2598cb31249a01f46a783eb0a9e01cc36b8e910cf605b478986b7199a1b4c04a84df0f1a0f94225833d24a61b4400c825d24b1494e5858b151c262c5a598c3eb1a9e153c36b8ccd0f1a35448ee86b709be2cc236bcccd07d601cc369835b1a9e35442a7809509be1e3492992b50f6a0ad41f783f9085e108c36b91dc9663354495591df24721d0a36bd1e523b6384c95c43eb8da6353c03980950dae05cc1f587b51e662cc400c884505760974199832087d7353c66683eb0f6d4afe42288e72401353e666874b0eae1b4c3d880731a9e3a4447f52bd86863fe26a7c35b0cea4ad46a792b3014609a295ac6750cee168c0b6807ea11f116456d46d3999a01cc91986b71d22423c4e189cf0da634144fb4ccda56a1e8c3d487ab19994aee35f8eaaa56f45fc5fc9098a56b1e8c03987a924a63ccc789878d0a9e1eac84792b70a1e01f412392b4a5732c1c55c8aa5044240a295bc4df07cd4ad6368826386b61cac905826300314ace15a821087cf271c4de89ab07ce273a958cbc50dfd48e691c8aa6a55f116456c4daf95ce32645684a4785820fda2a7c073012a0d54523854f0b5e185489690731b5e2f5a8f2cad708b24792956c355084241122a7ca470c8a153a91acad70fda2b6a8ecc50b17ad153e523861b00e6025491a854f0f5247622a7c61b246a153c8eccf3311fd153e30d80ff020e0d542a7850523b241cc03f83ef05720ad44e79233138627dc35b8d04a46b03fc08383550a1641cc03f83ef05720ad44e792330d6e1b0c4fb88c110461e8c4e14a47a46a291a955d1e111814aa65798a9d21762bd2905d20b00314a9e41088c122fd291e0398095148e23fa654c35508423eb465451d98d864762952c8372389291e1aa85a3088a41cc3ab83ef17c22f5c0ba878905720ad452352a388c64792950ccc915294a7e56d8b0d143e2a92917cacf16222aa450f8adea44748bc3194fc9943e2a72039c0731f921ebc911528ba2fa2b32911c695189946c61c1917d914e070e8be928b155501ce03981c324463f243d791b0a53b2b2c7328aa4a537208c7ad8ca5118200fc94bc30524ff17140dc8f0aa4bf23044629243104634aa911d223209146c691888fe9e63036c1c14ebf957e2cac55540d381a6010a715cebf159d34ae564845315b1070e03980a11a9e3c4a039c1c31f921d5c3a580950f461ec4798850b00e6497c8d8927f0fc6498c715867711e234aa93fc83b227e4274881917f1cca3b9a8d8d25f1f921d2c79881c30eae) (q (ReplayFast.packedGroup 6 0x2c4a70bd07b1c2e2ae455b8e2999ae2a5270bce291c2e2c32714d2552539385e231922c8eab31fc55e42e588460b941f740e181c21d543f5878d0ffe1ec440a8813183221a44368e170d7e45140b68ecf02da19dc714844d0cfe481c79dc8a3203938a625984b703ce0f3270bce291c2e2f5c83a8101079d385e35b87eb10ee385a767c35523a219da751d12d0ced38a60b687569c2f2c5c56f8b2b1579376619a83209663210c4414a3794461f8a070d05d01c121de7218b31211e21da3a6c35d0e9921de9248ab88eaf231c33b45778cee19d40b6857700fd1d2633f87488aa705d45a68fcb118d070646381c08a9f108c10792b283831c142a9870281c301cc3d880e10e4201d417f81c122fe1b54390807505fe45fc0b9854f06aa1d8411e82350cee09e433e857b0b0601fc8358dd913ed153e390807505fe45fc0b9875707ca153c3b04757889a481a2a7ca2310ee08fa0e0c75701c21c843d88073146e1d8411e82350daa1adc39082ff00ea006c00b81c1089a153c0b6842b17c1369e1e1915c946f1c8451b8da70fc537660e48dd88eaf038439080730eae1d8411e8db29bb3068406c47578eae03826e3c8211d5d0bfe41d82fe9b67231c7554d29a41a36ca463c69723f51d5e3d787b100e6231c3ab8ab70f622a8c1da8af3161e1c8403987610426288c81483430fc61044665885f15b22a34609c64d21b9231e39080750ec2288c3f18821107634d451188c702e6304a3abc78d0e421ebc3d880730ec234a4720821314462a6c5708aaf0fc61f9c12990290686180c410885f0af6230c1fc8ccb15a211345428bb50eae4372609ca231826006444990bd047d304e00d8f9f182501d62c080749a531c843b08a230fc61f9c41085d3107615ec1f688c3089a371c89f8d291dcd371e0b9887721f134a62268a23042646cc00c863104a6116411f864d1a724b3c5414cfb88da451a672c6950c2d32a620b8f3a81c31afc0704a47847a2f5a4acc91912c60caa463c67707e60bb489640e181c201cc379c6950fad0fa610b8347049a0812197ce43118d0c2e5f083f5062e0b12070c30b01c22d343d787b100e61e3447f867702da05cc5da832f06aa1bcc6948ca8865f23fc1f6856107a2196452386390c5e044431d83e9065d1a9694d8b8087d31a944ac83e9156d25664ac8b808d4b2ba45528af50d4a2ae24acc82325361c54460808114ea25643e44a479122224c3b08213148e2c445548aed1526094c69c4bdf8686332a5dac64d03da367a523c67702e605b447f88f11c824074523844d08da230c41090e52492208c84e85e70ae63dfc03f4a479446084c33b817311fe15841e8865907de0fe41769145114a08fc2d08573040e1c1400c81ed09560c8441088c3118206e45239029156d291e4ac8aa504a638a24acc715194a3d6c3e887f50b8a3f1c35e895912bd26ae3ea88a4918f46d446190e5118e2e045368a3913fa0b5c58748c794e228f450082d716250c2e0708b4d0f5e1ec4039878d11fe19dc1f6816d02e60c2c1aa86f30c72154444b46f391221d84109823d046a01fc2b98577013644044e189cb135619341298d3920710c2e070867702e605b43d788ff07da2d343d88073061618e4317864d02490cbe57c8aa915da2af41978a928d4b0cbc54743e995462b9c5798a8d065f03a4843430b9122224c3b08a2306160fbc226920707c60cbc58d88c3236a43943ea8b2a87c72c3c5538add201e2aea197d2071636230c46691b517ba43944e9918124922cac01a924686170bb422540e186160382188c5e7093d0c2e34b869b00fe1ec40398311065e0d5411e922b195205d467d80cd061619f2197c6970d3601fc3d787b1065e18bc5f983ed0cfa05d42a8889707d24b3a197c6970d3601fc19d88f1228a1bd43268e2086231a5c8a2869b00fe22444498761046608f451192cf07ea113423681750ce60c4437984dc8623271c4e189ab07524732070c6970d3601fc164867f0f5e1ec43c68311140a290453a8af7161e2c4c5538b1715d62b7438a8823243618f47ad91bb1e6e2e0428c851b1f4e117447b8ec3134e0384305431180e61ec43d786970d3601fc1f1831120e60d5411e889707061c8c39292210c720fb45ef804686231e3403987b10f5e1a5c34d807f07c619fc35283ed114e4b34188844d065d0c464638517114e0fe4966867d02ea0fbc44a835b0ec2011c13382e70a5a05dc19088210622339458843119eb64abc18848c78cfa05d415a82b1008e1bce29681768d4b1a5c34d807f0f6201cc31786390de61bc432686a5039237f424146a58d4a22543b08fab144621de17683f28d4b3eac7e545518e461c9402143e38cfe22444498761047a288c17683ef089a47ac22688a7259a0cbe1888abd18ce2b7a188c877118505de00d81730cf901ce1f185af00e63da404a86bf02ee184c7ac417780e60f8c2d78f69012a1afc28a85511eb101ce04a83e30e9605dc3098503249601ca0bbc0950f4a1afc1f185af2462143400f84d10cfa065c18890af02ee22745da43118cfa05cc09fcf590c9a350a04ad241027e11141f185af0d7e0cbc35285150aa23da44639241027e11141f185af0a261afc197867d02e61a8c21785151c2e3da404a87b5116621749618310865f04fc1f185af1ed2025419783e30b5e490409f86bf0d36) (ReplayFast.packedGroup 6 0x339634c88eb05590e5e3c68ce5241a19641cb91b3240d48364178d82a36717248d94397911606e40db88c30ed20e5a903ca3514d23c2a672c6b70bde33941dd83bf15ae2a2c8fdc65721b9339632c878d14d228d467291fa99170c9c64551fb8d6e192c8fd498d883226328d9c5c504a61dda672c8bf03721dc43b782510d3d334645f845b03721dbc34fc5c51e150cbe07087b70f1a35441978b070d3e46cc04a865119c902563c684df19a202528d9caa5161a2c1c6a891b3187a1b4a696c2e11a5946ce57a8b1314e228f45008c1b118a23044178ef7217601dc56d86bf236501de4e980768d3f0cbc58680e1160e3544552878d0d3d47ee1298775072a47ae28b91df822218c234fc3a90d3d46ce47885ef2366192c3f58cf90dfd1a7e52f8a3d14e2196434f8bdd203546c6006824d0a3e1dd285dc4f10fee1cfa80dc253072a06dc785469f947a29c445f91b0865f0cbc07087b70f1a1a7c5518b052036477c58790bb1189477e4fe8a3914da0d846208e1318de328410f859b031e240c4b88c83118223144148d6b1cb6117420d501b960a35443c6865920362c3c8acc69911d6454285dcc3d255d406e3f686b713fa29b46208e1318de328416c82190cfe166c0c7891500d6257c4c7900916be1f3c41582a908022b6432585ef11e21bfa804c5c120351a7e3c688230d3e42ec4609009187a326454c5009949a27745538c779882384c6378ca11eb6297c5c082d90b36063c7da469f81c22a843c686590d3d152632886950a92185a5adc8f1134307b45d3469f946a29a44118d5111823d6c8dd927f17010cbe0708d510f1a0cbc44f89a114e228f45008b07161a2ae45528b5704420ed43f580730e861a7c2ce8af509d22d6c56d88ed18ee0b2474486a3159639c621388b698ef0ed43fe89af136624540758f0318ee0dc25adc221076a1d0c2748b570b3a405c5ad882d201211747385009876a24644d787fd00ce44d41a490089ce31f543fe89af1366246448a8035081e123a5adc221076a1d0c27490171e6e1dbc3b888c1118617140dc8fa71ce23b0c01249a181c20cbc6a887b70f1a2d6c5518ab7160a2d5c11083b50fd61fc4039869f15e630f455b8aa3076a2c1411091588d3f1a7c30f88b901b626828accad913fa28e453691df10524564462845d1cba03ac2078374a2b320a44158659117e456401a848f07f21a6445d51dfa3be23028f3c1bb032207ba8efc6b70d3223ac8edc5ef0c961bfa8acca3914da3c2a5adc32f187a2d6a714cf5b0b8a32946888c93170206e41828fb5164603ac8028ec319892d6e070878d194a2e0441188c11eb6390c6a8865923ca38a45ad845915312d6e68883050b8a3d442318b5704422d6a3e2cfc70fa10cbe070832f161e2c24553921d0f890cbe19780e10f6e1e348ac51cd8d2a41628accd5122b229c451e8b07161a2ae455283b516ae08843f59017236719648d98821236146ce47885ef0c961afc7bf88c70dfd46c6460876f24fe230a8acd15915462adc582915d844231028accd511046230435b8749228f33245504b5b9f4e1d0c3f78949129e12fc7e3856d16b51d26637874916bd24165d585ef0ca21a5482c8d9f10d206ec0c8807303de155c0a18618865f03843c68659065d21de3038374865f0cbc6a891e510ee118c84792af203a477c52f8c41117e1fb46528f5b18de328425f859b05b207cc5af87cb0b8a24141545111a30e2a1c3218ae0a17b2b0431e8ac2a1232b244118acaa01f03fc30f4b7f9586346456940e181c2204434c8b7e94771afc32586308eaf04041c247538f12187a102c39f1561038607087530f62081439087ff0eae2b3c5548a3b0ec208f411a91050af6160c03f916113ee05ac07d80d902222c441a58e1784a60ea41c94a3b962e1ec43ff875315522af45678407068a1c843b083b516a91d5e3a98a3b040a1ffc3908761047a038411a87af0f621e34882857b00fe160c1098e1708c644142bd807f0b06230c46288210d6e1f8c94287569c2f2b045648a971352385c1ac816b01f6094c06c811f04fa012c54046a59246265c3524a3b81c208143ff87b10ea61e3451d45bb8b76150a7e9c1b71fa52ede2038b53868a0f5a51dca3b16a62b2251dc72114762cb25a9d0b71c822edc3908a2114aa2a5c555825316920e4c2348b531477208451d4b5391821dc479b87771f4e1c5c47b80bb16a60dc27e9c1af02711a962a085430b2e177a102c0e10f5e1ec43c686a5040a2b3a79dc1d7167908165888b150e2a2bb45548a45141229e41a583a904a62d24230845f089e2e0c5e98fd30726209428c80c72382024448e88f712d624c41538205042a046c1958ea48d4b1ec43c686a52039251e34a91a08d4b1a9407087af0f621cc43c689469d9f163c03f4e1787522a5a4a3c36120f63b3c8078a6d14722b9c586834b0752118c69f8b2d071e3bf46b5824b128e08a470b8f6f1149385e5868b2d147229b41a58ecf075234fc6b589631056118c77e89fd0802102c1958e17190638bc79d868b151a19fc8d08af2a01f335c94e47538ea60252767caa324aa2a9270bca6d147227f458687f3069634fc5968d6b19051a963c680e10f6219643528a7914122c445678b17162a2aa455e8345080e0ed41b78b8318fe36dc74486011b96167c77446a58cb2385c53a8b0f0d4a))) (q (q (ReplayFast.packedGroup 6 0x5c41f68017227e0acc3f188910c710ade11582b705e50e5e35b839708fb08dc19c807900fa0f044788f0724fe400c94883851bb6042a1cbc2370d6e319419c878d0cb20a2c1cb872f056e0d5c7579275104209244618a0f1a550a2e11b83390cee2d8c0678171002e44fc15987e323520a2c23e8320872f09b40208a111386008c01b898912ea01147fd925085230b2408487b9004a1ed4136878d0cfe0e5c14889b1940a29045878aeb15ee2aec386863d09de32e4304821b0bea17cc47d8e8314de26c448386110ffa03a495942918cfe0ce435b917d114e23c41fc82910e5a160c311807524fa12dc0f2801a852319fc8be83390522079437c92c3240a406441c883b00310a4619c867f22fa23c445383f90d6e1ed425b84bb089a0a444619291090a47f44108c230a6a48143788630a587079437c913f2409400e1e39002a03340644d452298e5a160c51343978cb21e34012826d0f6a0424164836123f608dc19c8c81072e0bcc39682b300ea48a400d51fb940a290453a8b0f15d62bdc566870d0c7a13bc65c8609111a3fbc0f981f5141e22fc2e4882f07be06d47854397846e0ce435b865919020bcc15b82b3072e47ec33e8581002e48a60d3927f24524b065648bcf15b149fe47881e5174148a693f9229158549fe93f870d2362297c96084ef1f1a3c2c34f8bdca4ff49fc56052c1a17a18f493fcbcf15a147ee1ac927e872f26a404c809d008201145e7829507824262084c6b701c200943da81090fd620141cb8cd1051e2c22668c7eb23f50a3e5878aeb0f222bda084c0e10212009435b8073051e334455a4eab8af641da668cb09052636cc92c82b919a219fc5a6867716c626f40b992c299a3319c4538ad707f24b043a6822b13790a3e35b828e966f068403f410981c2009459b85fd0d6e49643c686590d2a2eac5b18b4d1d5605b40b982c924024b0c4e1803712ea271c4c48a070212334450841098d2a480419c82b900e60a4c478842325820a4425d81ed02124422668c70d16560ec463387f71dd2334405a529d9186433e22683f68aa70d742a990cf002d4966396858300ea0bfc0bb521b80fe41cc0d08384966f01cc35b80250f6a486c6d98af315ce18f458784ef05260ae419c8b3724b22d344e1822b1d5e4b0441092af1185496615c8b370cfe18244449258a43701cc35b80250f6a1e341478db30e1a0a4c35b826d0cb20ae419c8b3724364a745a6929b0e5e08ac1ad8eaf04222084965c24923854b0e39782ff00314a7615c8b370cfe4a7290dd1452436196a94ed29d059209b45028a4114ea2bac57b8add157618f465c84ef24360ec410d860907f222347418a6f14063fe44838c83256701342cc8544a53b49645698c6715614966640921b85e61d34109822b1972272a147c073051e0a4e2f6921a851f4964147829320e94806214833924014a6e4e3803712ea26245038a1100460ec49285259a0e636cc900c2b9046e0bca8ffcfd1116947de0738134979b05d41ae8553179a0fdc36a82bf002d38e6397835b1c7131ce16b807788b601da1cbd12d1d550cbe15b91fe804b0cbc01280e10f6e1afc1cb4905870e223a436c0ab015a124242ac67718ca403c30f925d23ed0e5e3288695175641646cf8b6318ca21a442e88f1032206ec039890503de498c30c80f9008d009619780e10f6e0e5c0128ce5161e4a6c56c88f124b248043f5886d10aa231445290c518e5480647885ef24b21b1436088c1213a2084900529b890e4abc462487790ee1d0a012c32f19ca0092773c8011171070600b8ee6804b0e5c070832f0f6e00945fc81c115ad00961cb80e1065e1edc0128aa725362a640e0c5ef1372230441086bf03814a6e54e8a4d14322774460882d105e36544d188c4a50b306c72d88c4a4ff033c1c152419cb63d163468f44804b0ea435f8024a45b20ec19a846d218a12da012c0e1065e1edc2f789b9072e49045fc802515a630940e040258bde26e4460882103822b74462844d18361e3438691b10bde26e429b80251c222ab480dd07306aa3ade1f883ef02da48b24d1c90b00ed0e5e1978ce5072e038419787b720362a8c4d18b0e85f73adc46182fb060a09ea4d1c6b724b22b641dd89a2a4b317bc4dc88f10382208443088391076230c84e844d03ca12dc92accf10e0926e640180732435268e57989fd147229b43dc878d0cb2121c4e98d95255e230c5ee89b9011a375435e888b24aa268a4dccf0b106234fc4dc888b24ab42ec487501b872e038419787b720362a9c54e92590bde293438686b70f1a196404a921b074a495292cc5ef149a28644ee870d0d6e1e3432c80952436494492aca990382208434f88c2a4a3297c48589d31b2a1a7c48a890f17ba25ac5918329035e12428fdc8a30cfe3aaa80dc0e10f6e0e5c35b91fb203549264108cc8a48f167c39f51fb8bde49041dd83bf14b247ec5245241815a02a43c6923b84a609fa80dc78d14be196434f8bdd07521e3438691b10cb2406a0e0c5ef11e207044028f7e838301fc0f581c0a45b0ae403f521b900615ec903c6970b6902d620a80b5114d242e3fb890b225d46c601f803d0ee9009638690bb1dee2e54110898d0e86243c641891109d226048d88e83004a23ea34fc70d14be22fc0dc8a0f0ede00f434f51b394a20ed47a8439781c21edc58283971541) (ReplayFast.packedGroup 6 0x2bac57b828f157618f42778cb90446086c4d8859f0ffa26bc4d98e831b8d270e38687b504da1e3432c886b1216297c60d88c1118a270c5ca91b1104231dc530865b15622b4c7dd84110762319c22e8ee9012206248c64c77889a2e54485870d0c7a13bc65c8c7b1f1a0b6c3f589a318ea2ab419e914511e248145f284b70bce0afc8654c75931a086c6418e83111e2c761b3860c93872b845578a5d145227b44858fbb131a320c23589188527042401282931386231422689c5249d270e149810901c2009458e89c3118a11344e28d2a963b23142268f67138b21ac4dc49c393860a4c08480250f6a1e344358b1d00fe05ec60d88c1118a20bc22689b9138a3a4c56149c58e1a18f42778cb90056242c63d8f8d23621fe472d89c4963b0b2460d88c1118a20bc2268869138a2e445698a2514b227a44859240938b2b0c4f28a2114aa268c55f4869867221a24e1c293021200943da8ac110d62e444628ad1089a26e619e83c111e23c1c259486b8bda26e2434c3c1086623c42594293804a05c408480e110d20a4c46088c51042113471c901b00f647143968bcd138521a646088c51042113471c901b00f647143968bcd13790a4e084870d012a2314226829320350806308860901d632720b8c8052401042607080250f6a1e3432c81091aa205c45348b0523c22b945838b09194a3d6c5c083050b8a3e9c28c8949129e325c2318fc70fea0b3c452417182e2042407082008d3f10a411b835506f908066a8820086d32ae42038aca840302543794171821203843c6865902e229a451a8b05138a2c1a0b8c0e10212354401287b50f1a1964100817106d228145208a75161e2c4c5758af7159a0a3c6528f5b170232e42778c930c7a1fc4434457795a218f456943699aa209b4751836906c23a8c6a8826d0aee31046508c6f05b21a7a2bbcea31aa22ba465c8c7b04260b6c63a4171821203846a880250f6a09b43c68171140a290453a8b0f16262bac57b828f194a3d6c5c08cb909de324c31e87f11bb505c6751817106d30a2c2bb8ae9157231ec7dd886a82e33a8c1b083d10cb205c434683690aef1fb48208c7b14ba31dc5734369a1761adc4638b4d14e228045748cb918f60b6c488894b044a07c42bb89ce82e331bc4538ae907f232e4109817084033544164820106d228145208a75161e2c4c5758af7159a32e431e84ef192632947ad8b8110d30c140f985c51f6a2c7477d43698592354413686591eee21a4145886b0e8241046db88a506d22b2c5618a2114aa38a45644f778592196411b8c7586c235441368c750d3e3a8e5798af514c227c463b469f8d3e410463d8a5d15ce31dc574469f8d1a42ec3f688a114e228045868ae91596320c488869f14be2dbc490894b1eee08941a883d698eb31bc64083e115d22bd490783c109de31d26edc30503e63ed47d38b1d9d864a02100c6590402290453a8b0f162627166528f5b252e2e02100c2c91aa209b432c8201051621a443588a50e82410439f818f06c6166c44785ff14c23ba2435c7ed0fee22845388a0115d22bd490784ef0d1a2c7448789091326013471b4869956e2ae4528869f17010a2e63788a715d22bd49078ab916de13bc1b5861084030f4403c86b704da19641aa8429046e05c433f8b4d23a905c61b08c6f1146229c5388a3d14022c345748af5241e1fdc277861101b6062c1c2913907324942084c1091bca201443588690d6e231c38281910ced0426100810902e21adc070828b00e60a4c463807f1bb64a644de420182e201cc08487b90d6e00943da826d0f1a1d4c1008a0514822c3c5758af7159a1c3465c828f05b627141b089c7868a086c4d8888f1d06167c4d787fc938b0a3c57b8aeb161e1c3465c82db14ea28143dc8659052647ec03f859f02f639f23a9d12d1d4619d42bd8752840304240b880250f6a09b4100828b00e61adc14988c700fe4a640bd86b70f1a19647fd8ddb0d6e1e3401189c71386272c94d84ef080e2ed458e89c49ff7196455589e51442295456489a91f76242c52f8a6f19061a7c0d38bdd123108060b88109040200926edd0f714df1cbc03a8a6f0031371e940891485170084396917284030d8403986b70f6a09b43c68293118e01fc632828b25321adc039829300fe05ec4638c650f7223fc5b1867721f205540ca819113ce371c2298d3b0802365468c87f707b60f64410830304020aac931895f131225d448a4dc794224264537c83b24c5279e4788ba0851705ec35b8ac11586279452a8ac909de1c344858743225e0b6c48a894d044a07c494c89a882e3042435b80e1004a05c45848ac714d227e416487b905222bc41458ab518fe36dc4c6868b20790a2e1488ac7067201e411b89e718ca11f456b828b1a32371c4de49e78cfe320433883c111e22e8480183852586042a0b8c1090d6e03841488170872f1cb42c184dd1976388a148c07d0d2a2eac6329295242644220b8c1090d6e0094148817105921ee43da826d0f1a28145208b0f15d62bdc566870d19720a3c1cb89b11576167c1a2821b0ffa223c74189ae872f2b34632847d15ba0a2c68c8dc7140d05c61488109004a0e5c03c86b70f6a05c435b8c65067201e43c6865914de23c44f3872f1d5e01d442f883b0e0a079400c49e78132279a537c26d08860adc94d89c282e319dc33a8b63215e)) (q (ReplayFast.packedGroup 6 0xf048714e8787820dfa72dc47308ea429a71fc337096138a644d90e69bb7211423988da80eb1c8403a4dc78e0a06ec0c891829b272b0c9688be69a6f3bd420391029a5721147cf4ced889a236a672c019003626f2668c3431e4d32d64368a58993b1dd41c5888e992f0284051884308f6236a63ed0a30c6531de7e9804b065131d60f58704987b49b475f4bcd880e3e5259ac017003628445034a6f91260dfa508c9a9179e28424fbc11f0085271e1fc88a7214d27161fc842706de0d14567499f8356076247ccc99151d21ae18a820d04d521560ba809c8fbb2cb460a8abe8fb71fac67647558cae0f1408081e91a391d4e1b387428e9b2bc43208a8a8d2301ac4cf86908deb0b0410845498762116416b447d9126364c8f643978d2e17a437f42919a6e22c2112c0c101dd009635f802481c3319c33f8618804b089461e8024812b19548414025804a089407088f1239a0e5a012c095004a0a4458b822508fa2ed45678abd068a101c57c8ff9152511f601280e11616089404a854916221c3457c8b0b0f6a2bb4277878d18f647a43f5886b08fa3c1c03f81eb13cd152647891db0f6d02560128291159e2c5c33f80950ea9110e1268f371812171c28f42b79d0623e459c4095804a2be4148822501c22c2c3c688f10d2e231c783833b012a1ed48018aed00ae13bc15b91e8812b0894478802501c22c2c588870d0f1a1edc2f7829303da1bd402a80950aae145c70542938c961c1a148c025162e08940708b0b16221c343c68293157a0a442a48e19162a477422187b515da2c2c6888b110e1a282453c8659114a10646368ee918dd15265a68c7718ca45144fb88031d55110e58b8b0b1c32325c8ee42918cfe009458b8c81004a0a42149c025162e08940708b0b06aa1084221829318ee38642a48b0b16221c343c687b7078233b41be429396221c343c6867f0d4244b404a8c6f162a0a4c6f282b9138a0fd2221c22508420d841e88025162e121c0708b0b16221c345048a790f1a2be42218c771c322c5485d874118de328416c868d2021110e012822508420a46070867f162e1d344e34225804a03845858b110e1a089414884430d322b3c1fc8753157a4a3c1a28f9506de2aa406d8095226a187c55e878d0f6a2bb457c863d19ca2b3c1a28a45141229e458a888f0c022cd23a9d1590449110e82e8224852308944758cb4844b00940708b0b16222c5c14883f919422c543a991d7044a110c45388a50cfe1fac632867500e6458442a861f201e20843ee87db06f627dc9658210938b19cc0ba926113ed1d4e58b83f919422c543a989c505e236ca4e2cb1707f2328458a8c65169a27dc53781730ced1d4e6788b168523009458b8adf01c227145678d3b0fd63864112807305221d4a112c0e1004a2c2c58b8adf159e34ec3fc87f708022c443868a45141229e432c8af913a6320c488893512962f343db8aed04da18f42778cb918fa31d41124c7d80120d440fa83d707ba11440af4bcd95be1ed450f8aa8938b03840128bcd18ee038401289c5162e3864452818f15be104c5958abd162231f42fe80e1004a2c2c588870d141229e43c686590a923ba46368aec98fb271458b83d116161c345048a790f1a196457c868b190624844c38c9d162a2c2c3868aa9237631f264ecaf9162e38645858c978f6a31ec5764c7d962e1a2c58a8e1916161c348f484e90bfe2e0c3a081f705521f2c3e788250ad931de5a68c6513ee0b041ad83eb07ea07140b68de514dd2f3658b8adf0cfe27145e7874d159d27164e38b168e9b1a6c4638de5138a0ae492c883910761d348bf89f702e62e561ad83f4938f386445149c585724964757874d13ed26c60e68ea8862f0c5c1f849a3884645144638b3a8c470cd441d90c485630ac41f742b7918e0cf434d8de5056e27144f3847f0c464b0c02248ff9bca20ec71f4869a28a11b425b47919d0e223a379c01d021511fe1e082370529060e4908fc6804b1afc0c1802485170fec1d8848c83071a64475847e8213062453d40258306042401287b501c21e3414580e1072d15c63fc8741051f0b64452428ba55615c46a8828b051e2b9c5868c7d15e50a3e6a886591182231460d8821104620bc2268a71147a28045748af5051e31ec55c88ff0fd61fe44d18adb067a26e42d09204851719fc2b8828b18de2c322b8d21d11810a2e33f8d511182231460d8823105e11345388a3d14022ba457a87910ff2268c1458adb10d2231a0c1c18301c200943da83978d2a23fc79986f28527160c1cb816d0d4219ea147c4ef0e1a2dbc85d8fbb131a086c6418911130e3a0c2b8888f069223ec28c84ce83071ee408480e1004a1ed4136878d05262e544d881831a062b1a0c1c7b9172a1c340c18a0514822bac57b828f159a2aec65c82db138d060e3dc8bcd183631dc5168a6113e22b0c5588345080e242c63f8a5b118a3bec72d8949031a060c1b9821b0db131de3868c1b0c7a13bc65c802b121631ec7c691b1118a1fe463a924115552f364f68a2914ba2b045708aaf1216296c4c69284972b29b44fe8ae7160a2bcc5878ab70c7a3eec4c688c1118a0c244e18c83136e20c42e385bd1a89270e6368889123526c64d88b0911822314410844d1c722f344de872d0b06289c3f087e9057e47e466849b18f721ed4136878d0e1a270c5028a4114ea) (ReplayFast.packedGroup 6 0x6b40d58390909b2be48738b0a8d872d7436188e51726028c4268855144e235262bc80518ae21fa6a0c89125e636ca5c9cb5d11ca1b0c6a08b9297e708f43ae4b938d86226c6c79353216207240e28bf3172619f432583ec90ab160442686c316ca36cc33e922910a94d563d38fc2a5d72a0495e8aaaa47b1fcc3fa8910939f006c00b8019139d2d769aa86c311ca226c6c78d1725d642c45ae85d3247a2e4c33e93578c9a3eaa967d2cf15ed4d5636188e526a7363c18f8d16a6a3226442888d4a69f1c7c8d545518c9a15429a6cacb1cae2b1a731ce6301d942d60b990b4a697205444053498e3e1e8c3c04fdd82423f72975c1c9038a4c845c950b1802e4baa513c5811122289c3f490b1003a0b0a944c8e7251108361068264a68f113c43653458e5628aa9a1c23b0ec54d0625f860ca67f0b84162533d8696395a99dc44f15954ce63f88cf50e814cde15487cea227007c88950ed8e3e43b2889c52322254cd65b4823900fd0ff61fe890e937723ec4dd4449896612e48a28f0705e2066c224533388264b4a998d31315ce4cbe3cd8b04a65b2bd45788ca115ed4c1e3d69306861b21c418687e299131e3c6448298a65704e45244145896e05142595321a64219f2994c83d0f521e127a8ca511ea22932993c7eb225d449e0369126a16302842c090b0a64b0e7c1d58a7ea64708e414b53218b9e135c85a531f9122236298ec72b0f054c6e589870f16114c6629284dca4bb3e7c5e34c6598ca19d433b857b02ce379492e4a2f945e0e243ad4f6d8ca63db298bc339046e0a7a98accc7157508ce39282330eb94c4e3c7879515c94c465e4807f11720bb43ae4c3d8fda30f2987c3c52241004600888b4a61b2c2455d8b57154d390e721836e998f2b346638adc8afb1ca42be801a9fc71c7c2818fe3112e0d74976530b8f361e7454d53098a4a1552983c2610f094c161aa8bd708520b841fa50558e4243fa3a7cf330e9e1fa2667c473199d212e4259054a6074b9426b92e69adf35bc51550f388ee43ca980c09f01320d7493052ff98b6006297ec45915b94bee2ea85d90f01498693083f6a5f30c4c1878782a5ef0c5418c8782a5eb13bc1108a9aa5e70ae440287e2a5d331049744df780f637da978c2b507e94bbe9738bfd16ba1e0a976c045008e1e1a2bec52f0af94bae00d80190a214ba67588ae8a30b0d0c55a4a3fa30a28fa885c52522154b9e3c3908b0f014b962e985cf0f0142be8578ae6a5c71c543e552e19b863062963d08f08b24b1a96fc2ef04894b763ff872105fd0cb619688689faf1c8415c8fd70fcd4b6e02b829ea5b3104455e52d7806a123a881c47111b10e9e881917f038240e41d3909ca033406457952d5940228f45388b3ca5a727e451a8a6916794b3e55d834315762a441cec39d19953f8e3928fe2862f0c5c1fa45518c6618bc08f85230aa23f8c70d52cb910e21f4189833e9e930d0c7a452c38fda2ae2959c33305394aae124821305311b4e68286d2a53730643ad52998722398493450b58cfa42d433b44d58ab61354852439b873623d294bc2390ec54a5611c875c8a2b16c428a5291869e23ea942c5eb110d49fe4098d7ea4cb1c841aa82350de9498e03c823d16d149867e582c4a4b311e446c5251918a230422688211c71491e2c182c1013149066f29204a42708ec838829f05360c3c1354f178e423c5a492c92501d9482e47883350ffe20ec43f49cb802e006c00c89ca9b03195c2f78d8086e7320c4888b391296038c1b78373075a089a776c93b1dd948062288cc69a8f18f46a350878c86421a69cc7a11a711dee44e877a9bff10d46ff515b8be2456a854c89b215147ee475843d1ae6454262cc8ef142631645d24e5d9052397277cc6431df1154e0ba8552a08f02b48234d7ba08235ea4d1c8f11345256605689589fdf00ac7f7413f8a6204fa8a4c46d22910c2e1aa830a8a9f0d6c2a7519d913a46723bdcf9f0ef5431637790c4a23f094c88f4dff80f237fa3ccc78f14bd04b63cc812c9f8b0d547e246238dde188a8f6c8df192d47a61ad920aa34b00848d251bb8e2a46ea885c0212215434e47890d291ff01e447f447f866e11fa1f4c71907d1234640c88d0a3bb0d14932417d913205f2594c89d165146f644891bca1e722648794b85913a2e12781c3b51e0538963978e2490eb0f4443a4ddb91ce376a804c591201146de1b08b1aa1f71b248db50f5814643ea83cc61520f1414644c90509f1f1c7c7c74d2591de3492832c35521e906ee0dd9064a063134c818406d85e201b2850c3c72141475e05580ad0925209e413825917a501d63ff8074a2e745cc3ae51d59aa2223a8e6c93502bd41c611a9070a30708d45b35173a46249f481687e68217221c442880510a5033e0678193021545863c98c40a2b303a4310513f8b6616ac443511585de44541be80d1021544b618d826aa1ef49ec58550e789de2bb2787c2e705d20e0a672c01719c90e9e23183a71e1d438e2318ac2a197439455e50af95d2208c576501ba3c22c2a80ccaf510462be27fdcacd154e287c56e4fc785ce0bb425b4f77912223527b3c23d0ec12dce1d28ada832b065403f41a9891a123c17b81a916e53afe2cd92469d5f2ad43868ab69d572e0c56c4ea184723a82513c581144d111e5a082e3088d3aa685b8b829d470f0411683849d27)))) (q (q (q (ReplayFast.packedGroup 6 0xe9422c8bdf213a2e044e7880123f63bd41a190371a9a230c410882d0ece1da43b6802514ce3ec469f8c9d0bf2392a012c8eb0d32009445b887f07f2254a5efc0412132116428846258036006400b80471d4e408a288c0190036005c0238ea70f5630dc3c242df85be0a62122c8210fc9010600d8019002e144400c801b002e09148808645004634dc4e58041213a1e5419e826d021626244ba8bdf02921ec453389bd0be21c3463d84ef111e2dbc5df82db0c124a041a6868125050916020909d11e20cf400d8019002e1adc1228625118234144628d031042273c22689a9218a378c25b90a707f24514374c8a70cfe3e1a122c33d0036006400b824519ca1ec45ef80230dcb191470d42458d7e299c45e88f11a6e272c085801b0032005c122864d0c8a1ba481c802309de17c47a38ef513ce330c5d8424580360064912404191e20cf400c801b002e011c0208f9f1d4e1eac815889d271628fc14c83c10e3e091485882ef0dca221a5e2cbc5113a42c2288d17f21f6226c2884d378032006c00b80470082192c685c5ef0f6a157266ec8990e16006400d8017008e3a9c8128787139e1e9c38789bc99371eac80f4bdf8036006400b80411d4e0a7414c839907820f1c1098ef517be40e2289c10303d2052a170c5e91c05042e31d80190036005c02380411f3e042c64d80230c7a272c71e91010f521ebc68586b721f64274289844500f60b8264dc63b0032006c00b80471f3e47240858149213a18ec00c801b002e011c0208f9f19ba342c4e586431c7a440481c86b721f6465c30b8c9b1dea441c35480db06860e7c853836f118234dc410882325e6273a685c5ef0aad337684e93890c76006400d80171f3e137c8188cdd2072190c4e58e3d22021ebc3da86b721f626f40e082531182329441089cf264e1f8266ed09d1a1618ec00c801b002e011c0208f9f19ba18c2685d0310c76006400d80171f3e38f488086b721f6186c08182e1918220844118e23139d042e31d80190036005c02380411f3e3a9c95b89cb0c7a190c71e91012716008c81c86c9213a3114449810b271a142c66e861b2106036c0818ef5262201fc7188b69073e0d0c85382e105da0dbc1fa8d3699bb1b8c685410b8c2e18748c586e3220e1b7c0a8810b06720cec66e538d8036006400b863b220243ec35f8f9f0d6e38f481890331182208441187e1139d4ade31d80190036005c0238041256d4e2631d80190036005c02380410f1a4e3484e879527114e3600b8ea700323e7c00d80470c761e349c5ce3d113a1e1a9c4c9cb256f17bc2ae51c78032006c00b80471f3e186c71e91c92202185c70d909d0d6e142c449889b22fe340c68289a9139e4adc8a288c1118a208422692f30f120fc2780c81119553ade2f88f008377227484e842107de224400d80171042208c4e781bb238e3ada0ddcb2f084205e40dd807b03262fbc2c28bd71a5a1ffc3f05387913a42729c2c1a30d694e0e2d485af0e0912c63278053078a048408f84b1008d35966b2834b1599010e090811f25fe010a9c0c89d0c5a072c973537f81ce182a9bec3f91ab946be1ab8c5f231246ba9bdc88d076e0dba9bcc89311220f04890505b9126041c82d4a13886e284a0f7c6ff0e0e06740f74fb18686223c6a6838f0bf217dc7d852b580da068c39687610b5e134c95a807ea6ef140c30f806d0ec11a7e1e0869ea6eb29943618a78812f17c46ae88a30c120b740c5859d1906240c035892b12fa26d49bb809701da0d949ba85cd111d025e00580bf012d4dde2f886090b3a13bc27087fb26ea03b405f80bd111e1efc8ad53758c1216745a2855b16714dce00580bd22b63e0c1ffc5c10add0ff61ff83fca6e33a2c41a90fd0fc135be2268be0945728ac0668d6ea6df09cc1ca536d8e5213447f55269864a1242715c3f507de071431b48759c5621d49344e199c322c5a9b5cafb16021fb457f53699cd218349b3caeb09de2c229b2c45915a94d8e56e868315a54d8643a8be6988f4be4623535f8d921bfa855cfcb21560fc2008c6a9002138c635f8e30a5e3228c4538595030244e28d7c1cb0c5d459656f8abd01622c5a79dc35b25e138fe937807e9aff2c441298a6a964b146428d8b249a3b1b1c8b24bbf86862daa217c8b3116210bc6b945cd9fd21c6c3fd455b9f6e0d1c68687fa89f34b942c344d5891a123c1928f3a8663149427e855883cf01fc5e48d7e823b193c08e8053177d04763da811c83c311fc03f41498d86009208ec1210c9e04740f381490a4e3e7a0a4c64f03ce052419890a1045a047c291862d0a21047608e864f078e014c0828101027a12c491081e10a46156a258c021045a41c460180190a4e42920f0d22109f23c1c03f83370961047632783c700a61eb48d7935d023a3e7c29481e70aba156c08292210b9a13f426a8c00823b1eb41e38053235e193c08e81c903c2026468e8525020215742ad85a91e0e38fc03f535d84c20cc414e45e18a5217842ac44b1896209ac14e44b18146027c198829d17fa12c20f3c3c700a634742ae855b03ce16a4314cf07233e01fa0a4c1ed078e014c0a486291a393f861db83491fc14d6e620821b1a221c3c6378ca11d7e0d8c20c888f122239fc77453598b9a17643835229817e062c59950e78d5a3f425c9c633024242c25aec8eb20b1289e38f8de890ab) (ReplayFast.packedGroup 6 0x4ab481c81bb11f624742358117072906ee00d801700320fa41a589a906863bd401281c104a61e5c0d8917f11161dd46648341008e3e7c28c89cb16f6191c0dd90eb22010fa601281c10f2e06c48bf8253098a0ea41f4801b0032005c4c48975006e223c90c8d3f07261c3438c871708d2118c67289a9123a23ec08a843f20724ab477a44c5983620b42e28776887f00940e081b122fe006c00b80192432118c4d4844d04a60ea41c980471f3e045405d903906de311432483f91126471c88083f1032e38c21f4c02503821e5c444843f07d2132464f443f911a00940e080c71c2d0fa62628893112206c48bf8025038210fc4e7888d0036006400b898912ea00dc37288c118362314410882f089a0ea469f8d03123a26a447d8d7d03760a841f48ef48dcb00940e081b122fe164644688890f2e332445f9218898b006400d80170dc910fe0d8917f004a070412ac79719ad06c67cf801b0032005c3618a67036217c412a43d5804a0ea40e041b18036006400b83d5137a1c3421f90a7111e22f401281c112ea00dc0d891611dd61c343cb83a904a633241a7834d202e30242e384bf137620ca0d8c01b0032005c1ea89bd0e1a1b0c533843f214e223c01281c11dee1e5c085898912ea00dc10c81b10d0639a485d860909d21cf491488a8887f006c00c801707aa26f4386843f198a3bd221fc01b0032005c1ea89bd004a07043cb843f0fd620045b689cf04262e0c1a088df22a24744606443f91c232ac87388b287ab10fc00c801b002e0f5482e8a06887f1b0c533801b002e00644d483d5140e00940e0925d004617c450f834b2132223c471870b0e2a314c4e78807170e10e488243d5821600940e080190036005c92e80230d86299c2f8898912ea00dc3418e691aba228c304818b05ba1674487843f13520ea41298be707aa47048ad85c10cd110fe00c801b002e497401186c314ce042c6ae8e6903161a0c45182dd12ea26242f886090b3a24544d98c83126a2444398803707a21334260903f17061fea216c7a70e3e1e1a12acbc7004506c692e8022804b006400d8017004a30dc01141558e1e2efa012c02522fe006400d80170d86299c0d88683140e238433f85f102aa3bd421f8cab116a273c2168fd11352206c1a58e5713790556085804121320e94012917f0d86299c0d886850d0217c40aa826d0036006400b898912ea0d0c81b8cff1222252c12a83710c1a07cc4e3822684ab00948bf86c314ce06c4342801b0032005c4ba89890d0205540209099074a0d0c67f890f127e35343418a0711c219fc074899f1d66123a0d8c01b002e00640d889a9069600948bf86c314ce010484c83a504aa17c40aa810b131225d401b888f0c122cd433486670e1633742628be70ac2164484e81ff0e1a1c547298ce5139e0b2440391048363010484c83a504aa00948bf86c314ce17c4136810b0036006400b8975006e0f443df8343069e0d3430580db0c12266c3348667137a05fc26084ef207e23f459c89391256241c0ae80ed00a207540d881388f7f006c3df802522fe1b0c53385f10216006400b860b01b618244cd89bd138f13bc5ef499b8036419477a823b2002271c1c147bf808242643df8c67214d1efe012917f0d86299c2f8899b113e00948bf83d1008242641d282550d86299c2f881550216006c00c8017131225d401b8a030c12223c33384c50e321c3467f859114220dca272c5f11705095600c801b002e1efc503802522fe010412a847b1ea50956085804121320e94012917f0d86299c2f8860b0032006c00b87bf140e05541e884e5091e12340c281af04aa33d467091fb1de90956012917f0d86299c2f8810b0c12010484c83a502aa006c00c8017131225d401b8cc304aa320c4888935123213346da84c1207d330e012917f0d86299c2f8801b0032005c4c489750b82133449d8d37120613ac4e544e587a2006400d80170f7e281c272810b004a45fc3618a670be2010484c86090f7e055400d8019002e28442758bdf9a6e272a272c3f9004a45fc16488e11ae622d212ac5f10c1213942c8866d099a02f40da8939126e23ec591903f04aa0e3a508c60b031618244c48975006e107c6418343206e2d1444781ff098a2ce23dfc02522fe1b0c53385f100824264085801b0032005c4c48975006e39a430489d3179e228c45382dd0b3a320c4888935130e133426085c1207e15bc3df888e82ab00948bf86c314ce010484c810b0036006400b898912ea00dc2268bdf214e30dc01185f10d0635744e98c671422228c30483f908263bd42ce8be11906115422b815512323e0c2e0915a986f009492e917e97bf00948bf844d1ea5266e84e8cdd111d254e00d8019002e3bd4832926102f201e42158db08a231a1c336859511450096020909908b20092049c99b0b3e320c34782db012500960209099004a429c4618511213a20bc5ee88c50036006400b898912ea00dc1d2895313520d2c8a68d3f1e15254e02090990036006400b898912ea00dc01290a7074a0b5c77a851112a6273c0b880412132009485383a5016a230c84e882f118a1adc5ee8953139e042c00c801b002e011c4c48975006e3e7c6d98d370c62299c4e586450d76008c8498d5d05ba269a4a9c9531702144484e49538082116484c40258082426445e801b0032005c4c48975006e)) (q (ReplayFast.packedGroup 6 0x1c9c71c93710fc2224c87e857f19360114143828302d241d474e906b21562af48848edd15f11d3e3d588350e9e0c8c19e833906662b7c1d289bd00fe22ac00b84830bce21f43f58801162e38ec56789c714221c142ea8c9b16560a1c14190751579284656f81d103d244c48f3849317c24b624e3ccf9162d22ae3a78339106a1eac4de807f067a2b7c1d283230e4e22ac64d87831126267c0ef87e10fd620044398b171c762b3c67c8705114a0fe469349bd900617b443e48ab8e9e0cf419983390f5620d4393825f050e0a0c45588011ae61f8c3f0887d116e3b042d08d7491570c8c56f83a5106a2c5c71d8acf137a1fac4018de510e6077c4e38abd115619fc7b28704938f077c2158e1f2436349c38249bd906a1c9c3f0887d0b42267c44e8e8a937738ec567474f8f5620d443f8da3110a179c2f789bd002e26ec3ff8801162e20146f287eb106a1c9c3a787e9133e3a2c44990f91606229445183f90cfe1a0c57c861f020e064c55e83f51c9926ee3d58835110a179c43f87eb1bca17bc3ff8b0b100226f400b8aed100a368c39389c71376272e44e87829377077c58b824904be3b044dd804502ca2b7c1d289cb18f62be488380fd1b1206924e3c8350f5621fc3ec8de5110a179c3f585dd0bde1ffc5858801162e26f400b81df15da1e6c4028da30e4e00844dd82c315be05941d289c70492272c39f84df140f14c426e49cb91162cac452838f157a0fe46b749c795be0e9464d851709a2351457c91070c3e036c0839164937b1c9c44e90569377027c16189a9a28a11bc25b499fa1f243f24cdc841107e005a4ccca9504a635c24c4cb231246243c4e0890b106125d63938f9692a723a466748fd820e01fa40dcad90f2e2a623fdc8e51b751efe5dc8e608e93195c0298d0a8c4b081c13244b182222f1a240c523096110fe10d8009200a0db40c58e50886323dc761934087d30f1402987b304764c3c8389213187e224c1ac84fd25d90f9e01d803d14d50c26460830911890f561e38bd4842b10bc5e486af086222d20e0c721100e22c43ad80378b5e307a012c5b10c2d008e05184828037028c2c240198d924d4a00bc3e722fe1b0c53380190036005c0238215213a3a9c812889907aa00940e0810b265220f44e59349090226f401b8a0711be0fa477a91510d6219fc6ad802287d3237c1a18b6b04420db401183f918c100de01281c11d4e0f9c8bf80190036005c0238215213a4ca44e587a1113220f49a489bd212e225481284810f0a1b0c53389cf131225d401b874918de31043f68c6d19423bd433f818f0d06084c10f82191c1e0fe464189110046138c1c18b391cfe468406d888f2072031484343e7842a427421f83e7214e00940e083e90c4a273c7c48ce50ff6085484e871f0032006c00b80470f4628fa3a4c78d0f4645744de46e58d161fcc45146258c4a1b921f4c215213a0fa410a909d113a0f9c853881b1042085484e87bf089a230435b88351042005c00c801b07a2085484e80250382011c4c48975139e1d247f5878d0f461ea44de89cb194231bc620870f18da063c10f90108e93273c10a909d0036006400b871f12a61d244de481b802e3bd400c801b089a42643df842120ca0f441f390a7042a4274023898912ea3a9c3c2878d0ff6425c8d3870b1f521c9c4de83ef058a328463782c9031e3afc80847fb842a4e1a3dfc01b0032005c4d48463042a42741f4c3e911851dee1b8836d03160b747f243e787ce1b9610a8bc521390f9e00b801b00321b9484c8b8d042a427401280471d4e20843c2878d0c4a1ea43d189cb137a0f9c2778bc10045189641082150c4a4272372c215213a10fe22c8c1507d3208446286b70ef50e9e02586a4842b00940e081bb21320eec3cb81b122fe006400d8017008e26244ba80371f3e094c22c83a1072a180c445834f17f2131446187750d6e06dc4178b230c6223dc28c864b139506ee10a80190036005c0dd8de3140d085601281c10f2e06c48bf8cd7139d06ee0d8917f004a070400d8019002e06ec73289a883770e9c00c801b002e06ec011810b004a07043cb81b122fe26244ba8037042a230c4628bdd105e0ea41299219072a1644445903f193a06dc25f89230c1226b434186bc842b06c48bf810b004a07043cb83e918362304417801b0032005c4c4803708d62c8c12983a91a0a273c41083d1074e260c49881bb0046121c4ba843f0eea09dc372888d1d8617cc1c9851f0236012c69c827f042a2562372c02503821e5c0d8917f0032006c00b802304ee094c3ba88c1105e306c023898912ea00dc7cf888f207e146426389cb1c8e28ec4cc443f804625d401b870b1112222c38c871725e60e4c47d80bb1cd2182c4cc867f25750fa61d380190036005c0dd8023021600940e08797036245fc4c48975006e22fc0dc8f3707d20ea41298cc9098a222c38b8923072623ec4d680bb1cd21af21f4c1b108d245fa1d3c025036245fc3b280190036005c0238f9f087e23141f486b70c6219341d3443f836245fc01281c10f2e006c00c8017131200dc129846908d6131448e43e9836245fc00d8019002e262401b88c3118a2e045ee8821105e1adc4e7891d0d7626646a090b0837700940e08797036245fc00d8019002e26244ba80370752094c26283e911160d0c1a5834f069a332477a89a9105e) (ReplayFast.packedGroup 6 0x3b6c5e4829b046603e2370c1cb22f11356329861b1db603e2196c6a7220e1b84371832c87730ee426a4c89873e3ec22e6c70d1911001600285cc9c8700a49144d8b86c2390a5a9c02126d90c4e31e8b52861b0c4c1864b5d82de4c02108c6c51b1505e61ab821081ff1aa45ae409981fe02620b4c1690131058e0b1809882df05bc04c40f581ea026207cc0f9013103de07b809882eb05d404c40d181a2026206ac0d5013102e605c8098803f007c0bc401d803a05e2092c01d024939465538d3915d539369b18ad49c8f070c6ae4e3f8c823d1a71ec1d10e012d4e2f88f4e83370fec5a94191833606442a94e31a5fa2c5a190c2bf0641387e0cd81990705084611a82109a47348c702809882d705ac04c4e1ba0e203ec1bf4e178c6618e432585349c1f084c814435d86b60d726ffc4fd261137d63258d1c9bbf222445185ff0e7d36d62d984b509660674175807e9b67026c9aa411f823e45b26d8c1cd25dd3676556845915790d6644a835706b135f62988e009aeb0fd418b82c49adf0c6c1344d178d92345a36dc6db1086345a6adc25f17090d661ac91891fd5354e80d91469a831ab45d24d3795f617c45784d0fa1c62be2148cc610d520a447ae4d0b8142027c4294ce58e524c0a06cc0d901313376742899f1ee1333e9758ac299873b4c55a4c9f88ea12da01bc03711610c3e18e830f10fd25a62e082a912be25a404886bb2011326e46c8475002d323e0f688f1097531d63d7927e903f16cc1778de51832207a632c33508e612e2509ca131bfe3032629caa50fda2a82172c5b300da0b92622cd7308724362617c1ed11da0f0c21b8ba1097637fc19d8c0d1ae630ba61bc1ed0cae1c2245dc6a911751d5e1e28756985f10dc47788b6983f055c1ec4bdf8a624d3a5eac0210e4a460a280c50100fd2f16392823e97731c7c687433f867e22025cac35706b202625c6cd731955207645988b5103a35ca07dc0fb01312dee40e8bf296c7151c8e5499f8d9a267a5a6cfc915a50d761ae8098966b04e409d80bb01e1299e41c883b002d008e050802289cf23dc273890e947f0d541fa4a3b80da323a508c34b06862b342158aba94171f8c2e987e6909321246fa49cb839a005a4ddcf1107e1120e08181a30c3507161fa83ef038a120a23bc47908ee005a4cfc6dd002d0b961f882e5032e01fa07ec0fd0131141630b861b0a0a3c448a283f0873b0d0c1ce48ab969a026243dc71f187e1d742d8906e90e317c431f8e690c12246c07380df1415215e48588a5114e1e643fc914a8aa70b045ca40758e4201d43ff92dd25e61f843f18017238a491c5a681a10aa51196417846511851f4e4788c7485bf1c5c73941bb88ea11cc0dd422b84560b7c93a45258a4a1e1627d85548f031ca429886fd9eb21b1c8e493811eb10a6e883916e850b18ec1424289820e1aac30d4285913a1c7c5138d230535033644e86fd0c7618d47ac81cb024a18ec37e889d22223d6431a81cb003e03343bf87a913361d3c852878500aa0a2414291a88eff1c7c3d2874fa5f64b9a04ec7a701390a6e8d7829a8dfb14ac88846f7a31214cc00b842108de05bc5f046efa08227e22d3c8a516011686449837c8aff11bc1f7437788de005a199c07f066e400a161c3ab15250a6e44e8357231218d2143c1cd1aa5027638f91208137027409185b10b66403c04d872b1bd10a0e3d5833d052d026e04e81230b62169c04c87290535026604c809a82470f0471a8f071c7d02761e0889511260d5c1ac87ab25da048c5e0809d0a0616c47ea8629020a0ddc143409d8f56224c1ac8357112a4bb41e0833d013a169c2d993190c3e04141bb92da813b2f043d581231a3e0cf47ea889306b20d5c44a92ed07823c1c314807f020a4c5c02b852526321e0498188570505026e04e809b002d0a6e8c484dc850712ec0df84488247048c1bb83571126041c08280ff0e4e0f049768287050601fc19b829f00ae149498c87d30f010a1e2d884fb00fe015c617428391261c9c42585a71c3e137498c877f00ae0a6a091c7270f56048c449884b22460a0a091c3c106fe3a4c036812285073a4c41a8e1e824716c430f4047906a1c9c40188810b421f82022c7ab106a1d3c0228047100617b444040478e9e23ac0228b170f561c9c44e9057050e1fac67c88f115be23ac1d287ab12ea0924022872720ae097c14387eb26c22b3c4028de5106a1e04161801709062d8c297804702d20d7409182828587267c19981df04be1c9c3f482c302ca0a0a199c1670cf50a1e41a88810dee1bac2f3801718ca1c9c9b84283962e2c0c4528b2b11460fe455e8683034a041c57c4123962e066c0c883f11a762b3a022c8f111d621ec43880450dde1bf444e83330f5620d439387e125ca005c0de8632808b0ccc19c88350e4e0a0c03f80451bbe005a022c8350e4e1eac4e58339106a1c9c14191c5160601fc199832315be0e9458b825f1c761f8456785a50af201140b7835d113a048c31d8f650e01048e0228f65024618cc06c864501b639a457c428386722b7c1d28b170f5620d4393807b0afe028445581650fc226ec12482870506267c745907521f22af458190310686104481b844d20d6319c79389c78d062be24ddc99f193522ae19189bb15bd15fe1918adf074a2c5c4dd8333002e3674581848300f62c5c56f87ab106a))) (q (q (ReplayFast.packedGroup 6 0x43ac3d490f90eca45bc18488c11a06460c2659147010a022c03185c71df220a48718a01160e1fe46a2891121f64ab487392b9068610fc4508e7f2171132e02d8689114e060433586690996170c3dd856f147a3b222c5c587027e005c0d3889f26d6003c3c687ab18a643ac3d490f922de1adc8ba8e190d7223c40f2808f228e374434490e7114e0fe40c3818b096e12d443c83c30e0e438c31d8c30811f1ccc234834b1186460c415808e827f20fc2db889f26d6003c3d490f90b0e45bc47890b11c3204fc18488c508d6451c34488a7030219ac2b09062827f179c050889f26d61adc09f90630b16169437f863b0c9a191487190fb22b6277e2f884ef13bd003e44f85870fd611340078de708de38644cd8017118a1adc60f88f10bce04fc83188830b16128c2d28704983f227c2c3800f1bce386423780171336113446286b70fd601cc3e1c5e72202173c891408f960e43e4399824f05f60bf4446834304fe084c39e90e70096108487183c3255a0e1487d920f1ec5003e22687ab18a6227c87585870eca460c1a587c3147a29c40078be7049e023c8a08e18811f2c1c3fc844d22de227c361847526d6005c2db92d50816307a007cb070ff228048c1844d113e45bc0d384850d864dac0ac808f06960f641ef8be70722228420581fb023206dc33586690996003a3e1c89f23060d2c226916f1a9e3864361847526d6005c2db917f02b20e441ec83df036e22843e1866aa2ff1fb453489f9146a1fd41a58e7517ce093c12591311ca6102c1ec4d4f8696113445e8485034e3dbc5ee8733081644c22c3c89f0f5643ac3b2916f05ea161c226846d08e638645ee9183069634fc8a3805b08163dbc8874587913e353c2c38e189a9f21043fd4587866a027c051889f0fd622746a7846b207e231487388f124b61adc35d85ed027e4dac7838587096e45fc37d86f903d6488a8c1cacb0fda2b1a8bfc35517c20fbc44b82bb0e5205d2887ca3d2281353e44e889f0f5643ac19a82f5013e1ea487c8c5322de1fac478925b0bda353c8a3817b1ba201fc873843321b212dc1e181d10dda1bec37c90e3221e190c025861b0276039c87d4d4f8fd6496c2f688f1113e1eac45e8335013e028c3d490f918a62f748bf8463117e1adc35c813f26d6161c6a788690df219d26a7cd4f21ed45fe47883351a06230477c882921c62b2c0f68868a2df1fdc3f98b06a2db078c0a8516198921bfa1a8c89f26d6191432690fb21c61a0c2f8860909de0d42825d313265d2cc64738b308dab1b5436880169fe721fc6f688529a6f2c143f68b0c93af1e34825913a86a343ec31f8b051aa234dc44f936b160e1fcc3fa8a6913f228d43ca888f10e239a40fe835101ce1dc448187bb127613324d3c33b220d18b61e18f0702023fcc25a44c391e2266c26191608c4f1fac478916d0a6645840f289d70a5643e44d386270e0e17b444f8703024242d470c862d220e0cec43f89a9104249ea4d3c89f216a386429590f90a6214cc44e86330c76193432289a721c542d623a9174934f0eac87d81a7160e1fd453489f9146a456c85a8ac724f60d2c2318f6f1a0617246ea840b134d45b63f589d7113a18e45948f5921f21934322862c93af23c436386cb22c118b687187eb0c5a275c47881cb0d8e45824ebc7eb11e2275c44e90fb0fd645840de828722da285c19e8bb1096e439c8c283f91ff145864cd8017066a21fa316c62d22c145b608883ab113e07248ba8e1922b642d47308ac6a2c3438c7d5932122b743ec58387f514d227e451a889f26d634dc34188711a1b0d34686514b845a0a0a08fc89d239218bc090811f0e9d010e2988533113a010a8a3d131160e1fe496a51318fea1fb4969510191e2179c8f186c11efe15cc880512391e2481c7bf910180fe231c3e950eba1d60ea462950ff8cae410a87ec7ed0ff229c47ae8b0ca1f72bd43f68af0a1f32ba43f68ae4a1d70ea455350e7a5862ad2871ca8f0fda2a2a86cc8f11e0e12d425981eb21670cec03f50b1933e236a6f3c8e7107a11c46f350a78c8a14cc3174c9f83ca327a852d0dd213b4afc4cf50998672436a60dc8151a4120b62d7850e814b306c41680a4a12f3e6c42b506f89de1e6c31e88890e8631ec110822304363a0c4838c830b3e1664308854501d20132835c03503b5419655590b7244d40fe1cf83431a7d40e64168b8ea06f194c30c4a4b8d76292a815c1ed11e20f526e4c7371b91409635b8cb0a047382404c501f8a561afc7ac500f9692222c66450098e4602623b5c88b0ed60e4a7f2c7b324253e5e10d8ef51f6d32367cb8c8c9fa31ed46af4c8da3f62b2c47080191ea61b243618ac5191a42dc8598ac9178e1c545b58ac29f93172417e8918989f17c4334866726e60574047856e903319143814041867a17bc3da8dbd110e20044088819181a313c3e981eb0bb226c425b831f00813ec66078811174a3a7445b82391ae53ea65b484350ead3e7e36581211b993e5e8fd90b70d862b145e08c5915862b1c6b48de315953dc6346937e9ecb036c06c407793a61b9464180771ad6230a7aec90b0f322cf27a7c45b1185025e04b8e689e8f0d2407183709deb2224446879091b3267c46c4ec592aa096a273cec50e821cfc10d84e69da71ca439592209d67191c87f4ea783ca1c12749c09b1f8539ce7ae86a90206) (ReplayFast.packedGroup 6 0xd464788513001e35443f5835118a644ec1b490f90bde189c335d2491efd189e1a8836921f217bc007913b113e354470c8513014a314c1ea90e311e21fac25890fb0c820e5c2c3866b118206cc313466b8fd606e435d88c30c4f4dac410814910f9178e3fa8d0517023ed47ad4587801e354428991b1184e45bc8a390fd23762c1a1cbc4b121f6227c0bd807f01ce39a49b5864b072d12c6883905886d3003c89d889f21d6144c62983d521c614dc02587b706d20c8c91d4369801e354428988f10fd6492443f435191e2144c3f5833d096207940f5835108fe43e4989836888ff17bc86d4369889a0cf444f8e1907aa23c4289800f1aa2309c3f5853700ae46c446188c5170220848f08a7120fe48140a485ed0bce4dac03f801717fa1aec236847f06d2425a1a8c4b103d6079444f8e1907aa23c4289800f1aa2309c8b783510bda17bc2f3807f137243e402b80170592439c82582f5236202942c38a71160e178c20c903f21f9178e0078d51113e386428980a52362309c313814926d6215c2f189ea8c4f0cf43f5830f1c1e0a622f1c89f1c32144c613846b10ad161e3f68d0517023d6c53481b91f6a3c2c2bec6891bad144e0078d3686a30cf444f8e1907aa438c478800f22de1fac9028887104205243da88c126d643e435c86bb0c86230c1a886ff0cfe229c1fc84b30782439c2348419228d12c619e88f1096212dc25c8bb107f20e6487384cb19de1c12265c3d521c60fe41a18ff9113e3864613916f0bda45148c184631de6229c814836f1ede0b6c0c68f128963113444f8e1907aa438c478800f1aa2309c3f588c511862f7441091e120fe1fb40a48a3d14e22c349b586bb212e32241fc8ba121cd0f5647881ed099643ec1ea89a10afa3db419d867f0962144c64090028a27003c3f587b7114e21fc7f983f9063e12da258c4cb21f623c41ea8f6d0ca643742f3867f0afa0cec6ed80171902327a1eac1ed11e2003c3f58513133e0cd423983d50961144e3f5800f11e207b435b84cb21f6194c44f8e190b0e230441085130e12162e7bf91068a27194c47885ed0bde179c3db805910fe0cec19a807f002e072c2894587913e386447881ed0d6e2f641ea44cb8b0e1adc09387eb113e162c9b583650bde195c8528e19036717c4341916f118223141848f830cce06cc2e184cb228d162e35b88f1001e1fac44f86c302921b143608e19002e0cd4612887e8b0f07b409388f1001e1fac44f89a106ca1b0c70c81490b0e01f419d8ff310fe21a44108b2d2305161e0938365118e19343814365a1f218f444f800f1aa2309c9b58d5d0d0617c4734888f0c12062c05f836509de03b45838a69125248f22bed1071ed912c695f88450bde1edc43f408f8bce2cc2007c00f113e023c70c883d113248d444f86c326d615cc8c183a507c21a0c5bc84b121f515ce4728d61133e2352047c00f246a0e9496380b5011d054e1948490811f003c963916f17ba023c0408083228d023e00792c7246a0e940a987d5011d054e00792c71186208491a889f17f21adc5ee83a522de054c8a386bb036e4dac47a84bf21ce43e431e864321f6251c8714153801e4b1c4618821246a2fe435b82f51056054c25f90f88a9f251c9b544bfa27a3b1a0a9c5370a9e483c085812b913a429a047d16f001e48d4613890f1326054c49f8c83177624d45fc86b7258e2f7446183a5011e0234044873310560c1c17e888d06960d3c1a68b07115a12342488b3902ba044445081d902561af46e6866d21f21304108c79b0a89023e007923517f21adc9638bdd074a1d94613916f228e00d40db8d3f092222b41a7834d011e2ca487c408f807a320c487891f1672264c12d81530f4209cc2a184bf0a8901ce41e8b50801f227c047883d1c3201cc00782108a9f18ec32190e3113a1b2c856421183ca23c441081a722de1fac44f8b2d1182230c8c186b708d204fc3828707110e19fc31d833b114e441c46390fb26d639a435c818b228d04fe0f288f110ce17b44d4408f80e6069c04f800f113e1d943f588f120fe21f443f8c5321d617bc31385ed067643e43f6879b00fe28f4538808b1c32023c8a0844d08c6460c8a281651b51022e36790b480e71fac261800f8fd6161c0458073027e1adc2a78211160e1fe45008a71027e227c3c687a90f56314c87590f901161b0c70c808f001e1d948b781a7221e118c8c1857d21ce4ae41a184190442451c7da837100c6351406d904921f5084609f86b7113e1e343d487ab18a643ac04586c31c32023c007916f0fda15cc0d3858b228e20a487b88f103ca08444d1857d096a04841e6458b913e1b0c70c8dd121ce15f48c184630696102c7b7457d82e62cba2b9c13f0d6e161c04587eb00e6153e4cd87c3002d04fe44f878d0f521eac62990eb0b0e022c3618e19011e1fac039800f22de23044628d0308d6460c09f87f50fda20a4969817b1ba2439c2108355165e0fbc0b98d2d002e15f40ba872b0a9e01fc2f18573240d04fe44f808b0d8638643c687ab18a643ac3d48587118a11ac460808f0eca28f4538813f002e16dc4df413f8116227c3618e190f56161c68191831182208400780a102e62cbc95c83f907e2422444a889306ba1e2c26b91f902ed022e007889f0b0e04fc00b808b1c321b748ba408b8b16161c09f8017034e227c9b587ab18a6)) (q (ReplayFast.packedGroup 6 0x14cc3c5871f156a31bc341812b156120ce879889d108e1c9c6d68b51089a005c1ca87c5849221223e1c44d107a227436488dc8f0b267c92c80168dbb0ee45568e45152a464455e86cf113a208436e8ab5155a2af41d08d9d0eca29444f08a1d17ba292c3c28307123a450473f8e5720ba42da3c2d3610ef3417455546dd91d643b410a824926c22aaa1dcc89d152a2ab47228ab30d862af43678d9d14fe1b7431d87790e4e225c1dc85978c962aba1dcc341104229444f08a1d00961e843018dd51f3a45ec12490210a2e14c42a1854106ba16f42cb8aab16460ff41dc47798c762acc3618abd1c8a2a545288a1d157220ac414864b155e012c3bc46dd95662a545568e450d862af43678d9d14fe1b7480f8aae8dbb2acc3618abd14a2287402586430dba2ae441588290ef323147e98f0a8dbb22743618abd0eca294450e87b90e4e225c1a08dd51f3a4502367c8bd0d83367446145c38d1224422d4c07f220e1bfc2d486168b0f0c7c91b454f8d922114421885f002e1c1c0df8d8e8a27079400b43e1869635a21c5c68310e10da654480e915dd0d961fc81c483bf0d440d992350a26003c6a88c2722de227c0c48e190d864dac1b481df18a643ac89d91b10a9e0d941c590fb0d0617c43208d5d179e1824305888f05ba320c0358935136e25f426684c11c8613d40fb8f370fda405c2e1883287ab0f545e3438b913e062470c835121f217bc4728651071619fc9af438b86a243e4328889f0312386447281b322320f821b2c3690a9e003c6a8851303be44ec44f91b103123864361936b06a243e461390e30716155487d865506c9155634180968a9f45bc0408083010a451a1c5c89f0312386431d836521f6239436480190db6153c00b4365913e06cc91a81df21d6062470c835121f21fac2f788e50716439c2088c670cfe1bfc384899f03a221141b2849287170e2c33f90828717041444f81891c3223941a890f90bde003c0d981df227643ac62985131aa21fac45383e107f20d541c182131992094c410827b06cb0c8c44141df86a243e4325889f031238641a890f90f6a23942f78d5f133e1fac43e8843002e426425890fb0a9e1b0c9b585f1104206cc91a8513001e354438381d103be078c03f90e306ca0ef42af85550092145c447813907161de22a7c89f03123864472835121f217bc31d86410e0e078c8714369913e062470c86c326d606cc4fd9234831306cc91a835121f2144c0078d51113e06243c681490f6a02949b58c53149627ec2c3418986a243e42f781b3246a144c0078d510fd6227c1b48c5321d644ec0c480a50b0e117401a88c3092220844ea4189801e0da489d889f21d60d4487c85ef036648d42898d510fd610544e988a721f619fc34481890ca24dac249832311022084460876f0d6e145c33a926b0aa90da62a78513036648d4037800f1aa2309c8b786c10f1e2c1c53491e10fea2e046828d1908ba0da464191471f6a24842e087c517d90da61a890f9036648d428986c10f1e2c1c68285ef0d6e227c20a89d3114e43ec33f86890ca21c049b58bab06d2479a360c26d0a26003c6a880a50d82144c0d9923500de309c8b7886d016a1f54487914712ca054e01a81528d8306cc96345d58a46149c029863b0902053c0a880f703c608b4601810a8a9f06cc1d292348997148c3c2436986a243e402983690366439c5348a35246a309c2a443978bae214a1b4c105078a4c5c8b44351913e0da431e90fb0c86438c1a88e19036648d461384cb0102021c22e928d118a439c35d854e86d30d4444f8e19072e14dc007904b036648d42898d51184e46c4265808108ba00d4461928d1702231480d90e70d764dac1b490e3128e2dcc87d848f09de2284304436986a2003c44f8e19036648d4265845d1186406c3fc851317020ef405a83688997144c0d99235113e0d4470c806f0a6e003c8258d51207246c48b7914700b6105445386891e164b121a8c8e50a6e003c82581b3246a144c6a8916f11361b241a883bd2252235400c86db089a208400b80b50ede1dc40d3851b04b2451a1a8c6c91136239429b90e306a2193463e4397913e132c1cb8e190d864dac2f8864521f516be22e92d68997227c1cb8e190d86226c9b585f121f62f1c36488e507ab428c3174397836648d429b800f20960e9444685131aa245bc9639039193234fc39980b50faa4b521b4c5130a6e003c8258d51036648d41de90392362190c613916f14e22c1c4878f5d0f32259422e81d5118a31dc248436580f617b42d78e6686a3438c361889b06ca43ec324862e83671fac1a883690bde42743f5800f11e20da42f7889f0c4e0f5402a83510d6e38644608821240a21f47bf833502924dac0d990fb220e1944384926703d6005c03f85d51c050da687c8369067a0d4435b90f9113e1b2470c88c5089a2304410836911e21fac90285ed0dda26e425b84b921ce0e64265435191e21fac44f83510d86376c9b58397011e005c0f28c9f07f2229c6ae867f103243ea1cbc513072e4c4c44f83d521c643e4191833d18a643ac025923a872f227c1a886c326d60f5487188f1090e144c0078d51184e45bc3f585ef13ae189c62990eb0d820c8c19d84b121f619046ae86830be20e5c635888f04a60d2c13f80a922711b066ed88f1011e005c0f29255193d189e478833d08fd) (ReplayFast.packedGroup 6 0x194482147c18d2a23c419e82130c4e41fc02b829921161b1440c46d98066170c2038361114e480c6e5415f8fee057a331c7fb005636dc20388a70b3e0b6c1018c83068a0f744478e831dd1057e0158903122231fc49d88fb111e17dc0af45c3880e229c3e0839f1b96021e1a282030ff600ac20388a71b6e167c63f888f05b624544af836f0c023ba42e18663000e28b404386d88f831fec6db82db080e229c2cf802b04060d145e68463076a372c7b7903c8b871fec6db82db080e229c2cf802b04061f042e14a3b80521a2c7954a3383da323c423c5e71bda22142e58a3a8ff7101c51947c1880e229c3448db70b3e080c1a28cdf18fe223a2adc8e91132211c4e743dd8406101c6db88a70d120f7491e40338d86080c20383451b6e229c3f5859f0f8200cc3dc87f503be1fec5ce8b7106de372c91e806b136a0f542ad8c81146235745164c81868a0f74577860101c63ca22adc7f50b3e001c2ad83dd0c022bba3fdc8e506c20e64720833d0f62023c43f8845002e11d46d040879b6e17f43fa84071942229c33f859f04060d145ce8b7106de372c7938ee901b648f426f8e750c36252c31d865307ba001c01c8a15010e089a1eec59f0406101c1a283dd19be223a3e0cc810ff6101c4538db70b3e080c1a283b1111e2e746e587c3207640f43e0844f07ad32063fd8407114e36dc2cf87eb11ca1b0c101834513d2289456a888f0e1634ac1ee8adb0fc60a846408ced07ad32061a2840711ca36dc3f587fb1a56080c453859f13d228943618ad5111e0f7456d8c81113e393433f86cd19110f7638e87f507b934ae41b883d1d562b6a3fdc407114e19fc47286c3113e0d1469b8e4d15aa198c1ec86c90c8a2f1c226935f0e061fec2f381bd1a5534de20388a71b6e167c101834507aa0ec46438b9d06de372c16d86011dd224445168cde87ab2394364889b0c8a0f52693c8e51a4e191442c935e9a4f239468b4bb791ca21144cf931f1086005c3ae8d270ec1273e46b88d508e6267a019c6c30406101c1a28033139e077c57f8a3d14022c1c1cf8bcd11522dc455286870d12088c4888cdf23aa1eac04584c2939f239441b8d91089a11cc5db899f054241b446a4033880e00cc1098a3280672394019847508e6005c4cf808f0bce210c19d84a310fa1c1438391070f5e273c7bb8760939f3f3c91884d10bb500ce472889f0d92376c94488db1086273c0198d27263e1d72693c8e503ca4e0c361886110be327c38287070c264e12019c7610ec622440194cef8f6241fa1eece750f820f7266fc6631cfe07d48ee4c89a06246dc7934c818fca1f84150889119be0f5a1eece5307b931fe16d917712b92fc697d8db088071eac83f420398fe19fc1cf820314c2101c1a2918f06dd080e63f8407068a080c30092268407100c1a284070d06080c071922684070d144478db70106020402d8bf11272256c0af820323b92fc61a2888f00ba101c4a5895d14670e7c671495d8e6a3dd2201c68326ea36dc041808100b6101c1a283b508c60dbc5db8bf101c618040af888f1276257410143b38a12194430e40878766101c1a2836f01b63c747d18a33192a3b64201893f145a28d4043803b007e0ecc09c8c81145214240ed865101c132063d085408d6723bc3594c7d866a23c40f68c8f097201b46fe4c77899a183a629c641152530ee4348016984f1e5c5544c1f876a2aa2601c3a915512f660888d7e97a348cc748867a969705cc5a541498f5605225d7ccb11716072c0924bab9a4e073a28fc51f0b7e17143334b738e26417a5a8c807170e070400988b1256a1ecc6264b4f9206244449d88fb09821332597c187031604ea4ebc0f90c39174e010872f0ba5178e3f985e28bd317a4283855e93ab0d7444b49bfa2162e524d1c1e51351174e3f187e70ba6161218dc3ef1c56071418d8782934301f42d992ca928f03dc06c491f81320dfa47ac7290e560262463c45d03aa4602438c8350fc5215e0228b10906720cc18b86770cf6174400b483382e62d3a12ec0a304ba47a23e1c4171e823ef23bfc45b1d191de652589191ad63e2a36ec597047a2f4430e837f0d9f140c5ca459787020e1444a93771729158e392900888ab140c3b043b9913a30ec32781210efe3d6203ac72b112d01ce03a8abb152a01cc55b8aad143e1de203aca9500e62adc3cb825314fe2ab47228a5113c2287450f8aab07722acc3618abd1b3a1b3c66b84c500de439405a8c8b072a20845fc81170d6e262403a8ab487732ab41dc86b70d922fe455e43b98772045c08a8111155a1e5c1298a5113c2287422a80b5071e222c1a687751992145c2e386310c76158c3228ab08ac7322c3418e691d9604a49344455955a29444f08a1d089a367422a889b11ba20843bb8da50a2e2c942cb863087731e5c1298395072611346ce888b11361b246d58cc880e729fc5568e45152a29444f08a1d07721b7455d8073157a36741d0914d17f2292c5ee80b519161adc3e1811107220e54446834f049e244c591893b121e23dc0ae86870ac619b23e1c89d14a2278450e8dcd155e0e2c5d78ab080e72ab472283b90dba2aec0398aab03862de46ae8111178e2ac2039caad07721b7472286c90f86044403947c3a1e6227441e8b511e72005a039cabb0d9243cc4198ab90f860e54124885700e6005a42bc89d109e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e74099821305de310496a438784263aea1c0c38114ba1e84099821307523aea1c0c89d0a5609b4099871f0f4a1e1c70e88410c4904ce02e808500be020c02d808105de4b540998a51070229d47c4838714d1151605480af0c7a150a1c3c13314a20e0453a871f0f462da474e8c3f0fd60e1c3d08a5d0a1229841018a55114a228c1fc867f0d0629940b68832870f137c3f5871f05de04cc52883b5070229d405680a904fe09241c38a5d0a1244cc530820314aa228c59588a50cfe29641fc868314ca2d2c0b691e917a10e1e05480af1f021514524863d010e29821c0c13314a20a161da805d010a017c041805b01023c5496982210f3a3aea0f3c0a901560efc09d413380ba017c0408083010a016c36c92d305de0e0453a81e702664b5465083f906fa036c05480ab07320e1c09d8a59149221b40828a611cd20a1236cc1e701b604cc05480ab0e3e1e8c43d839916d204ec0808a48870f02a4055839907861b621c0c87103ce036c099805d010a017c041805b01020bbc96a80ad015202ac1c092d30f3a1c3c13f813b1492041453088a906fa0f0c52c886d070e11645b5937490e30e641dd837d086e29621c0c71f01b602a4055813b149204045e487610eba137c3c687a51f19079e0f38a49077e21c20f3c1e714b20eec7f891d6850b11649ba41e787860e02099c3a900ba021402f808300b6020417792d5015a02a4055887101b6198c52e8a3b14ea079c969879d0e1e09fc099866314ba18ec05680ab020a298480f8a650be2223c1a5838714aa12447d68a5883cf1c7c14287a502022dec0f34a3b90e2198c52e80db0c760bbc51d810514c2407c7cf8a650d061d3c4cd8f0c947702a40558133949203345c581110265198e31e86430cc521c6177887114ea0e0c454c3f9086e475c52c487180ba021402f808300b6020496a838307f232844528a690fd63a723a7c1df11450bbe44e82ee8db304ec52442ef84da1b641778871115202a4057874f1d16145c2a1852b14b91d3e31d874f14ba016431e864314c229241e181ed19cd1d3e31d8a3b0e4e1e042958cb1242a1d3a51dc63b0e4e03342958c011f3e1d3c8bc86309367137c7c6487194b20eec4388a690ffe3a741098ebb11531e8462a8a5c90e302b452c83bb01521e7436c827f049225d4454889914f10bbe17788711d3629a2438ca5104da1cc43ce83b51ea10bbe393826d144626cc12382ef10e126ce1368a2311e71c9c3ff887091530eec3efc0ad0156116424846d987521b623e0c2e31ae51b663d1889d0f1a09b405680a91ea209fc12486d90f1a1c9c05480af106a1ea43c58f0514b91b665a3863b0db22e52370c4fb0c391b6639385310f1618bc37086348d1f0414530466394c2041452445cd914a2db46ef840b08122dcc94145c38e422fca253cb9502450f760f286f914ce48121b9c3c3191d0c0656780331579085e2c0821705fe005a166c2b907e90a861e08c20842f1cb43978175112a1f7c2bd914507e9057e0af86890d0e24520afc8a7114610543fb8914829b19445f5414980fe441c5f44087983220549494033880e0d1401987fb0426170c0438aa9183e2f341b78b0b01b605240a6817b192a3ab460c8a9315f207b432983b300b23a745ec814a800b00ac48a89b31906085c74180e3111e0014648414d8066170c0438407068a307c1b787fb1552085c7448bcd148a00ac1018db7114e167c481903d133a0f7434780e31475052601985c3010e101c1a28c1f06de1fec55482171d122f34522802b04062b7c6db88a70b3e0634481903d133a0f74331868f0e360dca043c0330b860d8413686d902924a3c04341498066170c1b092030066170c19e87fb0426101c1a2836f01b60b340a48b0b0f620534549805701d20a6457c815f0c361ec4478833d220e1aac40a8b6920fe0c3c6f68e9d1f25057e01985c3080e0d141b7814d152603a43228af8829b00cc2e1814916161ec420387fb04260d141b780db11e20cf40f683c7205628cc14b8bfd039219340a641498066170c20387fb04260d141b782a1017a0cf436c82030446086c0a4815f15260f1c8158297089a30a20afc345040600cc3fd85c30db2086c203836f054202f4111814904260b3457688f1067a09b4522802b024e03a402b8af905320924535838f022e117c0af86450f8222a40f286cb1ef50b3606d833d0c4e1ed46de87eb214222a4549867f01d22be41d986511616186493384df133644bc58842a1880e0d141b780db0db200cc2e187fb04060f648ee844d054207d418082cd20562a4c7d180e915f217340f28149094e189c6de83b30ca21fac4cd8b0b11522c4433f912f10af137c30c44a783d60794226902b067a00ac1098aed00ae0a7c14c84a708c219143e08b0b0536306417947c1849229143cd8a6b02221f04588825f04c245c48e447c1964a30220a4c26d148a00ac3c681490f621ed43d58b031616215c57645cd86de40ac54980e915f23e8c06d88f1067a09b4522802b096e1f04581884715da17343c687b10f562c2c42bcb1111e60b7c6368b328b9b084c2e648478c4e01b440c45cd8c8a1734313806d20851736478833d108e015c14c8fd90cfe1aac03688a920fe208484585cd16162da474e87211a15173639885cd10ae077a3e0c8f1067a052434a88470f821afc322886e9033) (q (ReplayFast.packedGroup 6 0x1a8c66e45a391ca15ce2b98d6110861e12085c63f015a02ac2488e3b089a116452a8a7911ca358446c40418b4629540608a4d021629d421388ed0081042e0608a4d06a229242d18a550eca18fc05480ab0cc6294436c8111027218ec4788dbd0c4e17bc08588210fd629e44518fa111811b660608a4d06a2049452480c1149a1ed44788dbd0bde20843d9863b0c82042c5308a790996347436c47b3949218fc05480ab027603a43258d1d2232298453c84cb0db3230435b8e1686a30cf41a846638182293419e87b50b46295404280830102017c02d805d1b2e0f0496982970f1e084c315cb6d0fd6189a2d1c0c1149a168c53a87b511e20304526833d010a020c040805f00b601740198a5107822e5c14b92d304261e3c5b687eb036641fc4108837165a29e22d1c8ed0b462e9421d80c1149a1ed419e8c0d2509168e0608a4d0b4629e447187b5067a2fd460b81bb096d15163d9823b06fa225461a8b94824b10bc0928a550c7e118c65a812514aa22742a28a5d0b4703045268dbf16591516040808300ba021402d805f1cf2224c448889b14f2118c2a28a510c56127c2a28a5108c61e5431f80c1149a02a405783c1024638d45968b8117ce20843b68a711c46150c2d1863b0cc61872315c0c1149a2984419863d14b2084453487b126f1151623187950c7e20cc52c820314ea2cb45f38bc10eda151453042e58c4e010440b8ba4824b0b94092862b14ba11344198a5908e229e4419887b14b118ae226883314b211c453c846d08de005c4198a591126030452680a9010a020c040805f00b602bc02e889d1cf21e5419e85431702145c5388a670d8e179c90285db100637943ec91451f9a1f4a092c2e5089a18fc0608a4d0c760494530863d0c82297452487b50bde360431590dd19690496172844d024a127e4198a58824b18ec172889301822934236846f002e0cf447886c70bce1bfc24f90dd0d4e2924091864314ba1b646fa87b50c4e049496f829686a30f1c84f42e585ca18fc44d8a79196a0d4443dc0c1149a36fc461435194ba030452683511066296428288930c7e030452680a9010a020c040805f0156016c057805d0276036c44e889b1cf229e43ca88c30a861db41c7834314a221c62108e86906718fc43643518c7e190c5248cb5018240ac52642e5818229341a8842f08b229643c382e514ba190c282478786a210bc22c8a590182293453086410a0b40ac52442e5818229341a8863b085e116452c8893029a048c815862705ca141236cc7b322351ac60b4807e86a30d44217c89b14f10d4622c8a590c7e030452680850106020402f805b00ba10bc53a835107f210844528a510fd60d0c1b682130d624b4c39d873d0c4e3e32358c891018229343ae87610f1a1ecc4d9435188b229644788350820745a4081829a86a3224c1f8845914b20d4431f80c1149a02a4055833d205612cc52483c10276294478880e91fb229821a8c89308b229642178a750182293433f82e511460cf431384b714ba0f7437c83510f62221a217c89311de109c21782e511691a8e226886c8d1f04449954211815202bc27782108c7f0e640608a4d073e0eac1d28a51149229640f6833d11e240ac1b9844d1e0e17b421e8a790a8e2f8c38245478b66341c461443d8bda23c46328475133e005c38285b316610e1e478833d118611345d890d9096607941fc8a67114a06cc1c0c7b1181d0bbe0828dc5046e45a2142c6b716b504ce1c08a508217190c3208a5d14c217bc5e386c91c522ddc6ed81bd021503061d4808101060174042805b00be030473c8797015a02a491d40f181d218fc61c40c1818229440788a59075204cc14282428267030452880f114b20ea4099824394ea10448eb4133818209b4099820b04861e8c44a8e6b0eb223ac01b424381822944099805d010a017c041805b01020bbc96a826d048503c60608a5102660174042805f0106016c04082ef25aa09b40788243a5a63e2453a82850416090a078c0c10266224c44a826d0f4603c43d08a5d070e082c735823f0eb20b9c7f5854711e2221a1c3c0c114a204cc1428c3f14ea13f41ae838184062952078c7a3018229441d48133112609b4078881114ea00cc75d8a5504260d745a98c3e81e30ea41c38e9c818304cc1aa8a55075202b405580c1087a2962060c0c1078609b41c080f114e90e061c080c105de04cc1d4834100ba021402f808300b6020496a8ebb04261a8c74e92d322621d3c387873f1942223c1fc85ff0d1e0e12351c0850106020402f805b00ba1fac45283f9070a04140808a6118324b4c3878ddf111d03c621b88ed142622ca060c0f1018229d435188ed14b11a8e099835514aa0ea49a3443d889e1242060c0c11491079e27d861681e32924177813306820174042805f0106016c04092d504da030453a86b1087a454453086a314ca17c472b83590f4629a2060c38102662e5425e82ef06c20ea41a0805d010a017c041805b01024b541368a0d015a02a44e88ebb04fe07cc1ac87a30f524b4c52e870f0c86223c0f380c1226231ec72a80f086b3224c1ac4381826609b43c687a1137e2972099c05d00be0204041808500b60e04969879d23661b6453a83810266084c02e805f0102020c042805b25a61e7475d83bb077e29646178a488db3017402f80810106021402d838125a6) (ReplayFast.packedGroup 6 0x85c0548a7511da109c5fa84b6815301040608a4d0492017402f80810106021402d808f25a6064c96a817d194a29b412f82610cc6296410b8c4103be31bc0548821107e266c4608b5f16ba1adc2b0865d02ee2992054c05d00be0204041808500b6023c9698c6f0cfe030452687ab0082097c13080a914ca35f436a88aa815723c425b888503ca1f62054c05d00be0204041808500b6023c9698ca1018229343d5863f015202ac8498a611b7a1a3c101809b14ba2924528864306d604ea0bec193042e29e41dc8a5910661134107883d02f9083e020863f23ae0fe4107886b04d60fbc44983551d0a090a1dcca7900ba017c0408083010a016c04792d3008209244738de708e239e48e18821085e235a10bc05d00be0204041808500b6023c96992d50e1e0104124863f14aa0d2c8348393111e29e49ba81110be22f1c53041938c7e017402f80810106021402d808f25a6010412483b91cf2470c410842d14b2064c52a906917ce29e422688e71b75064e2168a5900ba017c0408083010a016c04792d30c7e010412483b91cf2470c410886b0182293410b844d225a0e3c7128343084a294451f81931d45085e2168a5908ea085c53a4475884e13ca10bc05d00be0204041808500b6023c969863f008209241dc8e792386208471c826b013e028c2168a5910d611d41fc91450842229c4018a510cfe1f9410b8343206229947938d5d14c111d602e805f0102020c042805b011e4b4c0208249077239e48e188210e1a21ac1f983ef17ca22541a0835d0fd6200c6f288050fd2223c2698789206a377c30f8a60885b017402f80810106021402d808f25a618fc0208249077239e48e1882110d6359c8eb883314aa0fe422683ef17ca0d544008243848629421dcc835113a0ee452c866302fa29e21dcc041049218fc1dc8a5520d22f9c53c844d11ce2f0a1dcc0c1149a1eac19e80471d1620d4393804104be0984979914500fe35f48b8835d02d211bc0ee90d1175505f602080c1149a0984124863f015a02ac44c817d089a12445f38a5908e229520bec04123262372099c52b077104966b38a54811f18fc0608a4d015a04cc530808f14b204944088813183229d48eb8e3b08222954528823b020e2f5a092c08f14b2030452687b1008218fc05680ab02fa29e4656812482fb023c36c412591ca0c3c858899f107a4c7c092826a811f04cc53080c1149a1ec4020833d11e2303c0be842d14f2127c047907f061e422c41e847504d6081c5db449f885a29e40998a61102a441c693442d826629840608a4d0f6223c419e8c0f02fa29d402082490c7e080c3f58c1903d622941fc89e7096e294422691ce8423352c452420391e20304526833d008241fc6f688871042422c09f8b2d14a905f64088ba5117504ce2fe80c1149a1ec402082490c7e02a4055813314b20cf44788c0f02fa41a452a8d97228a29448018a4901d2190409d417d818229343d885fd02662964478833d181e29e49ba86a318b2297453a863d1cd2357406d83f91aae400c52880e9149104ce02082490c7e359c436866314aa11343c385a314f10496103875c821717b48af40af8bce172c37f40418182293409987ab02fa10b4524864d021604cc0608a4d0f020104534871f0f0a3a4c53a8a510406492c52a4041826610b4524864d023e145c3c0817d0082297409280a9015e1e6c29f84df093e1e0c1088b9914e9127e39589d68423010452e879b01822934085842d14920f1c09980850106020402f805b00ba20d496a8c4104260a0a0bec42d149204cc0208a5d024a03045268a610c7a084453491990e3e20840be868f118629e2216c13300822974092863f0182293405480ab015e190c216804114ba190c0858133024a18fc05480ab015e191409d813901b604445e38635093e18cc53c85170a661b2c231853d002e295426f832d0c3110b6530821114d210b409d851701d214f48d18a50893f2f1c3198be314f104ce371849f008229742828643149218f4530863b02651f662f380168267030452683c703da0cf464787b3174a4514783813314e91ece3538f868dc7010452e85050c862924092868f889a0304526902b14b211642278a790b462952282c04114ba0204041805d010a016c02f8e790f2a0494282868f14f2168c52a87b3089a113c3718a588f6704943478a790b4629541a586c9008229743ca80af015218fc2a1851719d60e42347c04114ba1e540608a4d010a020c040805f00b601743318a5911e21b8c2268b8114e22f8c461882120fe1ffc34792d28dc7010431f8f8d09be297405780a90a86145c09280c1149a02ac815833d11e2292402b813b05320a7406d82130782294481480e907f2298425b86450c5e1b8c30c45058102020c02e808500b6017c73c804114ba1e5405780a90c7e150c28b81250182293405587b125a608443478a610d6e1b243228a790c6a04445fc88c50272296422685048f0b194c739468f80822974092863f015202ac057879b0422150c53085170c5e19243478638808304940608a4d008229b45c2916b0a561c9c3958729133620f414390d114f22d7431c8ff714a91b663318a588d471ed42f78d5f133e36f4313833d1086005c0f28c9f00da1c12020c0410217049408546638c7e1f7a085ca590c7e042c3ef8a78821729640858a750c7e))) (q (q (ReplayFast.packedGroup 6 0x11d403f805f02c63c1c8a28a1d0ff6288202fc213045e08d402f416381fa058c0d24475826628940f288f1018228e43d1802f0e3e0cec1769263047212ec4d88f6d0799085e01780c114721c7c3d1875b0c2a184c10b85031d3a084c7c78a29021629040998a25007a11d45108b71143a498c9aa8b951b4e286469c8a1488eb00bc0608a391f1e04cc512914511e211d210bc133144a00bc1cc86dd143a0ed41db8a19042e285202fca1d14320ed402f4475818228e40178e9d04261e8c7c7871f021629040998a250986441c0f2833b24c612ec4d48a1d07322dc45104435805e030451c82038e3e1e94759410b821604cc62c8a24821704cc512802f0d5223bc23a8435116e2e941018a190182042c51c4475840628640998a2511de28d43cd82e5145110d63f58133144a00bc35486b3147a28d40178e0d07cf137c3eb420382662894477802f0d522e8c510803d0076080c50a83e7143a29cc8668a4487cf0efc0c94203840628741da8192840704cc6178a24832728d43ce8f6082670e940608a39007a00ec4568b7908b228840928a4480bf00f401c87a104f900be02f8a45005e289401e803b040500be5168133142a19040178a1900be291401e803900760eac86683e7072604dc5108a1d0682036c438413b867a1eac7d8413380be291401e803b0266080c5124133945a030451c802f143210bc514813b026628d209dc63d007200fc0c941338076017c522803d219a28840178a190266365c09d4217818228e438f87ab073e287411d8fa8826700bc50c805f148a00f401d90cd073e28846cb8a1c805f085c017879d146a1e8451480c1026628e210bc02f0f1a1e84514826d018228e402a85ef041f14ac6c6402f875200e401e827d04fe0c8c02f8a45018228e401d90cd14d60e4c1ca8a21143a0d042268459144a108410780cd078600ba107c21314422894210803900760e0c7d680db026e285202fca2d018228e401e803900761b0c51885f100be28641078a1d042e0ea421a8a290c7a1e8413e82130c12182c1c984df09de036c1a0834b146a288438f8761200211d221ac0c1086a28e223ac3830fd6334c520420f80be28641da83e680bf28b40608a39007200fc3648b29145218f402f878d0f4e3b3451a405f945a083c50e80c1147211d429886c9165228a402f8a15076e127a02fc6c911321934319805f13ee2144130931c893f18f401c803b1ee511d60608a390d922ca4514863d007200ec68a864d142a111e1db8f72841f030451c820f086b1b24594442f8f5a10b6295864f023d083e51682170d8628c42f88a290c7a083c30442178d8628c40608a390cfe1a0c52086c911c23d4c4589351180e47fc00b85ad037e1c12107c0c11472137c2778d1f1469064e3cd8ecc8183083c0608a45085a28542178217147a1c5421a844714320f1c107803d00760f9c1c98a1d0696064c51044478f2e46c221ac4350752286221ac20f042e28f438a8765073e287408e8143262646c2217ca250182291444d803d0076168c510844f115910b60608a45225211341d5803d00760e5210bc89b106e42a40dd88d68327226c2108355220645244cf40c1885e28541d580c114321e5c0c940c18756085c51a803d007e064c3ca8a290182192c3d887ff0e4241545cf8a2d143a1904216442f8eca00f401d842f086a1e543cb878f1452286451a8053088e0e54226845920562892223c399073e3f9450e4435841e00f401c803f17da30243bb8a3d146a20843ff888310fa0c8c3d88a19075209fa217c64d007a00e401f85dd0bde28a43ca842f0a8614fc5f68c090eea18f426f8a3d146a1c2c51687ff232e441c3b08a1d1d42084c1cf827d143110be3ca8039007e150c29f863d09be185c516442d876e00f401c803b007e35c451a8bed026e28f407487b10e421ffc5168d2114523c5c3ca8d2e841f23c410743b98ebe1d8c44a87250e46306407d8382828708ec1e0833d0f6241c414f8297048646fc2a2912d00ae050c5f7424387821ec411d833d053e41c4783843510262da43b187232352141c07b8056842f00f401f8d70841f289401e803b11ca2914101c4591159064e01e803b223a46c20bec39f07cd05de5a082c1088d04ee1f38a1c81832fb451e40ad8e4a1c8c4eb40a9869a4a42047c4c112f2253c27a87ed0add021616082b902de05942bc807e8107027c0e240818ebe13445b3405f933e467202ec68b1c91009e02080271e5e014202dc041004e00e459e404180ba017c0408083010a016c04792d301521e3c536879b14ba0304526804114ea02b452c833d11e21a8c6de862714f220844cd87eb03ca0842056c04114ea017402f80810106021402d808f25a602a43c78a6d0c7e02b43318a79250e049644c85a28083417402e805f0102020c042805b011e4b4c05488eb018229343cd8a5d05ca296402082490c7e0492054c04101822934124863f00ba017c0408083010a016c0c992d502fa3294536825f04c2198c52c8217015211341c78395118a0d0c08886b714a2227437b8638815303045268041049218fc02e805f0102020c042805b03264b540be8ca514da1eac130866314b20cf410b80a9071e230c1a1882114a2108405540a98082092402e805f0102020c042805b03264b540be8ca514da22740608a4d032605f43318a59067a) (ReplayFast.packedGroup 6 0x4d7400b4b31955e03a4542415d817a05fc0ae4b2794460fca592c16f07e12c8e4238742963301ac4cb43158d762322106c31504190d5e28b8c0a80e30d5c03849499292172a075c0e301d625e2327c64f1d8929e65768b1115262aa41298d388a5b14b46c34a758a1202b46904a7383be2caa538c26b10d620ec3f14a6d8e1a33124a2c4f312d514a629485e50ab924ae26983258fb2223a070c41106ea3ef406d874309be038213ac25317ba01bc45681b710f509ce1928b030776117401a8273118a230c248848f114206dc41083950722092413a825304de222c57e8741113a43b457d42738776117464589f513a60b5c46281b7006a2514282892b04e611d24d6c4bf15f909ce1dd849107420e541c886d904e60d3c305813901d9251634588a30b3a18244468390864b0eec4e98b0313ea29b435b86bd10f626b44d2832500de116c4a2898315fa322c461849100d620840ec868b097e228c57185990f423c6a536cbf9160529a648c849082ef1cbc0bb4a6592ea2bf24d1d2050bce17b44d180168ba701f419d82b90ba6487a530c249104243b252ec613139129661aa8b1894ab246423a4a519d8e32c45c587a9107e4e02526c817116d25f6035897c9493073485f4987930e11d203ac35700e929161e2919e8563026430d40d781ae0ac2520c105078a08ec2cb4a2d8a1628b2173c07926960b9c5b44a3d9252134a51dc1070ac63d9c03f4a398f5e3b820e5c1cb18bd28d65578db7158128c6391872501ed28b640987629453087420b9028944b28244fe88231401288611682a0943b41cc18b4a198b36284a50ac2d91427063c3314a0d9aa62c124ebcb0b23862c424e8c39f06d927263fa87f308e926fe4fb863293672fd45d049b191262ea411d8c1923a2387c38249898c6a16b213fcdc115e509f613e827f05a622ca47dc6690cce340c47d49798c2611d22e6c4ef16de1cfc16d88dc8153151423a4007800e02a2020c0410b99057e020815e800b001c020800492d3010463f4959808240f24a7c00700822d3a491c007008241ba2aac007008215522f1c0410bc5247600380411de11de600380410ef1139e020800709cd246602080071f91245602080071eb9025e0038041012d01de003804100ed244e003804112d110c6003843087fb01041fe443f808210fa488c041000e3242487c00700822c92481c007008226221c5c00700820e2a480c041000e4a3247ec00700823f7a049c041012523ee02092f091ef0104003935a8ef701043bd43a7800e01041d348dd80824a0a46cc0412479235e0208e7c8a9301040038548856f001c15b469180821a4245dc041202122ce00389589157001c0208c729153001c7f7487b8082001c78546a58082001c35242018082001c10048718082001c8a0486d8082001c8ab4851800e010472942d78082001c16b4847800e3fa2419c007008235aa407c04122711fee02091368fd3001c02090b8883f010420f47df8082001c89247d9800e39fa3ebc007208d1e1e003804120191e160038041101d1b8e0208fa68dc301047da46db800e3b0a36cc0071d051b560208ed88d6701040038e5c8d1f001c0208efa8cc70104774465d800e0104725464f800e240231fc00711ed18d600388fa8c27001c59c45cb800e010459145ad800e010448e45458082001c48c453f800e0104491453d800e01044894091800e010404845058082240a279c041122901ae020806a89a70104488449f8082243a23ac041190510d60208b2685c310842bf4217a61639dc55041b395e218f457241a598820692007c00f114506965848af726364d9c3a14193a20e23f4884417da20e3f62099d279162104761e1803c821711b41f940c191ce1b6c0d240898082001c1a58b2d1a06118c73087331a7e17247258091018e030c4af888f1af20f7c1678ed6807f195401f405f8042441201fc03f208900f632b81ed007a410a01fcb95020a1b8201ec5ef21ba31f401cc6c70d96005a017c1ed21fd001e0998a25000e00bc02f83a90756286408e8a14805f001c21a803f143200f401c8a350f3a09fc191802f000e042c5208133144a030451c81b30f5220d46c2402f807e28640c98a1d000e042c520802f0112285467c8094811300fc50c8a35007200f43ce827d042600bc0c98a1d000e19440998a25018228e409380550a562e2c65882e10d963c1c8868c5f070500fe003802f0ca204cc51280c114720cf447885ef1b7a266c0f28847007726c43834007818228e401f8133144a00bc0be8a1d013628641d480411452030451c803f02662894017817d143a026c50c87a10fd6042c5208089007a00e4003803b139209f413f82d30656259449682290726222c636890f1146063c452405f82fa287201fc133144a017c478802f018228e444e8645007e079436587030f6618cc31791070d5604840e48531067612dc28790d11e0e3d7c30e403f842e00fc00b4217805e030451c812b8d8e04aa01fc0c1147228a402f8133144a130c3d58a19005e191451a879b007200fc92d85dd0bda085c36f861709be14fa10bc02f0c8a030451c889d146a1e6c0858a41007a00e401f862f07523da430b867f114609f439e853e834b376c00b4163972a386a02fc0c114721e8c10b802f0e3e1d6c2818e9d04263e3c514810b148204cc51284c303ca)) (q (ReplayFast.packedGroup 6 0xdca234cafb18da27d457f81df0e9e328450a8c40870f2fac47880cb16061a8c57187950eca050c57d870d07820cf441b8be9240a176c3ed837c86632bec3c78afc82c31e843cb879d15c62bf41018afa819723c406588211182230c59686b7089a2b142108373153e05843cb833115fa216c6f7899a86e70cf41e084b286631e34210835511e22fac44f8a9f0f421e5c3ce8ae315fa2bec08e85ef13361c7c608805503ca31d43ae83310e0a1ad411a816907e105860658821165a2b142108beb118611344788387153e05841b981e515120f0c25a438787820e1a1b9c0cb1042230c23488c10d6e1f14478837315c617bc0b081e505250586533899b02c10e3666b8afc86e7190c0258f4b10f5032e3e288f117d601041b0848713ea26b41c685db06e62a2452283d1019617742f78ae300ae190c0f08a9f00963e042a185170b361fac4d18cfb03a21bec37691df0271166e45188a50b36063c45d862d85b218b2065cbeb008226b42ed8373148a0d541e88a8911e2121c44292050fd6228c45280cb15f6365c3d187ff153e058657e8cd715fd032e0c7836113ea337c10982d91176106c75f896d1112222c3898711126a184c0b081151e62032a66fc18f13ea2db43a38afd0b361ea43d588bb15c62a7c316c2d51c5d176e1fc8f07114a17b43f59204871b0e3419e85db00b20cd419d8beb008223c42f385ed002e3c1c03f81e50c5a29140b2846f17c10e3619a80390bb62b8c19e8a9f06462fac02089ad0f8a23c424389f518262a243218e2f00962fbc124824f04a6247457e838d113a04e484390ed03a2061457d870503b6087c33f893f1146334e3fb849e8bb70cf454f8335067626b447885ef0072192c25f870715fa07ac0f28cd700fe005c57f85750a4e176a4d6cc51067a2a7c3d087970f3a2b8c57e8f0d15f51f1623588c3118a208435b87c518a20cf454f87a10f2e26b45714c518f1a23c44428da31b0a3c1c57183730f42015c0f08a9e8f8b2fac23588c5036e230c41081a7008234fc730839511162b141248c510f8a005c23682bf1bb1314646286b7118620844fa8aff17022bf444e84bf21da2b8c57d81df0e9e310475f8ca1142b31ec50a47c597d611ac46286b70bce304c54480a3036e01047308ac508420e54461882111e21f1457e8253153e0cf44f389a3139f07ac6f247c58e4e045c1ca889d0f89254e4278afc90ab21540ed484f913223a44a98c51109e273a65ac89911d22fa44a98c51109f213c00b4beba3f62c02522cac517d60d2c3994041996a327c0208aef074a2b541d58a89020a45a42198a4497972f2c1584c6586f6186a01fc1ed0ca61ecc6738f0713ce00fc02c4041993e0e641d283ab07522b545448a9f023a31940f68ae320560cf44f382431e0e2bec2f6843d0f362c0c54f833d11e2334c5628c9f06c20e644fa83871b7a22144418ae30f561fac4e1804115f90e1e410838699bb0e9456a4cd399a60eac5444cd3993e32d41d28ad503da10844f34cb587522a7a656c70d014a2452651c67f0b69327e1cf8ab2992300cc5624c89867a323a1f4c23b10ee0fa2641cb031903239427a423f86c2319c11f8ad5067a23c467d89a91bda005a05bc0b7069a0e3a4abc1f5055109be0c588ba81770fec1a283b1038e113c6008c8706de359c5bc8cff091a005413780bb0252046c1948957126531fe38c863498df1a2c6378c67156531ce2ce860898df1a2c5e78ac506aa121c6378b03202a228c3728afb0fd6167457f86090e422e7c4468a9f144e2bf49b2921898df1a2c45e889b06aa228c3fb87f312e209e457f4c658c7a1904571811d15111cde2748737000e223a62fcc59160125c657d86c316151bd6282895912e2228c20e40ed8c1a4a04076435b86b61bd261ccaf718ce2b4a61ac99b21d930be97b82c491730f0445c422f845e1e9c8604c1f867a12cc5d0907f037e266a60bcb951a45302e44c90ec94eb138c39f45738caa29d227ac89b0ae50006005800109e930262ce895896eb2dd43ec4c07980e1a1c34189f1093d301e4fa8aef0d16127a600c45710aa123a0d6c48d035a124a4b4caef0d1a1a2c4fa888f12d222925fad03f0a8907862f385ed11e226e47838ba1037e07ac5fe81e0926316b41a7893102352fce12988ac97df0efc7524beb95122b141d58463069628c67ce891c917308ec890875f172a13f402b8ffc90ef28c48d443ad84da44ec5f587eb160a08841d6867f17de2c3c45c8af311d622dc1fc8fbd10ed22e645c83f91f7a0dd43a180db19452fbe2cf83ad044219fc4fe84110ff20db47de8375068e0d243a180db031a23f426f84d315e6186431a84e30c8e2b9a5f5c67f160a2fac11083ad1f7a2d5a5f5cb0507f210445878b571dce35425f4c893139d2f661a18fa497a302444b54bcd8f5e142432885ef1792157c11c8054979319448838ede976f04045188b6897570f1c6f84ba38bde410c468c8d11ae52e7619e9002973341a41258088972f1e3c3ea8cf516d92e1647887b1067a4b8483f4b7b954634145524b77a4a24b125b8c5f908692d762088c67114a2d2c34489c8969f4b446a44b4b94963e6c2a24b47957203a45474b3d8e561ca407b9344967302ec1c846c7857e433a134c0170bce1b1c609426784ce09a46b7831d1c7125f601680290c1d13d64be84f49667) (ReplayFast.packedGroup 6 0x365457d89f515fe06243a78ca114323832199caef047e32c20f3c1e705610b460c6859f05b6198a11fc6c9160601046158ad4819721fc3758880811747ec55940418082022c55989f511e2032c3f5885906622c04168867f06661c143e981e5047e379460c899b15fe2bec6a888a50e822bf44858d11225e284c1b190068667010435b8333160621144cf4333984a0102198c85910b623c440b8c0d174a1abc0f584b70e0a0c7c0e685d9002d0b4663480ca847f032c02081eb03ca30644cd833081970b4433f823f1602032c57186270bde23c40458ab300662b141b48333220e0cec21188a3110e1ebc2e981de86d3032c57185ef008220845ad8657214a1adc4608b0286672bbc54f83b50bde2a2402a836918d61904308888d09be332c325855f04421ebc57d42d1847e2c040458ab300662b140658ae30bde23c402088210c964ac4641423f81162acc0658ae30c4e2a7c2f788f1047e22dc61b83f9084e2a245e08ac51f322bba11fc0cb15c6189c54f85ef11e235cc19d88870f1a1ebc3d48afb15fa1c3492480408197022c55980cb15f61e6c11f8b01092e2bf438682d1153e088419986a916de2bba199c08b1566032c57d82d1153e088411f8b0108e623c445b83f9084e338c56242d1819608fc580847315f623c40458ab3066622dc1fc8427158a10f41a2902b06de036c1688368887b032c11f8b0111e22bec19988b7084e47d419e8041063e11c421c8495087a0734242433381162acc33f86a906662bbc8ac8a8888e30104065823f160211cc57d88f101162acc0f2849914ce22dc2388afe892f022c559839f008220d457f80cb047e2c0457d88f101162acc23888b723ea0fe421385ed158a457c74b8a9e88e31e6c4fa867f0d5235cc57782c90c7a13bc7cb8c93040110e64788b3b23e908fe57d879b0082208411f8b03118211c457e8835087111c646181b90f361c343cc80a510f508fe020883d106e2bf411f8afe819723c4020808b1566032c3c687a10f2a2a7c57e833d0276266c4438b01027e3242065c0cb18bd0e0619e838087d739847ce81150869032e0658aff11e20104410808b1566121c4fa823f15fa20f43d184c31606069c0f288c10d6e00cc6548ac5027e1c1438388870cfe0cf419d88a3114e2a7c88387f308322bbc24f893f03b603c4238430586861cca11fc715008220840458ab300662b145e9876f0a36320c46088c301cb06e4182887a81971cc447880411042022c559848713ea1ee469288370e42299c5808b0303ca230435b8033158a11bc09f87050cfe229c1fc8419082e1bd425b83eb0b1e218419d823f0eb901060458ab30196125c58084ab00822e140728aff0ffe1c840198ac507d62f943f08a23010a0fc41ae8b1f0ec111a62f787af10f90396072846915fa032c2558041170a2a7c24b8b0111e2022c5598033158a095458188db21624afc3768cfa88d3032c2558041170a125c58088f101162acc3d184c310fa21fc2f6833b00fe00cc5628165164e3a72072c4971602032c47884ab008230640f584b710e60cd43f5849d1145010624b8b0115f6156c0728ae3008210e62348afe8083022c55984971602032c57d855b01ca00cc56284ab008223c421c8be50ada0afc15c85e70bda268c00b807f06460cf443c8165153e0fc4110827b041a224c1298a648adb2f941f58afb10fa220c191833d153e1edc110827b0e4e09243f0808507e2224c1ae84d70f1510e60458ab30196125c580855b01ca2b8c2558fbb11e227d43f58de5114a228c0f584b7067a2a7c11089ef1d62284a072c55b0956125c580804111e2032c0458ab313ea17bc6de8a9f044200cc8ae8ac515fe15b458182fb13de3eec2ba80e5096e0c8c13d84390fd63efc3a08e951146222c6e48a12887321f43d4825315f9039624b8b010082022c55989f503da0794544801701ca16dc21c457591e20cd467d89cf240915b647888db245a42c22adc79b0f3a2b8c6de8a9e8957125c580808b156612ac2f69145192112ae1fc84ab0fd6125c2d344ab87f2125c58088f1110612ac19a88a7093b19fc01c8704892f125c62c8afa892f032c24b88f10ab615b424e86ed10e612da2b6c55b11e2032c0458ab311a222dc3f58801181a2bfc0f5870f096e0cf45ab8a9e8ab723c40458ab307f2109c5d28ac50bda205c441833d1f2a2a7a24bc8f1092e2e9435685ed102e1c142558882892f23c424b849d181a21cc6e1449d8bda23c486991f510f2051a24bc8f111a222dc3e98c0c88e7022c64f4085857e0ae404280170aea43d435843098d7a0c22238c64d151110e65fa847486ef1f2c3e6871b0b2617044c3856c8197022c559839f01950cce47786af1ae61ab421c83328197032c581844d01162acc46183431a7e375448e41bb88da0dda065c8e91a2d022e4788beb0082032c58181bb153e022c57e879704a611c436488db251220845e98afe88e311342388be71589022e0dd88f101962c0c5f5855b107a22640458cb5070e11cc19a899f2162127424b84a306fa1c14312867f21da003a239c0cb1606022c1c3855b15fe20f44788beb18a222143d487a315c62bec234c70f08d10e1e47885e70bda005c7838ddb08e60cd490b41bb81962c0c4a988f101962c0c3518ae3067a2fac3b2879502862bec3868469106e0e1c2ed85e70376)))) (q (q (ReplayFast.packedGroup 6 0x19642c2458d8cb21632002c67b000919de33b8004918f49c4002417582ea00120b5c16b00091a7634e80048d431a8400246738ce600120b3c167000905b60b6800482e705cc00246c58d8a001235fc6bf00091a6e34d80048d331a6400246978d2e001234ac695000916062c080048da31b4400245838b0600122bdc57b00091756014894e8b571a0c62745478b56151a049cbad0125110e0068442834b1cc40d2443f878a1752001c003087d0c161cf8304915f0f0460f44e7a082139a439c8f114650ebe1d788c690c319047b8429191d60a4242ec2f12229212e7168e0a829319440a44849913a2f7a422c7b126690e8e3d08bee81170efc04540b1874602c2075c02901d5023e2ce808e8aff1e847c040838afe020a2a7c85d0a9d20de2d589a0905b00ac488481f91de311240bc02d11f9203601588dc901701f4982403f878600fa296c72d0a5914a63d485288fb71c7c6d947d38e523a62170c35505c11a8e47386a284bb027c12e44cb8c8e132a036c06d1b691e963d28dfe85cb23bc17247cd8e4e2122314c3c10c511f2e393884a87d30f141f447c5907a302a3bec2db12b9170e40585c28ea714dc82541798e4a05e23a8c72b1ab51bee44e8d7c8deb303440f40458ba60112376c71f26a919f62688b628ceb19d400246798cf200122b9c67d000914262b985090caa37e460c41a983f606a2375c9f7167d169e4fb85a68d87185c26f912e8d7b0a641e380568d6308b493b46678cce19b40da90c28d5b15bc33646a981320ac4416861c8bb72b344578b088bb3223c16f8b490bf2184c7f645d391ca20dc68b409796fa025a2dacd510f962a945838b57157116ce1ae8b24810b1f8c04287e08b4f03d406c459b8a7e27022c7c8e50e09136632086090c16039c47e42d19122161c31c84d90efa14d2139c2d104e515d6361800483973d640e591c88adb225459e420984124cfa0c1c18317d915ae4fb91bc8acb06ec6f7455b841a46541f940258b660092255c7e1163e15e46fc807e8897068c225435b8e5e0d6a24ec56b0aca25e224ccd2903890ec61d88cae892f0ce417944958e5e2ffa239c59d11ad11c605f8b3888ab245c2a28f23060e0e52004cbdd06960224004865c887b158c3a891d8886f22247fa438d82222de21b4c72308a90d9646f880c86670d2431a42d1a0a2267a147cceb1a9909ce47190511132301464d4241913a1c9c22681bb1852212211fd11313ed06c6210835507060dfc1e0824083131fd414741618fea3cfa060c89b11ce03044cf8845209d0306473889b20a603020a9c8ed086e26ca05dc355144d02c60ea8117026901060ef8d3a80371b64447834911fa1d4c30640118bde192c0f74005800a2acc5f5804115aa00442fe83a5000a2acc00d80b108b2274c05d841317ba2fe445e89f504e631bc23a849f1776259435e808d02a502ee24788a5091a229c3ea8c070fad02c60208ad5074a004400d89f523f62c044e98c8318de2b14200844f06962de477e83d9180211d406191cc803700440208ad50c7618f457185ef23f62c0400d8b03190623949af91671589006e008863d15c6010456a864115120e9411f845911862fe441084bf15fa01bc48e8035036e12445f988ad06462a7c12483c5213d00160208ad501762b14002905d160100160208ad508220d0c1d280110bfa319c452868d0d1602c4670860105b600144b4401180822b544fa816103122acc0088b01082240a41a18c67114a0b441b7401183122acc577816100362c0c0208ad50d52409c47083f901762b140088cd08313006c0c48c83158906260b091fb1602010456a89f508022f3c227833282c3010466e40ff8c8a0a6a045c6431861006e0208ad500362c0482e8ac50176022a00dc04115aa116400d8ae315de27d407f890115660d941b488a30fd606243cd879502c22bec74e8afc8313010456a8aef074a03fc88381b108b202d44fa89011566230c410835506ca0da445187eb08260fe41c681891fb2441c083807f1c4a17b404c8579163e16d21c6c7eb008227d439883b5020e158c03f8b9f0b1e3e3c54f838d12b10ed61c1837f047647ca1b4c04115aa104c577910713ea284c2c7807f020e3f620b0c79b02c22bec11d8a9e86cb010456a8459074a27d4453833393560d920d8c04115aa11641d289f5158a06c41a584011dfa0d9207fc04115aa03fc2008333158903fe07f82c900822b5422c83a513ea0d9605a8cd50cc50cce07f82c900822b5445e801b15c62bbc4fa83f90822284c559835506662bec3cd8189100a0ae471587e30e1631b207fc04115aa22f400d8ae315de06c445383f908222acc1aa833315f61e6c0c480ff057238aa199c35500f201f460c823d22862f5c2b18b9e8363010456a8bcf158903fe402807d05724bcc3f288950e5a16140518365114d006e577823f00822b544fa833315fa0e9407f8b0103622c0c9b289011932230c5598aff10420da433f86a7220e229c5e7880507f22b141aa82b925e607143f2872d00350da6020823f01fe2c042f7865115aa079c38081d1091e100456281911c4906c611f80ff160217bc32888e520b212c4383867f06d221144218837036206fc98f8c1b0e9d0da611f88e50e0e19fc0208ad511b606fc45381ef080210445628ab306aa041478791271105062657d804115aa) (q (ReplayFast.packedGroup 6 0x2bec0b98a66970b2abc3218a7e96f32e0c58a4b718c3e3ccc0024b659e6642343f34b638d7e2d4a5acc8210fb92d4e79a8674852319141484b3b83ee20323f8c7f1167501d644e807496831e3c5854b3f800a3a4433b4b3d91ea29422e8c88d0cd916264e08589014217446a14b3b843e1d0259ccbcb00fd2c9e702902307052c9656f83bb155126760f686530f6521062f88e3e8dd714ac325889d10821ea42f786fb260e389c2ae86eb00a922d6282899c832b22c445a82f10cea19dc5ac81948323179c010835d1c4a2d941608191084a17447e68704960700847128b6500f61612580c7b12685128e0f584a324810a5e34b89ad1e0e0cec40283dd09750a5614a82970f6a015a48fcb9522a6026244ac8950e5e1cb448f4aff8af61f9a57ec2a707bd2bee0b6890d1c4a05d2486c5830e5a1f82439c7f904461d022c3c72b12190d7e3d5833d20564384439899b0b0e1b2c1af4673857248fc0dd867325491c5e6d28aef0e2e18d2577cda50ee21dbc12c890e8eef3694487877691d3193475a88e895c7193447449bf8c9a00e44e5889d137d1f9693e80170d8a19d2241c5810cf629ea213ceb50e4e12543f085810b0615ec0dd8017228a16ca1cfc6b70ce902a672080a907f20e649928c8916350b8e712820511221cb44df42058fc24bcc2bd807e8153390458d8ae3040a208487080a9264a19241028e41073e010455e87ab21ca1ed458d833d084e2084571839903da481464787b30bce120c03f82e30fca3ccc73786950b0a1cb45a048e980722e4a213ce410f624c940548ae3102a390445480f9040a20841cf8b1b067a21fc4768abb114e19fc790420596360e7c0208abd1186113447440a99c824c9458d8399067a323c102839f13c2010455e9325163623a447881ed089a109c55d88a51aba229c33f859f0d1a261c0dd90b7155623146bc83d71dfa230c5ee81b5060602a2571d3251c822c6c1cc87eb067a10ec1cf8abb1b12323a56ac73f0e8e1c4c16c880c958b227408f80430c6510ee19e8c0d11da10ea559c5810ce910ee21d8baa953f1c7c6164a8980fe05b433b4a7b935a29962c086d10ce9108e21184250535272e3268780887315ec33a442791e22e9421d8427181a35042f691fd1bfa272c21c435f913a0d7a52bc16d0009291634a8ee294730d8472042af83760fc20bcc099051205e4157829a932b18d44ca4a338d3219d250cc67f19661a6250ac1750ced281e22d887a93eb417c15b49cf80fa01e432c479f8f3e34c24e0c729140d26ce29a838906d2187411e8a56935b1a5c34d807e935707944cd438191e20e024d0c6970d3642cc4788ded110e06ec0a349878bce1b44382496d82e61b1433b496982da1406280817492bb33ec00b49538bde344a4a7c7b111e20cf40f28c0f135119e678385ed1825059e0b386788f7b135c78c42a587b20f5c0ac81570f7a0a9423a88c90d72151221ec7b1087924d60f587028d7b1c7c3d18b530eb5169644e8fea89f315cc33b85a509f117661ae801725fe4bdc2ec4283867a1af41414917910219f43ad49118f62221c7f9887f063e0c641f983ef02da225462e884491b30ce49a548a98e4a358a40ac7230a061d6a3d3c71f0f4e4a5221ec23b173e10f43b1473b86fe0df40678208847f18cc7ee823e8bb305d41fb4497926a199a23fc36901310ff6379807087b7158433a4209947e0c5c1044365813e082404143539066230a174c8ed1ce10b2e36286d1002d0a8e39d8da51151074e395924a835f0f5c1ef83fd02b2172a0d6ce511521016e41e8d168083016c44c85a31556174c0608aad23222aec58d90b7089e010461487c4811b0e3c12b8cf50bb1016e2e98ab700b62ad43c785751572023455781ad1576077c451867f0d062ac470986511f2106b62ba80c1155a016c0d688df15722adc55a878f13c206bc44685f115620d946308aab07f200542278a1f1ace095c1eb848d0fb20a8c4b38328835f2adc55c8b8311be06bc27a8aaa835f0f4485b41ad81822c6a046c0c11636016c55a8c81011a2adc55c878f058e2aac2ba8ab701822ab44f090b71ace2e0c16f8b70811b030458d80c100b62ad40468aad155615d455c89e1035a0fe40d785f1204e2ac20d7cab91d522ada0d6c45102b20f6c1ec848d091e0b2c153888d06a6074c0d7849d0cdd023655c8c3d1575016e55b80c1155a27842ba87310ba62ae46408aab05d22aec58d81c308fe2ac43578aaf0f2a229c34386891a761fd446c849f12f625944c9808d14fe190c16385df09ee005402581ad00b5005638a801523710b1e38a8825171d02364b2893f01822ab4093881514f6076404681ad865206b211cc7b1067208cc43f82c70472125a163c319058d20560608a1f15591abe2848bcd1792205451c447f81822aec0e18d5d0ae90ba64728aab01822ab44088d091e022e3481784410d5e0ba41768a1f152a1ec423f88450ec61c8c28648fd8826127a474d32520563902471cbfd186910b63d4842c8adb1c7c2b648dd83d21a6c38047938d2a19d2255c72d0955110e3c98442834b1ee40d24003868e000a333c88d0ccd22be3d588ae91b7222c6e448d18be24da242ed28f22c91f4e03c885c810b125404247cd913a1f4a35ac89d0f9919ee03c8fd68cb3196435a401d8cb2007200fc659003d162632c85888b0b) (ReplayFast.packedGroup 6 0x68e55e8af9109a2104549419585220d7c00987ab05ca02a4400889d04e623b40ca8af913e22ac432d8af115ea2a1c6878ae106862b0c387879b1a2232547ce8e6120d20444124828304261d0c359874111921fac0d186b722be1bc4319419580260d7c0548273032a2c2c5458ab520ba2b1c231801305ca07e63d5898b17cd06561af801305ca2004476826d03f206521afc01308760f1c1af41f9a22207e24ddc1bb096d262e1ce8249131507e62f881f9137627fc6628aae93ff17c43cd84ef1a1a324c5be8609177e1a142e649bb977e2ae20fcc70f03f1262e10982829003004c47688351002100a497c6510abd23d66f180128cf7092c4bc46738e4219cc2c0867a91c316b43ec887a91bf118c0048b2c9197086c66d481d91ea37a2403cf49151d1cf633f86768d230b2c327cab30cee05cc00b454f960e2ba45a388ca86af2b1c5618c7b15810bb633a867707da49120e5c53103950b461ae89ba854f16b42e58635093e1a045a2428f94fe2a544ff8aae842b41a43278e61022a02220fccb471d7a2ba20e3c18f0d21068e3f5873d1cb222da0acc4631239055e44583430e7e3a3c55841419da6186a01bcc5900270a3c01b8d091e02068c40888df002618ec8fd905d1ae60d5c6ac82ed12a61b247a98d1705a2153c5b441298f2a2b82009c98b23f600dc0208b1b051e15d4148812915a62b642f888e1042a207455f83f9068a223c5c18fbd15b6084c0094129825200dc2ba85f1051e238440e83f9042a47ec85b804116363fe444787c106da0dbc0fc821301c605040ab8013900e004c68d8caa82af47ec01b8041163630cc14788e1103a0fe42ba8215216e323499d815882830a3c01b88e1103a0fe48fd8215216e010458d836d03f230cc2ba87b9191a113c0ac4129851e00dc470881d07f215d410a91fb216e262c0208b1b052227c45798ac3143e40a41b7844f153a084c5a883d707b2050423881c715ea0a9c0ab812902b10bde49785cb02362f620acc3d902b20f5c247848d03b20bdc49e89210c2639d447546cd8b5a0b7c63f888e8baf088c2068ce086af00dc36691ec851f00dc2e9898b23f600dc02088e10aea0a446a8889b0d923d4c68b844d1042175c85b8b6b15e22bcc3c78357051d175e01b8f53089a238468b86c9113647ec02084770bae0a3a4c5d191006d1cee1aa83cf0e751ab67d5922110160c2a0aec5f10c1213a43058b7d09e2223c1a58a331272262c0ae86ac94db09dc40b4a619266046a3e3c8350f8d293640688d714ed110e2218219197128ce4468f09000d12be44e84ae94172b4c80c8c14920b1bb41acc359144d1f1e44e90ec86cf1f1c688870f1f2e1b644478349102e18341b391d2883f107c279918c8fe31c3c3f847fb8ff624123e3cc930f8d00ae0168029005642044f0411982321512475c34507f63de464348cd89d613845f448b19926344475686d908e91f9e11085f10e1e395c1a383491a221d0c3e088168f8f344423a47c18be21a147d947bd8fd630343a0873f02f61e123b4c78f1eb51d760738b188883177c78d42ad89de355201bc291006e47ec3ae84bf055a1da457c8b11157a29b458542ada3f62004475905d0e422e1c45882ad08821f9c6b947698eba12fc8fd82910ed22b4c56b8ad914da2ab23b6c03923b51da625f803723f602a43dc829120ba21d485b81ff0fba2f74525806f25320e3c2d682570eda1da43b38b7519391d7601b8801106a1c9c3f182ad91d60ab43e08df283ff292c0d7c73310e100de148905d006e12fc6008037097e417414881af15a62b6c55f8bff15b106be3de8c0b102200dc25f905d052247ec43a8c0f035e1c2c3d887dd0eba424473690ca835f21d40d7888b14961f745ee9299071e1ccc8488a25001207fc2d6929f022a1c6c31a47bd806e12fc82e82911aa206ba25fc8eb032b1a6435f8194835f21d446687dd0be22c848484037a0ba21d414887bd006e2b7c57c8b15159e17c499e8b0b1e2a47ec5dd403791d606bc4088036895f1f74530838e835f1ef414891fb216e02a444e87650fba384469f873310421adc43884bf035e2b4c56b8abf1d6e2ab20d7c3a50eca1f747088bdd1496282c44592990e6612bc438870f0f8e2bc45638ae5062606ba505c3a5141617c4447834b15962b0456389e5217a20ac27783131972172c9408cf5093d282e57a8ac310560d2c2d6888f16ea199457e47bd913a23ac8fd86990d7e28cc33b8a4d0f7a282c7ac4a4d88822932608d0e91569303e46688c30be233148654a0ba6ae18e23f3c2ed14161f9c95a858494db17c45364c0ba3f602a201bc7a30e3e00dc5dc4c078d0203aa602caf50e1e2bc2600caf9162a2c445678bff8be242125fac33317052fae35f862e949f1244527848e97d327d423a47ad8a564c1c01c8b288c6f1c4407543198a56192c59487510f5a1b2c01c878123924c1c1ae80d3063218dc1fb4b1d911e2c745b74bdf972a289a5e6c3a51acd05ae0b5867689e317c42788f4c9793222c1a1834d1d7e17322cdc59b10612eee7368abc97571a149bf4a338d7e28ca5cfc4e106652e4e0dc887a94eb001c2d646f38de6033c7e240dd81ba045409a4333868e0cca194ccff0651159e0ac9200899f159c26747538ea629d20e9c89d1eb218cc29881d313ed2e3e39685790fc12e362bd800515f7))) (q (q (ReplayFast.packedGroup 6 0x7b42db814b19f6466a08fc01315ee27c432d854915a5044e00980370226047c05481d30c7a10b41ce8aeb15ca27b454d82918f3a08847cb8fbb131a27bc7a38475102e2c8a0e9c11f0152044c01b81270c9a10b41ce8217052200cc0e98ac707c210da0e9c11f015200dc2168113073a085c148803303a621345768aa904423a545b78eb911423ef20e9c42d0c9a227409383e10d7e2fac21d81d30a2e044456090b71a8a4a642ee8c128523004c5848aeb26ce3e5c148439d913a20d43d587cb0b0e26fa148c013154e48e44ed8e9516de3ae44e68fbd0b3e0b7407541558a922b5a08fc03702aa004c55d8abd13c200dc0938555113a193435f843b03a604440548e611555044e00980370522044c31d863d113a10b45758ae5241e077c3878b5715361eac08f8043212610ea089c291015200dc093864d0226077c1ce89f91b6e2b1c2aa8436873b00dc14880a90226193444e8127073a1eac08f804308760f866198554873b0e741f041138026193444e8b132636044c3d5811f00862efc21dc6bf0c65044e0098b09140a19348338aa702261f9c56684378d7e074a1f0c1df042e4ba497a90d4873b077c45284110e9e19fc0178adb1f122a620aac63d085a2aba01bc013006e0494020815506ef2bdc1b3c033158505562ba85f1024a174c0208241015242dc1b38a8b02aa2a3a1b3c5f11ffe4d321afce5715950d063418ed48483004c98d8e4f1599087e1a18277111e1b9480285f312f100de00980a9043e00dc4f88af115f22a1c57b8343038e3154570879b006615247dd8dd315862b4c32d8a9d199a27bc7f08d39139a19ea0e3c01315ee077c5788c0516ae2a749968db708222b0c32d8ad2806f004c10f80a9006e1c9c41a8c552222071c5848a8b230a03a469e8ff915ae101c563824125e639a471c89ad0d7e0a3e33a85831429071e01b8c55222220d4393821f113a071c1478a9313b200cc2aa854915022a0c21389d50a2a160c4e0428f8e4e227407480a918663eec4c69005112e0d046658437111e17d436c878508ea1a2c30841c78026315441a889d15224d9c0748f49154e1eac3e585871d161bec01c88d10c2245c4463873c806f004c10f803713f22c245838b0b1516077c6db88a52126105c20c874f0dca0e7481f830509e611d4419895f1182255c1bb4037843e22740e381df006e18ec888852b21262faa01bc0a9038e077c61988a5082e10643a790930d161afc23a8b29006e153c542879b06cd071e0098a0516264c6c548834301d2223c2f886bf16522bac3cd8c931a2218840e392bc843f004c054889d15762ad455e8ab114fe19041488727106a3154557879b1386087c3d586fb12ea09244ea90691555087e55784ef0f3629fc32089e10eca2a54147857f1aaa145c2dc8991132640844bf82490a4234e42f9821f2502127a148c0131576077c1489093155e0cc635f8b2885f300dc23a429180262ad455d81df198631ea107c425137500de07490050db2183446d80368347240455f414780262b5c5398b08827705cc4b68fcb135900de4478861068e0d2440b4013806e004a053c6bd189a2ee2009d1fb00262f040098de3014e12fa089c70f1f2e22c472740a78226029c00980c11615044e053811300260d0c09d8af5162a17c442791d482770d0c6b4829115f1044e0208abc814f04ec0538aa1154a2a540aa8a9c814f02a40538ab5160e4614578811320ba2b1a08cc1bb002e079425a411393f209545828113028e2b9431e8b6b0e3a1c6c23181a30f823a242758bfb20d239842698475049e046431a41478cae083a089c9f90026121c0008a8a814f41740a380a9216e029c57a8ab9159617c4089863b241e083c8ea4113844217c43ce8f971c9e13c4744863706e1029e85b8013028e07b4054813b022635a45618255014e2bca112c88f04421c3c3f8874319c60dc42768405147a0892107c01303da23bc01785ef0f522e8c6b983311dc9029e110864d085a0dc47308059014d051e107905d028d083e57a88071571051e85b813b00aa35a45438255028e2bcc2f787a9041d044e55883e1155500061a280e90c8217c463586850d0239d43068e8906e21b54416893f1eae000408981db01e1051e3ce813b1c8244443f8802b028e2ac455785f1192613bc0258e370eba18320a3c79d0fe21c3c009848704421f9c17c874315c232542768146862b33ec01c42f98f3a1fc43878013090e227c3f382210e862b843a08d391c5e13b427182f906561dec199896685d3086413d42e58eb62f143b141c189362b2a0d1c5f11a1a39d430686091d12301a0cac8291181055e6a88a0c82a71c543cb8b830bf217dc79b876f23760b1c31f890f0d1e0c520a3c4f3009625ac7aa413b8522054c0ab801311da1ec40e0881119de04ec0a3415382a6004a0abc013032a2f040ab4195802607b421d83c70c9a207c7c391f482af004c1728195052223b447a81571aa22af45858af9109a2a4c99881a31c7e0edc07486990bea1ef44e288b68523030400942738be247520abc19500260b9447a93311aa2444425f8bb3052217c4139888f0fd6055c8c24291815222f432d8af51a1e2bcc5438ac3216e39d41c78bfb07d509ce00985f1111e461485b82e90cfe286430484ef1661051e009833d11da0cc47f9904d063e17b45d2814723e9) (ReplayFast.packedGroup 6 0x1fac0ef87ed0fee1c9c23a89b710620bd439990b7040a1a84327424781e62a5455e81af00262aec55a88a507f21e74451867f13c21d9400d85fd11e209cc385888b19861c3c69f8733106a21c42318aab084e4bcc4b68de514f6005c0f58cfa835f004c55a8abb0eca1fac0ef87ed106a109c55590b701f3118c69f81ae81e7004c55a8a950f3a2af44f08abb0eca006c0798aad1b3a01cc6ca8a4b113a04ac5ee80b5085a2b8c55782f510e215143878c6d08e903ce0098ab5152a1e7455e89e11576006c2fe848701e6228c452867f0d0e1a240178aaf0c8a09fc16482d914b61fc469982d5048e1d1c5558ab9049238bc1ad84df106a1f3453f80f90c3109fe13f88ba81e7004c55a8a95157a2aec00d81df0ff21fdc07988a7002620d43f5848713c22aec2fe88f1038e2abc44e812b051e102c0c3818b1556022c4748a7e851f203c13fc201173103ce00987eb090e2a544f08abb0bfa19fc4508689005e134c5578929113a04ac1008a7f01e62e6447490648403190c025820084e7063c3a08ebf05b2198a017c7a90ca200bc9338055133614a46c2821f866a005a100c49f09a624fc494906b1669071e2f787a910f9055e074855482271a0c198403798aa077a013c8f10c4e1fac84988a30d7e19fc8ed401b806e006c5588af104fe009c00989f115622bdc579878f00662b0c47b8af5014a3eec17b809382f615f420c8de50d7e229c57d873c80a301ac23a89970c26177c27185190a75009e57c85d3038d006e013801b0aea174c01b918504e5009e00d80270aea1a0c2e9874e804f004c00d857511ca174c0208b1309ea3adc566401b802600dc013801b13f22c245858b0500a24cc4572863d00662b1c0498a8b0aaa193435f8549241a40fc56b891d11e207b4609835f089a1c0c2f681570d3626b48a28de505720cec7e382f28127004c584933115ca18f40198ac7131a2c144fc80e911a21afc075811318d6024c33f8d5103e719dc0f8c16d1bca2bea089c01301d20edc58489f9111a4dec665841708ea1b640f881f3194a2c1c4ac88a30cfe0a3a075c68b09d6351a049c3b70c7a263448d8c6b1c7e223c270834706920ccc30984d3082e024c4524051804e006c5858013161227e40288641151600cc563854915ae23c45ad81ed0d7e00e46ae83f919f501460098b0913f2014409385550d7e2d6c0aa405180262c244c689f9151603a4734804d0cfe26b4451874f0c220b243dc8c08809b1afc32585ef23b61c0433b88f123cd006e01b802700a24cc4089804d0e1a4cc45d980eb003618f4576898d1f764cc45d982f881d702a47cb404d93fa2b9c31e84ef009a222438987111d7a270c7dd80ea8227004c9988a0515d64d9c587870d009b18f465c82210436088c58e888d12461b6403489071322080471b818f1ff20132028c027006e014410f81130f1e1e7458889fd05c5044e01b802700a2087c089829116221c341a84377904248121a8ca091f2e42ec7dd898d08ea1b646624291822600dc5d98fbb131a0a4417182f98e1a029417bd03f12290b8e32b85ef15461ed402987490abe148c6248549005e2b6210fc013162e2c3c009870d0f1e281408981271f2e02941a1888f0bea1b6c81f82f682272c6c51c8b5b0e920d44524902a80a314dc013803701520144089913b0f1e2a3458889fd01d20d0c2a48ff915b2105c20c81dd1aa2087c58641138a6e01440898a0916222a4c3868343111e17d42f98ef51f2e18d411190bb1ba6134a089cbb31f76263481f81130c8232b45464051802628145488b0f0c8203a43c7870d0686223c3c88f9704ee17cc9bd86d90442088c31a890700a22cbc26987851d7e1842120c64b0bde476c38486230071044e7dd898d1f2e006c444888b0e1a017480582f91519006e7dd898d2176006c23a4027802600dc55d89e1156a2af47578c11156e009c557863d09de044c89787eb0fee1e6412081270c9a155435f80a905c609b41af8aad1b3a274c48e811f1a7d0d7e47881ed173a33c438142e38152049c54a899925422e6428b8821155618c424a890d13ed09060098ab7155e30447578abb20722ad4277912f0fd632e416d89e114fe02a4120826d050a22347ce89150d1a039c3104285a0fa223c4308bc8848329fc5578ab718223abc0398a9525421edc4788e5f0afd009e0098ab5157a00dc55b8abb13c2483448580270226074c34185f11aba424c16e824113a62d2c23a42418026278455d8aad050a23ea0e9c0a90c9617bc55e86bf16b623746ce8de5118624744108d3f05c642da013c013006e30447578abb01522adc0528ab5121614dc4f08a7f0c82044c0e9826d03ba2ab45fc8d9513a6009c7e9891483bb23c4313833d1b7a1fac6f2882114ce077410841d3806e304432585ef156e3abc55a807300aa266495088f10a2e20842ab84df225e1fac4418b1f066a31243b6411f8e8644bc16d8b3a8227004c55a8ab7157630443cc890b1d5e27840ef90e50e9e29dc45288c311821dbc34682d90dc100de0098037008204941bb8037008204942e985750be209040208125022600cc5634113808215d42f881250ba642dc019835e806f004c0898af715f22ac40548af113e200dc0198fbb1586047c54e8ccd0f3a27bc6f082fb08ea193421680590a9240fc5de902915a6151406d83f911e2)) (q (ReplayFast.packedGroup 6 0x504322815503be2cac4f48ad115b606be3cd88f682ab1eac3c0889d106a3a2c3e5858722e200e4868863281e71524568402b806e011c015800281573154528864717161d3c769867f0c3500ae7dd802b0f1a1e6c2be801b067a23c405c88a3114a19fc34383f9076e27b451a849f08ea0c1481f85cb0b6e1ae40dd88c1096e208441981eb21c23794574402b9f7615f4015801b067a23c405c88a3114a19fc34383f9076e127c44e812b0c8a02ac35b86b90d7618cc2e58c2305ea005a055c33d0f5623044628821089a43842c380ab25be098414140b98f56091a01bc003008e006c079803700262b740aa8013113a292c3d586450f0205045fc8aeb0d6e1ae45628633152204443218c85035e0c142e584e7069217e47f08fa30172223c10983fb04be4c6c1ad8acc835f103412d40378026000c00d81550006011c0798037003504fe2d98016806f004c182903f068628141368765006e04fc88382c9100a4c6c5898741111e39d410d87d9042a256c2d682a90ad21f3a09fc7ab076e19143c090330c2d03ce0018047003604fc00980f302ab1e6c0a08aea81e7004c56e87ab0bae191444e814115d62fe435b862f158a18cc28b8a910222190c64280f30b3a166429d41418f5619442f785250ea2109c3d6413f8fd600da024ca511716191c0a0403780260cf43d588f121c2221c410899b027e2cb456640038026011c00d800316122c2c01b804901df2cac56b406780ce08741938dfb06ea124c1a481d9124e03ba024c049042e004c1128b088093004c2438aa1161227e401988a3158e19fc3438689114a00bc1fc841715ca13cc24f896b127e41ac44e812b00922a2c025808b06d63d52024c8f103da33ec571403780262c244fc801b02aa004c58481df0e4e1fac41a8033158e4bcc75a910711e2191409580392192005a001c013008e006c2fe8037162e28245548e2d044215f47dd89ef09e6134c4b5897b00062cac5ab88a30e8e35ec7aa888b0cfe137c0258ce91526036c81b400380262c5c5548fbb141227bc2be84d30442000c56f841101c240ec1b687430666138c3288aec8007004c58b8aa922ba2c5439388350fd61f842b089ef1f7628242be84f312d608842fe84871eaa000c62a8aec800727bc7dd857d0a0a24ec2698033044227340258333000633a41b687d91142133201bc047003600dc02481af0f3a085c1128b2b1531096e16482231896441c7de80db10ae1d1205bca4b016d089667c802e835f17f4451867f0066410459588a511ee0fe40bf8a9715322a9441a88f1005e2274322812b160606147ac86330dfe14c491085ed0a1e18620c2c8f1245a00e20bfc8a30d1241043438fbb08ea127c1108b5705f62224423903f177a172c05e86b90a9901260098037008e006c8338aa724724c343a3870b11164c6c38787130e22137c67488351f7e036c0d7804915ba176c979817e8093036c2438185009106be00984ed18aa2baa0c2c01b059205fe8838e808093004c0c58a0509e611d44af89730c26107405e846307be230c18182aa806f011c01b804903be05fc62a821682ff1d94015854915320c140c64049802600dc023801b0bfa28148338aa724722b742ed83d102fe01240098add1c621f520bfc0690b3a167c2ca8743210222243898711099a19b449c80bd0c6901260098a4b140a0124079840f207633041b68743017e05fc0c2888d068e174424786690982116c35c898881e7004c5258a0511ae11d405bc8331e9e1de2024c013140a03cc05b40378fd6011c3b2801b090e00dc015804903be1fb43fc87f7006615f41828727093e063454b8835207e3ad424a808510e2172c132844d0b6e005c3e6803903ca43440e7418d8ff215f43fb84f312d60cac269849f0fda088413d9029207e092c45085cb0fb21ae43f44049802600ac91c8013177a40a40c582dd207e0c1455384870fd61d940af804915d61fbc2ce8599162621c42bf92571522227409588e8806f004c8338037042d057e47887a9005e17bc77291068093004c2fe88d709e6134c387896b0e863d5426f804902be2bac4e6804b066608943bd415f8f5217bc49740f3831a063c1ba40b7916a1a4a023c0f304da2af455a801b02be011c6ce80b70f362abc556902517f102de0098aad156a278455d80b51b2a2fe44618bdd0d6e208413f88a3016e49b433f8aab0cee05b41478ebf101a1d02023c0130f562ad455d833d008e1e6c0d788a3155e106400d4047835e004c55d88a507f2228c55a89e10eca006c2fe88f104e61c2c4458cc30e1e34fc3998835008e21c462b807f089a370a0afc0f304da2ad400d8291002636745568abd13c22aec3b28d9517f2230c0af889d0c8a1adc4aa8633022222b41c8830703fa096a148c01301e61eac1368abd156a2aec00d833d05220b8c3cd8aaf0832228a213cb8b21a2266a20cc67f076f20644d58dbc85c7004c24389e115761d9445186870d1223c445282e305920b6452d8c4115562ae441a8047110a01fc1afc5e706a307ac10742e3893e22ec4a8834b08c641a439980b704b50a4600980f30f562aec123c7eb03be20d487040f380262ad454a879d157a278455d801b0bfa03cc1238aad1b3a36545fc88c317ba02d435b882104fe228c452867f038619dc0b68273051f1c2c6618de5010909fe410801b0eca) (ReplayFast.packedGroup 6 0xb2c2c0857280a30b2c2b9403b842a05fc01d8003003617f402881870f1e1c345d9857104422af456f8b2b18ce1fdc0708dd10cc503863c78b2b0fee1c342b8857d09a61914070821b044508863c7826d0bfa088434a8109155a00cc47b8abf15b625b40f88677000a1adc3688583118a005c1ae86c682131e3c52f890b0e1a15c4048803508ba02d44a28a4e81231e3c38680a514be32b4048841512d6042445342218f1e1c340528a5f121615c4140827f1559061e028817f00062c440018ab715b202be4fe854880a3000c00d88f103e6061c55e8225015e00ec0bf801b14121c343c78033159e08745498645043e2bb46368643044221cc028422195260d0c6e940518e1a134c1108fb7111e0d24199805109c614642674221911a08820c3c2250f1e02bc01d88f102fe000c00d8bb303e61e3c3868571014a061c13fc57d05ed077690289a30bda0afc8a28be4830f096c3c7870d014a0774555821d170a29fc0c3827b1229061e126864511e205ec34488a707f2062c0c38185026a0444319863111220fb491f85a884f71aec23588c484b7096c20589f284b7296c3c7870d014a2454128c46313d50896057803b067a23c40bf800300362adc019822515921a544b681f114ce19dc00290c50da215ec61d422582fe000c5888ab7015e00ec00d822503ba4cc2112c03315920874546857d1f7627f424381dd15ce190c322822504a2228c343850508ea250c423906b01b909463fb873508ea3f84423422593fa31b411284d2849b19146f286ab03d610940c2886e844b27f41a1888f0443232c3ec421d91e22e744ce9144815f05fc0ef801b0c8a02bc451867f0d8502be01d833d02fe000c00d85fd13fa2adc586822100062c3455b89fd0036191401d833d02fe17f46a888f111ee1d3c3c693310cfe3614057882110a62d7c17a8661043908860ef88f71f761d3c452878d2662284c6c2859310422d7a10ec1df00663edc4478fbb0e9e15f41a48687049907ce32286950d7e3db482c82ec82ff004c0018b0f0e1a1e3c58b8abb007609b400d8a5f02fe08740098add0f722aec11082250d2a1afc0f98044844b004c56e870d0f1e029452f8abb140a292c2d682238fb23312110c0130e1a1e3c5028347043640141d8836d16da1d0c0c58472843b004c587878f0e1a2c5c52f817f0026191410f8aeb0506004c3dc8b0f0e1a1e3c0528a5f04422db43a189cd0b3a40fc0098a050a7e16b44da83330439088600987b9161e1c343c78a05043640fc29e85ad044224ec3ec806909da3afc4478e4f0cce165439f42218026088c10d8b0f0e1a281429f85ad136a1f643fe888f0ea60cca10fc8f104824554313421da26a1ff20bfc013161e2c5c0528a05243a230446181b90b5a21ec1a18da5064900ee12882250076000c89d801b02fe2aa4110821f043a2b7a10fcb111552088466c87eb1dd644ec4f78033159e3eec5d9848711e2087c2be849f12ca071c7aa8aed0a72212a10fc69504b625b40cac7b7031905fe01d822504a2000c7dd913b176600cc00d817f032a087c54b8a99012610442d78cac843f19147dd80330442038455f809305f1065656c8aa3075a319a0bfcfbb22762ecc2fe88f102fe1c34052890b043e299c0ca87b7031a1fac6f288a316da22940bd866304360d8c495421f8c8a3eec0d381e50d962454381857d0d2906364788a6710fa21fc2f3821e82ff1914478848722762ecc0198aa3159208840e382fb050606340bf4251844a00ec001913b0036278455e8eaf156e2a544858ef70f320944555864504f62ab413f828105071a545b14281969627ec23a427f955a2af40528799152a3bdc4f087b91b3a01cc9508bf9016a074c35d890284f7006c3228003156e3abc89d88f1038e1edc4cc92a10a2e20844de9145030a18bc44892f3220e24d42d4425b91e21a544b6905910321b44311801684a32af40018ab7048f399454a419591e20652112c03b0006006c2fe82470449093623a849d12424cda123c1df1aa244ec5ab89dd11ee2a92112c1df00062af455b8ab9152a43948e188c10b6a0944126912f143622945af88c307a6244a0e3c241220e1a9c402833b02be0f744d48a66832b09048aa815f8bde162c120403b8026000c587870d162e2a9c89d801b261a00ec00987b9161e2a9c91c8eeb0b3a1c340528a5f0fd62aec2fe815f159a065456e81c714961a5435f8afb0ced071e29f89b50ffa10341938a531896019c0988280832b004c55d8aa7161e48e4775859d0f72057c50284870329057e0098a05038e3a2446b403b80262c3c3868b17243a3322017c6510f5217bc017815f220e0bc417588851336079401d421d8c8a0382001c003042b0f5400d41c7880a3e520d7c01315ba2b3492788ea8347118c3df88c4832b0d0c3bd415590ea30cc01981a2817319140aa404580262b74566924f068a0fec68c8b91051616bc17e891912c60ca2001c0030089011e3508690808b006c19886bf0c8a1a545a94037827a367a015c727106a1f8c3d485ef038e220418690c68007011c001802b006e006c3228155028d00de001802b1616011c0098b09003602e43228155160e004c584857d114632a4182903f0d0e4b4c35c81948057000c0158013008e011458a8a09162e006c2fe8141035e2bb2015c0370006011c015801b0bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x1445888af9157a02bc35f8147157a2b7c633867f0cee07c458a8abd06920d0c3008b82815f2c44075820f15521e5c0758b1514122be428a846715da444454980e900963c0c8dd82c701e204dc0d586a50b9616b428c86db17e9014602881d3000602bc1808183a1ca1b02057cab7000603ac55c820f04aa2a52028c05103062b6405782148307146c028818304b232641124183806e074c028851b14160f444c692c507ca1044595806f0b5e2eb448e887b092622fc2e085c50e2a32a44e481830fa10f96962898d13d22b6c8da8343060a1b946548b830dc20f9423a451b8006074c180c7ff03e21c8435f86770ae61a6c4d68583040a0ae41ae8821253901460e98037000603ac10780511546085457980eb161a27f4243851508ce2b9c546898d0dca32a428d413f953a095457a40eb8e421ffc24181bb027e299c4b686970ce626b2028c48703a600dc0018515060201442339111041e03ac049879705d503ae4c68061093a0d0c1b7841701d6494c54d8aa50f2a1c5481f827715dd03ae12a8ae9151e03ac28dc0f1093e24fc835420f87021ec410791450d3630644d044678d7e23c40f68c130c9a1c0c2f685e7135a45140dd8f848603196c54e825515ea014639087ff00a1074e0e982118602051a0e9c03700061cc410884670386074c4f08ab1156e2ab45558453016a2f3c452868b080b1f545c0895883a700dc108846703a6148401981c3157e2b244f28ac1158642445658405114a1e5438a868b0fea1dbc28d88aa8a4300dc108846703a6000c2908033157e2b248308a9688cf088c022826d05ed074e1088467156e2ab4555845303a62e0455c41d395562f3c33f804d08ca074a233c21100662e6c2a48abe8423000c294851504222adc5558aaf21ca2ae438a87950ede146c23342118006145429480370422085410d80ef00760bc412c87150f2a0d143b8824905d60f1e28a88f10d7e1ec419e852b03da19341e38703264626b2295c057043e0a641098cca88cf2304461846508ce21ea108c0030a2a14a401b8211063b00cc5648a9704aa2b2a108c8f100060cf418e87eb183207ac108431d867a000c3d888f120fe3fcc18f831d2056015c14c821306ce00cc85b8ccb1501145647886bf23b6145434d8c188a5300dc00187ff0a2a14a455b8aab048e14863d885208a53000c01b8529042a00ec29585399cca024a295c7ff11e21ec483f88210556230a294c0030ffe14543dc88f10e6214843d88367006626345cd90bd15922b0454b85290cfe26b445388a305920cec1fc895907ba12dc48d844d111a4862294c7b10ffe1c8435f8a650cea19dc918876114461f8c41d885f1b8d14863ff872122e63c5a28ac8f10d7e476c4a9833b135900de01b800289cf1e5c3ca8a9a806f1a5435786451fb21afc17684e70cea13b408183ed046600dc31842ed8d2a191435f82ec89ab021c26a850f8f6222a2276cc19033221ba273c6950c8a1afc26a82ec89c700cc567420f867a0e044789145122230640f58987041d08466db90910421133e3ff818c864327246798474855f23cc5118e9a80a307c41578425228a08142bd883b00a10abe19082af066a0b2a17bc3b705ed12fe34185f118d6155224ec0e9168e126e12a8a7c864307c415785530da20b2c53881bb10760c821b3c36704350f9636c825717d904fe0f883e50fc61f84102890d057e1604212813e855f07c42b985830b020d7415744939572423c4808ada88e71a8403f436386c6036213cc7b10ffe09e440a835c88972e0412c44498f62306442288a90ad510de350869d00fd02b632480ad1bf24a6a213c8630e01100e051883913450d7e41a88f1067a1eac201888506be379220ec8331b06151220cc727113a156c3c586b50f9a45c40dd85b28027004c4e741ad802606b2207c0130cb11016009928a87c7004c22543df802630e20bbc01302ed069600981a487a7004c96743b7802638c21d8c01314210eb6009936286d7004c4684363802642aa1a4c01310b90d1e00993668657004c224432980264c6a193c0131bed0c9600991f0861b004c663430780264c52181c0131ff50bee009911685f3004c72d42f780260f8a178c01324390bae009901c85c7004c46942ab8026495a154c013249d0a460099066851f004c6b2428380263f5213fc013140909660098b12844b004c56e422380262aea10fc0131521086e0098af6842b004c587414780262c5a077c01315d5030e0098b088127004c553403b80262b3200dc7f919a5000e009803b156a2c2400185d303be03bc06080038076000c55a8147002600ec5848ab500662b1c0018ad718ce2cac2cf867f0f72006c322920913f2024c4ac82db1efa0dd2001c013042a00ec5848b0b0006030c80d8d51160e077c059c8c10166228a061c00300762c1400d80c32276087c98940c380260854478803b16122c2c0018b05156a27e400d80330afa2b1c7cd81c715ca086c35d9185241a0b7c2e585ad125a08842fc888f0f864b4c3438511114602f406183710ed6447c3be4221886a1c5c45f838e843723c40e38ae5049a2c1446088c5104211340ee8323066a0cf419d80391542441c7b6825307462a2a0eec8f103b90856001801b03e723c40f941af8026493c5c081ae830f375412c89d682ff1a744018b8c81c307c41f883170376) (q (ReplayFast.packedGroup 6 0x614267808914ce0bfc37f88791345056e322842311e21ec410e81af18863b6c30d81bb05a1038e0018027006e00f611987af11e2018c071819b00aa00f40ad9145094a44fa0cdc0630c961abc3d785ef11e215742f48527081e005c19a835082b723c45ad81ed0629038e031864b0d5e23c41c0833d1b7a103c0f5935906a1017e32d813e804f084402f8027034e00dc071823904fe088c10a822505520d1416f8c8703360c342328f9b03ea056c4c4423981c6017c01b80030e6208e44f08301156d08e601980e380be00ec55589e5157e21d416b405f8422009c01b80030e62017c4f08223156e2aac0718ab10d0608cc55787950626228c18388a70812102c4ac40e3956e079447880030d9619143d9870323de1aac3908e65108a2a5202fc02703ca23c424381a7014200dc001873101c60d1411c803304fe085410d85f1046603bc31e8b6b0e161c6438a86cb04b21f043ff8227043e193409087030c62004c1f6805f0a69089e0748e3f19960dbc27582d9093e13cc49f894d03b603c4113423391e20794119423983ca23c404f8033042a191436587b30e061aac883833b0a7230643d888450e423fca071c1e511e200ec07183db046717bc0a9c6cb0525038e01d8ac903ca23c405080030d5e1b2c32287030cfe1aac88388a718320cec1fc80e3184626cc31840898d56306488388f10e42299c7bf85e724e6005a013c0370006054c0138247028e022411141af8c8a441c19d86ab1832133c443887f1bda3fcc11986f921160c7c02b84b91f8e0a641e64089842a00ec2328f9b011208940d78a4b1291022610a803b068a19fc11c83670be22dac6358719011108e610a80ef0f2a00ec355910718320a2c1fc837111e2133c11c82ea85171aac60c8645068a0dbc67180db0426187418e874b08c6230c1eb88211dfe0bc2123c02702a619fc001828b13c22af455b8aab155e1e544518bcf060e1fac5568ab911e2299c677824685170a2c2714233a20e02b41198815110e37b44fb86df071218c2145c02702a619fc01b828b22f910163558b6887f72b243ca8ac0851700cc145431d91e21aac8838b690c3a306419d8891110e37b436f83890c5d0a2e478867f00062b241ed86a70d56441c4538c1906760fe4071828b0e420f744228e20851708e418e40e391e207b480184b7152e113485b9218804f000c3578037004e051c55e8acf1dde2be2013c0030d5e00dc013827f0446085401d821b0516089415483fb091e12342f8834506de038c72782df0e3218fc3eb428b8d5e086c2f88345042a1ebc2678b8304b1009e0a9867f006e0a2c55b917d00061abc5588aab13c21ebc33f84cf15720c1c3cb802715290c1e45188a7081611942f1428b80660a2a032c7af00c90a2e00186af04c21ebc267831d18d2189a0a9c03700061cc40a9828b13c22af41118ab715560c065568453179e02d434382f5880a34ea145c30102a600dc145827f042a089401d82a9068a0c1c2b38f9b08ca2e44332815b0d990a2e0a9828b006e124c0e18fd901b642dc1b74153851600dc001873111e2054c4f08abd04462adc5558aaf0f2a119417a8ab10626424c6ae84090816178c4ac42f58c8a185c76d8c430a16161423391ee82a70c04145803700060bd410a803b068a054c10d8b6b0e2a096426783718f6214e20a9c21501de1e541a2827f11e219147ec86171db6310c06d850b0b0a005c233833505e2096427c805702a6024c1b88ca50f624aaa27cc21509aa095404942f5851600dc17a849380660f6e4f28ac3217a12fa17ac8f10006191430b8edb1886142c00b858505ea119c0198ac915821e542be83da88cf005c39087ff24f90f6e4f28ac921222b2c1e3c7150bc602ca145c0030d5e00dc031828b04462aac55890df15590c1678f814685170a2c180c4e3028d0a2e00180630c9600dc1808033068a1abc3d785ef042a0894154821b07f617c4145848f064607443808b8304b21ffc53380ca8603000c35782618076391c56140638c9617bc47890430dfe07ac01c8c19066a254a022c6b71c7900de001803700c60112127c2612565074e478869b084a261c4ae415591e20e048a28b9c80c71e8c38f889d0d7e30b40318a1702aa05cc4b684f90d3620d43ff820482ab1e8c38f88e30bb1018e3d180630e3e30b435f8331113a415c00b817312da15cc34d89ad2462306494b4063913a1a543228fe30c2d01161088037008a000c3d1871f026e29fc55590b708c61ccc5184045806e018c00187a30e3e04dc0aa821f044a00ec02283fb068a09b47fc8d8b0436036c34a8fd882ab00dc0318154826f2274326813680c7018c01d82ab00061e8c47881d304361c7c1078345066203bc35f889d1cc241a40888249087618e487683c70c9a145c410899b0126087c46481a70f42012c12785bb0d49083e198889d0c76444409bc6fd008610ea031c00306621e8c47881d306ce04dc38f8c2d113a121c01986e5195226345cd90bd1582141423a849f128641ac81f841d060a20cc48e806311821134371820f152e1e84078853b1502137c5718c5b1cd5083e4788381067a211481581eb18e2333a0e9c6bf113a1a547b686451fb21e0421d8703244207ac7af4137800602bc12c8033159502be3d188f30ffe482c8168e9c80a3228c3e4867f07b500de0e980370006) (ReplayFast.packedGroup 6 0x1ffc24a92f301f902b6018815500ca19140098031006e02b417b83c91f3603742088bad0a9103762738059034e2b4454c8a2904a648344598a6b17de04448b68a82815b019432280130d96069c0508031004e00dc00180ad01ba089407783b7043e1e5446286b900de076c2d640dd80061ec406e841118ce229433f87eb1db6186c2878a2f244218c2009c031006e000c357801302b62ada009c0030d5e1ebc2f78065006200dc0098223044a0bdc10d85f104fe069c0ee821f0c8231ac1a186851ff2223c16f840d0e323e6c03782a68027000c35787af0bde01940188027006e03cc5568183002601ca0c1cab10be21a0c4f0873103ba29fc32088610c12229c4518c9902af1674209895881e7000c35787af0bde01940188037030610440cb8d5d02ad004e32586af0f5e17bc365809f03c604847f387010c62004c1f180f30106152c5118f170ebe1c9416241978c961abc3d785ef0822229c341819683bb192c36581e30242014c380801301e5060e32586cb075a2b4c2f88c6b1506078c09087010c62004c07980530a9631a417240f38bd22cdc0a54065806200dc0328067828e2af456f8411114e19fc3418af90c8a186c06d834880cb00c4013803700ca019c4f08223156e2ab4557806f01e62ac46ae831308260a02079c00303ba060a033c03102aa03cc0328031004e00dc00182f709ce08842be8f9b0472444403084bf153a019c5698ae107be10440378a4b074e1a1c89585cb0a321f7a11cc1dd042210440378bad16ba423c16b41dd8c8a1ffc53381dd092a03f60be829b095603f2110c1270442019c3418c6713d22b44113c63d0aa908863268103059207741088411114e1a1c5d6821d80de0a02108cad115322b6c3ca8cd683bb1c8453392f281e700c40aa80650062009c01b800301e6089407787951f3601bc5258b4b0b5a24f44b18131043e076e1128a4b1f3609fc1db839b118a0d0c08a82df044104c6112826d024e02b41db821b149e0d0c50181d881e7000c39880f303b644447cd8061097e2a1c5698ae107be0ebc2088b2b00de1e543438545050225dc4c8896105b6177c1ba813109ed076e07980030c8a037420881af8f62229c452867f0fd63b6c30d86171152443407e850b237a211206ec0030f6227a45418ad10c861e541a18dcf05be3e6c906903f0b5a14f44a1885501ba1c5c21a8221104229ac1c786d316ee044422687210ffe09e4042881511260d8a079c003024e02b404483e10c7a27b407940ad8c9a1ec426a80ad0d4e1aac281844880cb00c401383d1006e000c357806513c2088c55b8aad1562051634185f1114e228c209841500de3e6c52580f18502172c2ce8595126e31da032c0030d5e00c401b80f102b6019417b80030d5e05140ab419b8f2e29f20abcb4f15a5019603286af0336086c12c85f102ad066e0cd86830be231ac76e8a82833717bc3d786af0c96065c56940658c961ebc2f787210ffe019453391630fc2220400b85cf051a15720cbc9f10afa319c595806f169619fc34387eb139211d457a8a5322c6074401c870081e3000c3578031006e03c40adc21515e63b7456c40f1800600dc01880f105ee000c01b803101e2049c3578067028b1a0c633909315321fac12a92cd0e4201945338a3680cf2b4c4f88a9d0822229c343806f1496019c14040f18d5e1ebc2f787490a4e005c078814502ab27f410a8ad9255e0b5a0a2c145076e112a0a2c0891dba0f92078c7ff22c5022656989f10a9100c60188abd028e009c01b808908de017c05180e395f20d0454940898062000c01b8027007a2bb455e814711e2022457c86830be218f46358a9303da055413487c112362d143048aa919f613841a183f9105a0db2044cb1115da1e54478864502b605142118aa90d56441c0448c1906762c5410887151c421be43354031804e00dc018822313c2121c1e88003007a2abc078846f00be028c07140f18446000c01e8aaf13c2121c1e881af043a038e5588a7f0be23574849831310c2203a018c0e3090e009c01b80030e6200c40d3894f08de1b2c02f80a3032e087c13f80ef0126086c07485f118d638fc34284e11e06076c0784197a222000c4a781e511e21cc42be8061097e2bcc09f87b90336065c65e419ba2222b8454e8a870f2a229c451841712b216742cc8e9e832f11bc0f288f10bda45141e684b481471b2c0f288f10c9a04846098703039e17b40cb840e80bf1b2c0f288f10c8a1ecc38189a7135100c60718487004e00dc0018731006209fc10a80ef0f2a017c10d85f10c7a1f04051821f01d238fc270819b012603c40258f03088e06ac0edc1db044e0ccc4a0419b8f62133c12c815786862e0a051c15504d20bac05181dc80bf085407787950c8a056c211819b05d500c60718027006e06bc10e911100be2a340188af280bf4444030800302ae23c402f84cf03ba1ffc3c68403097e0c8c5708a9d25a22fbc54341dd94ce23c400b81bb066a0d4460c81dc80bf017c24e8e68843b23c432681ed04d20cd467d886907f21ba20abc65b02aa1a0c2f891110c1600a40ab41af91e2000c322842302b60514355910718320cec1088e210df2481441088c3089a06ba108c8f103da323c67d84b7002e00e418841458c8a108c4788c430c36005c0dd8335028a06be1e684b28337191447887210ffe))) (q (q (ReplayFast.packedGroup 6 0xe4c664888f08c2171c26480c7116616b417486348147004c89d8bb301aa21d470880cb01ba002405192c10802197c6bc40cb80021f744108e110d6e44ec32282890d2a468430b84df01c6032c3c984391e66160c0c981e708fa05dc118914281c72b2454b8ac7157e2a043cc8bf3022e247206ac01322762ecc0f980d504a20024551813317320d2c59690691cc21ae4399859b049604542e58e750c7d035600081f3090e44ec5648a97158e035401f87991f36094c77b81a704662a044598bef1581037689d8bb315922a5c5638abf121603663cc8ef705010356000864505122b2454b88f104aa2b2c6f28a67031a057c3db4013802602be10a814701861c343c7803b04fe1194052834b1a0641a469f888f04ae2382046c001046e08b48838b38804b000419e803f078219144dc8373176217b4353802518ca0794621920521160a52009c0010c8a03540578289011a1e3499881490bde0b2403e84cb094e21d400980d196822c42009c0a301a227e45e78d3b0d121a1c00981de81a310043c7834b01b9028e4f48ad904b62b5a046c0a70c8a03540578bb301b22c44585834b0e1a0b7c2b880d110ea4d8456f808d04ae10045e78c4101450346068800081b32ecc32280d5015e002458280d90696118c20080dd994207fa004c25104b63e6c87b834b08c641a400482df07d50366000864505122b6409983c111e2068c35b85a9112610cc93740d5800209b456489e5159e2b1c0848abf01a300fc19e80d10c2e19fc88388a30e9e10cc3f583dd13cd0346000878f067a0f0438684df225e1d0c3f581df0426189c14a8f33049221ac12291c28197077c6a8873f254502be00086450d2a185c8d086bf0f26013479940ad8d3a3c92054cac913ca2b3c0848ac6814f0d8400040a38d0e1a2423a88511f71022634b8721101215ec24187e4810f1afc4d68439151101ce35b805080cf106415f810a80cb00d453140439e962302020c3ff0b5500ce15c89ac804f178c028400181520002001c89917862fc446a400180022394013800309ea00cc02087c504920a3a020c001008200cc2e982590aea085438a8065008500ce00088e509ea009c02080330ae900462f7801102a606fc894403380ca00cc130406587aa0002021cbbf043500de60c8d9b00fd00c64cf9174804f030400040138f722562000c003002600dc00080270062010c033889d00ca1b2c3d18a1706ba01cc5949111013e1c7c03080a3011220843c18249041a021c3f58c1906360fe445282250762180a051c147097e2be2044c8c3015a0eda043c35d0f461c7c10686250ec61434193831a80cf000c00980370002009c01880430f461b2c594805700ca0f2c117809f00ce1ffc60c88131bba0224410885b010e0a7c3ac85888113059437d835d21a203640cf808280cf015c1e5822f113a019c4108835010e14c414386391f561e9c74e8d7704260fcc1e983f91aba2ac40448af8810f0d74868816f01b2036c0878199069234d40e740678f462a7c44e871f0df6161c1ae816f21a20364087819f00f6161428687630fc20d92032c00300260004013803100861e8c182889d0e3e2d643c1824910ea42dc1c740438d96027c3d1889d0e3e10b432681e3024226fc31891a501020164103814b21da04340d084270e0500c600187a3153e227438f899b002e4b9c97792ff1e1a1bec3c1905725f24bdc1248059079200c4021835d00ca30640b483f680cb1e8c38f89168087000c3d1871f0086204c2868e6a808742dc03980030f46220433e8763042606b40e189d080631e8c37d889d0c9a010c0a7863301ea306406540278f46227438f86450f02009c3658633037a4344018820b112d00c63d1871f1d3a10144374027944e1e8c44e8a9f25fe266c32287810e3e034406a817d1fb218cc36f82e68003000c01b8013004e00c40328001028e038c55e4065814e0192000c003006208cc01384870e6200044f08223155e2ac434185f10c7a182c453818b0aaa182448d88a3101e0b74466838b0e3a2562000c00300621b2c0f2809f004e23c43d18a9f000206ec4a780a3142e0abc2c683cd02320fe421291450bda4e0c0338c191945019e453821b1daa087a000c003006208cc01384870f461cc4057806704fe00ec10d8259010e029c10f82ab03f2000404940a790261b2c119809f0f46227438f89cb0c9a43744df850d10b230fc3c185870c49021e001803104661e8c013806701de086c31e85f100760d14032821f01d2183484a8cca80cf1c7c033863b217a1e041a2840716aa2d9a033c03313ca12fc56140658d9608cc0f2809f11e21e8c44e864d137e1c0c8d280a68063009c47887a3153e227438f801725ce4bfc62390570cfa39aa013c8f10f462a7c44e871f1f1e009c4cd801725de1e0c19a9057061e021c1e6832a804f1914478889d0f461c7c0f286cb0e0618cc883840503923f1a009c031006e019c01880370026009c03289e104462adc5568aaf15621a0c18988a708260872032c027006200dc0ad8027002601940d38031006e000c06e827f044a03bc10d85f10c7a0c4c3e08f9b00de2d2c2d6893d12c611d420680f3043e04c417b40f39c7e2e7c7b540dd81ba3b7404440dd93d22b4c568863d097d02b625f8088804f00c401380030c8a02b455b8d9d1702230c55c88210e42) (ReplayFast.packedGroup 6 0x242ba929f17fe2d320a5c9e502950206000823b0f620f1443b80811a2905de8d6800082df000405080e500121ebc1f486af02dd0516564814515b105be32b85ef11ca15d4364935f174e20dc0ce840e82d71554543415f96fa1552008c6c911ca0042072c0e50012174c05081df0aea055608a90931585052e56190bd0aa904564518d3b075903961ea8008815f000432988e511361b248cb862f192e0e22054c65319f2420a051cd3b15b10286060800880c7029c56385711175002600080a1028e018c00482e3025e0bc43ee40a180020394031800901462c445678adf080221d41a592191552357457c8a410d5e191414481af18320a6c05086cb175226cc31740a381ca018c43a80a315922b641a5840113fa02a458688a7114a058434382a481531ee40ff40a380c621d40728009015e052c08a80a302961cc43dc80a8822b002403180e510ea02bc08a814b80022afc569834b0be248645c18a99025e2b6a057c06310ea0394004814b02aa028c00087310e421ffc0978d21015e27b45fb89dc82ab052c0aa90911829055600089e50296018c43a80e500121c843ff812f1a422a5c0ac8ac1029f48645f9900f111622341a6834f193a20bc525890e82970004031887500122afc1a59219153204bc8da4145a1be2bca051c453014634ec5e78f9b1702094423287d50b3e4b52054c4530802028c6ae8d3b179e27c4054411581ca27940a28ac281ef2bcc3208a8c81cb0004031800901ee03945888a09159e2b7c57c887506964864554812f162a1c541a58401016a2e0c69d83d70be62f9c4e481fb056d0436228877281cb04340318875022a03943ee91b50ece2f34848411580c621d400487210ffe042e35f87dd1c222f74410882f121a1f8c3f0887b0af616040d38017057a0acc4d6816b00fd039603180090e62497c0858715194a2e0405280e48217490c5658adb140202ba031c00100c6051c01d82150012050c29c40f78002052c0044063800203dc0318acf162200240a1810b15f21a0c554825306962be42f8814f15da016431e8b83111e2c54304870b20261ffc26f87610222084c08a8d391525053e1a58af90be205545bc414b948a1a548d082ec81ef00040318acf162200240a180fd15f22aa4129834b0f2e2824243851515da016431e8b492026117c2308111022a2a4c07b8d38822b00040f683c3183903de1d1811500960b4c45987770b8e16f42a140e381ee053a031c0010296038c3c68009028605640ad811d00aa192c03185ef02aa17a42af815f081e13f43ac81a1172a48aa0adc0011d66158c1d9415989ce2b9c3d08aa281c700040a5810b01c60024398814302a601540ac8f450d06357484985f10812056c4be87eb02be444430485550b3a256424f8307213626044c98ae715461ae4220415f91e21ebc32585ef12a611a42ae8335072d056e39887b902aa44440308c090c1105665798d0f1b2505563d78233099d054e128812711bd052e06580e282671ebc2838c750bd63c5c38585590a2e3d6c95387748217002407ec0010c8a0a2414d807d086608f44788c1906760da41798b9510d648ac0bc8563147600e45b486151886144c6cf40f5814e08a47aa40e38012038c0008ac90f2e050c54b40e393ca121c0718ac301ea1a0c6ae90930be20b740798c73021d03d600480e300022b2424381430a2a2a5c56090bd04aa2b2c07e8a8100964834074c25300ca3cf42628bd081c70004004864505120a6c000807d086608f40a18c19067641ec1b4832f172a026491540dd84a609f2057cbcf014634ec5c080a98faa167c4ac40a388a602d2009c00107821afc08e91db0c4e1f4c4d64009802602bc051887500122c145858ad7158e27e40714009815e028c43a801300122c4457c8acf15be1c343c784010696357405a82770ae232841eb83d903522f9a004c0af014621d400980a9001227f406e8ad8801302bc05180a90f1e2ecc00440a990ea2b244f28abf0f1e02a477b8bf3016a2f6c65640a381462c145858ac713f2002600480cb88c60d2c0748d028147004c0518b1115f22824567870d0f1e032c1a581df0fee09dc44785f10d7e03d407e911115da21345498057197204c40858aa88147004c05189fd15922bcc099810d14b603542aa413380022bcc9268641023a2a32086cac908c60d2c09980e98e662f7407440a3921604343c78bb31216096c05181df0fd61afc3cc80f501fa015c09887b7031a069c0ac4131800223c40ef83c1067a078414b8ea7018d0436053870d0f1e15c45d9848700262b0c13b80f3021e043445188a50d1a22ea087c0a71aba09bc734410d8002029c0ef87eb0f1e1c3407a8ac109de32e407e8a8100ae042c54b8285067a07841bb82a28217086409689951aa903f600086bf11e207b41e1864d052e1c0a07ac0010d7e077c478864b0bde08cc1208707018e12b414b40f380022b0c85e8641023a2a02074cd3f10f5038e5788bcf016a1a2c17a40dd95e610045e780b50d16296c5c88d190b5e295424640d58c8217c43418e6916e6037c26c40cb8e1a1e3c85d88a30d06028a063c7eb03be299c44140a38f1e1c342b888a3114a44bc2058a1309d211d46ef89f48027004c0518215007614e40a340a3802644ec5d980a3162248bc5678b0b1552212c243834b0e1a094c77b8b49030e)) (q (ReplayFast.packedGroup 6 0xeac0b5403191e236f431388211182230c35b844d00da476a012c3ab150d0086000802f067a23c43228289011a009414a91fd225a2ff401081e50f66129a017c0010c9a07b48158c89005e07342428f070bda31f47c340138002050c00183990d7e00bc0f9801300ae04c4161800100ae07840a1833d11e2000c1cc88a3114a19fc1fc870506e6079422691fd090a230c5fe831f052a128c1098d512032406c65c90ae802723c4009402f800219e464440198f5e3662004c0010c7a190c10d803f043d000e0048003005e006438f88990f8a1e8c1248c2d051e027c17c8c5b00610066001803b005e0d2c2ba85d30652223c2f8821b01820062017c003028e00ec004802f05560d2c25780010f46059c1ac40d580963f4c7a1891c8197000432887a90bde14945ca8b3d028210b45d790ee805f000c0618147007600243b2802f0436032c2f8834b1cae03e2065c0cb028d00be001814700760024322889d0345003e478802e8007002400780d5107a1e8c38f88e500050356079811501aa05540008009001e1e8c3f5890481ab003c07280f300121e8c38f8183041e043409b88a51146063c00480e5001e035408a8d6d0e6201840c38d3b02c22b4454c8a8315a61e84025868b093e134c4b289931296355407a85ff0e3a23320c3c18f0f462afc5608ac3152e2a04209868b0f4201ac4cb8d5509be181c61f808b0426122c7d7410d80021e8c0a2871f0dda347c11d8c1924622d9c086899b0df5060e00780e501e600243d180d5028a04543f58bb9246226b443a818314122b3c58a8af915be058420087f30696329c1ec8f450a0a3bb20c1c39f1c2103ce0008115001e00243d181451f1e01fc08380f30002229488383f90c3e1b3c1da40f38002002400787a30fd603ca0bccaa90f422bb204fc00102ce1e8c38f889911ce027c3e24115822a0024072800f00021e8c38f8bd502ce21242d2416780021e8c38f86ed117208ec12187571831027e132809f070e311a08ac0010012003c7c78f070f46051403f810700e21f6c38f81150fd6228c33f861f20b6140c8d58fea822b00043d180f3902a2f7a06ac7a3028a23cc76087c6801f0024007805b91ca016a05cc2170c36185c06d84df1c1a2b94550808b1515003e05c80e5001e0354031c1df114a35b4031840115a22b5c86b8ad280c72b1c3878356801f000405c848701ca03cc10b806303be1bbc00480d5001e0454066816702f205aa0b3c0e5017203540798487042e018c0658153909a385208ac001001e0f0c2b681150d06054c57c41158cfe04dc35f8bb481e7000400487ab078202e40ef80e5114a0fe44788c8913ce0dcc02b81e523fa2cca06ac0b903be228c000867f01ca002403a91a10c8a3f6435481cb1039018e0ef86ef0e9e22940c78acb158e1c3c75f8062817303cc2e9816701ca02e40c180d515be437c57c40d582ce03cc07280b9030604543dc80090eca061c3388bcf14b627a45688ad301aa089a0c3c2510d060eb44508b7f08a62e4424685c905fa166a0c1d0bd15822b0c4ef8ac681e7059c00480c1017203943dc81830be21a0c0798187161641f457641878eca03e2079c0f3158232fc563418380121d9457c80f9158505e605380e50d061a243438ae115f22b0c5788183153902e600080b91bca2014083817c8173002441a80b902f1060e52d820082f3000444e872700ea1f8c60b820d0f9905be35b886e82cf059c00440f9869603e20b3c001113a20d43938e09182e1f3437d85830f5608345b0414b87fa00020a2c0010e3e498a086c9ad0d8a059a072c0a1001102be3d4899b098636141418335067601fc00b85b10bc102ae0008dbd1356279a050cb290dd600e2017c001005e026c3134081840602aa00cc225071a2f1a00ad1a10001002600a8215001202841814009802a028410a80090ba6096401d8575015e02043d8834b00220064472889b0d92325c0a54081843e08942e9825904fe15d4061878f002203bc1a5844f170639d42fc82c7010102be0008015042a00242e982590e2a15d41e280af04761ec45208877176e0e145b4821b07622daa057c0a1002a085400485d304b21c5401d85750696028c0578b6b0435028e00083c511ca17bc3da86570e92014c7e8855f09a24c5c4cf84b122c102061a58be70722045c21a401989ca086a00ac0010012039400a808102b20fec472878d014215d444d86c9192e052c5ea80190fd6028c3ca909315c1020600480a10102004200ac001010202840728009113623943648011002a19143178289192e30644d9829a802b05bc00480a1010200442e9857502f20514888806102d604540c18bcf08021a24341810d15ea2b8400a89c9058e15120c1cadb15a60eb4568871502c217c443088cd0c1105e688880090aea2afc5408ac1152e2b0c4e986830be2182c1898d5d1146070430480df05ba17540fe81f71a7105be00080090142020400886c911ca226c07285d30aea1ec464b816f02962f5400c87eb022a05e4564401980021b2444d8fc3145e1c8c98f86390032434423d4179957e2b2c5608ac313a61c5434185f10c160c4c6ae82771146343430482dd0ba9052e0008645029505be000863b2222052e3178289183228ba040c16f024e028407280090ba615d4364864d015e02040a5817913fa2bcc926855482f3) (ReplayFast.packedGroup 6 0xc0158033114e228c3a783f90fd60b740278727106a02145f08023113a23a2027c12701222ecc027409195e206cc04b404f813e049c027809715a600d601a8af2809f15dc926803594960252019c09f024e1a0c34483ad0d0e27c45788d951496141423a845917f2250c46181d914d100ae00080030066085c04f86d7000619fc00281df114a1bbc0c7813d0d1603943b2802b009e2b5c5508ae5119e2c1c2098459182a134c035847517ba260c4cb88330bbe00d40db8e7b26de1242027c217013e000c33f800503be229409e80e525d2084c35f864d113a03e45f5867712da18cc26b853304c6034a015c1b3241e181470640158002027c00d8003020a194c00a800106aa19fc883874f0852449c78782b9065e071424c86a909b623fa00fc0010d2a468200dc053013e000c1e885370122007c0278a0916162b7c57c85f10d063f6c45189d300561fdc00d8b11109614144c0870d1276147c44784c70ccd013e29b842d013e1b5c093913b01b2228c0ef8bb30f72013c56b8aa1160a03ce1298a4b241a3e6c22c8603126222b2027c09f0dae229c16e81270fee023c5258415003632b448492af154621c40278f431185023e05382dd00060f445698ad9117617c49068f9b11f6062c0c086bb0c1e19b404785ca803f000404f80910cae0414000800306aa186c33f91070d561a9c3a7842905720fbc0e2808307ea008c47f801f0b09036634183ad0d0e27c454e8af101b22bca048c00100a6027c001809101e638b45548adf15f2274c07a81f1000a1a5c4d6810da0e60ae451f40f59616077c58a8e151bbe1c3c3f88d0d14d903ce04f8003012210b4072c00100060394019c8a70e9e0fe40f880330009039689d8bb3000619fc00291e503be35449548ddf1d7e1d0439f85710d1a1cdc269400580020d54002402b8fd600ac0ef40e3953a1e74578400583e20012019c033147d025620a8cac812300040828655012a1874350869d09f601fc5eb823102ea202a029c001013e049c001835504da0454048827f044a030c0a382ef043617c402980ef068e1e6c31e907d2502183452580e5076e230c5ee847117921972029c00100060d54177809101860f1402987b50cae17bc3aa874902424c5c2af807f09a2096422285b120ee1204071409180020454093800306aa0bbc079809114122bb41138af881230004001835505de024499881430d060e743a740918002000c1aa82ef04da049c07a809102be00043d5800306aa0bbc04f8ad317f21adc0984091813e049c04840f58002000c1aa82ef04da027c08685770366365407a839d03be1d3c90790410d1204de05b832081eb06cc9268bb3021103ce000800306aa0bbc08a812701e604dc5048af901ea1552079c0010f6a17bc32b80530abe137c217800306aa0bbc04e80f313c504de000800306aa0bbc217826d013e049c0798091976615545698af115e6292c6ca83a50121045604f8003022a051c08e8259076e2e0409b82148243051c2178749042a145c3b44115822a04820a1cdeb15e1048609b8120827b1bbc5788c0504e504de3d586bf0263193456241218002000c08e81df078a1afc32688a507f21d3c33f80f90cee0fb45f586310b4229bc09e82370f1217b4380411d80020d540b881f1135a001600286910af6287208ac00100060d5417783c500a61ed432b85ef262e157c4d6844501f31afc33a40f38002000c1aa82ef01e9038600081f10582154c397907310062bfa054caed15362b9c12a8ae8814713bc129870d1dd635c413b85190f0d027e0008003078610840f688f119f612d4237826880b3000c006c00108420d54070400380060164006914e80c711fc000401180224442006c00300b21b5c02c800301ca000403183e9148208ec04f80a3000200342ba868300060e6445383f909520e12051c05901f2000a04fc0592422000a031c00300c6016436b40638006016404f80e5001a174c03180010006016407281df0151027e051800c80c70164031409d96862bca02cc0c1001900be54e83bf150d00861658676801b000c010800d10ea027c00080030dae453c21787ab01ca0e644e5839d01e62e5404e8062804300040018399005e38cc601811d00b223c40f6864d004100be000800d00060e643d58167067a00bc47880a100ae0784127829f110a221c01c883513360a0c37a8ea6805f000c1cc802e8217000412f914a8027024c1df821e801b000c0098875013e0004001914f0dae0e64326800d0f6208ec43b8fc324c62edc1c28b6905f607a40b788c4801b000c1d2800100061b5c8a780e501e60434326826d07562afc4f48ad915ae2b4c3c7870d06961554006888f0e921ed42408ddf236a10ec3f58891021504368a786d701ea03e61d2857681eb00043a487b5087d03ce000864d05de465c4498b9509a22f8c31740e5874a089204fc3a515bd00360068ad080db2b4c3208a82801b029c55f8ad715a61c345b789c314b63d1465685cd08c600340fa88c5036a21b201fca8b077a2b5a01dca8d077a2b62012c2250776024a009c00300260094018c3ab043d0096009800307320ea401780928027000447880030732004c7198c03023a19340f68059004305440908269066a12ec25c8f07089a151c7c3401380060e64009802f0586008401285f10d0600c48c38609005a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b3a04fc00303be1fac0488adf15ae3e6c3fc870d04f624540bd868900fe00ce45383f90c8a05f4046809f0006024401981b911221264160809909fe15e45c78cbb09b906ce0018107000a024403c8015067a062c0918197036a06cc17f84ff0af21374135852d0a4606ec02b81a11c0e0a720f0c1df0006011e048810702fe07c4079807f062e011a0eec1f7026101de03b800283b7048421b8b70800b000c6408004814f029c20f41d9814e2932000c6ad0001047e053811e839f029c10041cd903a00020e5c73b000107260538ad483871bcc00041c1841200020dfc43d000106f6580800083732c9c00041b5912a000203ac075000106ce48f8000836333dc00041af8d6200020d4c6a9000104be097800083472f2c00041a186e600020cfc1e700010676811800083330ac40004197836200020c9c8af0001062e5108000830f26c4000418394b200020b1c16300010606150800082f30ee4000417785c200020b8c5c3000105be2cb800082db1b7400040fb81f6000204cc099000105a6144800082cf1bdc000416597aa0002066c0cd0001058651f80008137026c000415f8dda0002091c1230001055634f800082a318a4000414f94560002098c0a71019049e67e80008243202c000411ba4ca000208ac0a7117504365378000820f05c4000410586160002081cbd7000104068a1800081eb029c40740f3a0e60002078d075000103b671a800081cb365c00040e197c20002069cd1f000102f6610800081772e8400040a3820e000204fc37d0001025e1c18000812b0dfc000409186aa0002047c42900010226215800080f31084000407186f60002019c379000100ae11e8000804b08d4000401f846e000200dc23b000100561e08000800b000c00a80770002009410a8005028e000c1aa80150066024c04f8225024e292c0378f9b0a7a24cc1db8bf324320d3c08d400580020054001801f00561c7c3d1801b24c60012015c001004a051c0018355002a00cc04982150f2e00041aa803300e20baa012c003002a049c012802b14122bb403c8227011e2be203cc0010056009400a8003003e01e458887a3028a00165ea800480f3000404f800306aa00540198025005605e45928aed15be2aa450482530c9a1afc0388b1523760b1c96485170a3218c408883950726115c53a4071800202240f8810d010d00ae000802500060d5400a8033005601dc0ac400580e226b45dc800512d22cfa015c003002a00ac03bc0bb000100ae0008077004a000c1aa801500661cc4047809f0dae00ac56989f1153a2b845798069029d00ae093868300f200aa047c0010c9a04148cb81030a16291a03cc63d012d01de00080250006005403b871f0f46498c0388e9d177208d400f89ad2462001459f8a570a0101c600087ff183210ac0b6810100e23f1203bc001014e000c0128355002a00cc04f81270dae007c03c8bdd118620840479019236a494c51290af13a6322c31e8091161a0e84372807709a611d469f89290db20d3c00384e101d9024613a88c4811f1c84979808680f3000c22692af00f2423c96282111b5e0b1c0dc8a0680f300041aa81f11f96021a034c45915a500ce00083c5047621dc0bb40258002005404f800307a20fa428486570bde0094034803314122aa456f8af91622094c2f886830f2e229c45184150fd601e458a8b8317a627243dd849680d300043d783e90e3e05143d28c7520e601fc080807102d201a441a830a80d3000438f8c7520e61ebc0a28069061501e600087af07d20d5439085c304ce01a463a801924ca299c03f81650b4d01a600087ff0e420bfc2e1833e809f029c34185f100060f444be90931aba274c52582dd009d014e54e879715e500ce000809f002a0fa436b80250a1214dc3988127085a00ac5698a9d01e62bca015c0a7013e049c00183d10be21a0c4be90931aba0b740158a4b13a600cc027cbdd00ee2564288859d0b2a183c26680bd1cc500ce4e98a4b2126357416e85f10d0625f400183d108b64abc7cd80f08057029c8498d5d05ba17c4341897d00060f4456c808f11f648347cd80690d76172c4b7841a804b000c012801480371ebc38f8145010e006a012c0010bde195c3d786bf11ba15444488c7524c601fa00dc0010f5e31d4931907300fe05b4080807106150056053809f024e014c00a822501860a4401281470036086c01980ef068e18f41db8bdd118600ac52585f106d64a042388455124900ae04f80250126231435b88c31042086c077863d00061934015889d1eb218cc28b8531022227dc2a0839501c209c40d282588057000c175802b00f2021a019c0150036086c04f80c300a6024c0a38291044a049c1db8bdd0066292c216821500de1c345f9853d04ee2982019c8c50d6e230c41085ef0cae2374216802b8002024c04f822500060d5410a82eb17e603846f281f1121a04444a3401b8002027c00a80c300a6051c1488003020a006c32983b71186186c410919702fa1a9c26f8bd7211a084c97983290e85006e0008105013e005402981470522000c32a83b71186231441086b7019605f414482eb25e63894448823e802b014c04f81270006006c10b8015005628245858aa915be2bb44268af91c2a274c31e855513860014051869b162237943938835040900ae0008015013e014c00d82170dae) (ReplayFast.packedGroup 6 0x2fe41298bf30d6e47ac6b840338006041c88385d3028e19141db861702d2230c6f28821092a00ca016c0b500ba000a00fc02d00b6007a03ac46f027501c60018079000a02443d58193002a0cf414181c3229204640a8883f1b4501060c88b028043024418b80208003000c002889d00e201d40938b8b015a1ca40798000805b00b402081df015e2294377874f031e026c34383ad0d06104c57c8af5017302dc23a409b8082077c002801f015e0334377874f114a04f4345818f00060f4401680b90136104c23a8921093e264c33f833101f2054c2b080d915162a845838ae51aaa181c843808b035612241a940d9800a000c1e892e901b21c3c3e78b5f03ea31e206cca8f154a0ab457440b98082007c3a7867f000602ce3d5889d0d7e03e44b68ce51336161c50a409b95322b5c04d8ada815f01040ef88a30cfe007c0018091039a3f6201ac7ab113a19143c081690352023412f872b0b0e316c11582990072441c43288670dfd00be01a8002805b007c002800307a2121c05980cd005a077c3a788a50dde063c01780af021e1a1c5788af501362a72057c005016600b40178055003e077c452874f031e19fc377848700060f444b6813d0d16045416a82d9015e4ba45458aa11c5e2b92033c003000a227435f86771a863eac50a86390a6606ec00b82bb030500be002801f019a077c452874f031e1bbc0018079090e0f443d580150cb6042c087868b022a0b2408280cf02e605d4086899b0e52380461787830a5e2ff40c1402d8172007c41a87b9000a02cc06684870006003462a802d15c200bc57c89f1150e2a7403387eb1bca2294451817b0d0e18b40e740678e4e01e4042849500cd02e63dc8005003e02cc06680030cb600b400640b38082007c00788f100a2077c0018079000a191402f812b002e228c67d867f03a23f6405c80db151e2a940458ae881371fc408a4071913a024409381cd00ea1ca40ba81da80a3000c03c809b11e2064a020c003003e00d60488b88803f011c01a81df003e01040388051090e0364451405180a20102038c041006a35440ef80b280a300d46a881df00060f444528bb30e9e1a1c3448130808300d40ef8041000a01c4451867f114a354435f804d027a31ec57490af00a1027e57c813f15e501ce0028100808300d46a881df11462ecc02080719aa2077c5828b0b160e47840398d04808322942fe8272806b01043dc801f013e2ecc06f80d91146229c16e8071005a2b4c57c803515e101c600f800501b2229c45182dd176601b420a80ed01ee01c4080cc5315f103de00280f681db00143a640d981b2271a06fc003018f07c4043808f0572058204fcbb3000601e400f8041001a0614478809f0242001404888a3114e1fac16e80df046617bc3258a67002e031c38381911bea12b40a740df803e1ee4020800522221edc016816b031a00bc57c8af115e62a7457081a71f36012c5978914813f000c0068487000a19fc34186870d1227c4543802f15f22bc45798a9d11e2090404f8ae080e3292c65640418082000c00f80910c8a05a46f2826701be19fc7ec861700661cbc1ad82c105fe01c40e240df803e00141e780030122228c45387eb07f206d469481c51a5a0402035c09102fe07c4079831702c21a4415c847280bb093402e4041803e000c035867f0c8a010204fcef7039d01ae45187eb00bb017c0ca88f1038d010600186170c36028c6f280331c4a0b040bb8a668067068c0cf807f05722d9200fc047003d00b62f8868300060f4408788a70c121054209802d1cd2228c2ce806b0a0a263c49d84cd0982010200fc0df1aa2077c00f803304da00148a788a3176622940768109013e063c6ef805d0ae21d040ee888e81bf1ee400f803304da001408e914f1766027c34185f11aba228c16e81090aaa043c7348f2d13a6037c2ce895909b20d348054109813e0014036864115262a2c0848a8c813f00145438ad315f22bc404f8af2823b0474001410f8d06043c451401f890e000c019865b003e35440ef800307a2228c346868b17662294098c1150ae20b3c5828b0b160e478497140bb81760cf408c81eb1bca100a00fc0030066196c00f90930006048467c8690824311b415f8182803f000c019865b090e00143f5801f0242043e2f8868300060f44453860905ba00b42ce810e8243189c888401f80061fac0438079003e0cdc25040ed960a04c458540338066011e6408002806700cc0238d5101da02ce0598645024102ce6a88b0b160e47840594121914619fc7e040ed9aa203b401985fd04da228c5d98121160a25c4098cad719322c1a090c8a5031e1d042b88ebf026214142fd81f7111d011e076803304da000c02388a30d0e1a244528121160a2c2c56b8f9b149601bc999412191461a24343867f07ce0722076c033000602440c58123114619fc32281a2816b000c0488123100606ca019c1df0066000c0028091196e226c396819d02fa2f1c7d58120813f0ef4084407b802a06040768645011900ce0ef87eb006600140d9914e80672ecc0ef8003020e07843f581b300662b645888459118620843229107092a12ac0cc40338006077c08387eb04da024404f80b516161c340dc807b006601ec0ef87eb0cfe19140a481a30c2e3ccc83b41b980fe028c0be40b583be1ee40848459016a1f544ac864502d2)) (q (ReplayFast.packedGroup 6 0xf407783a30646268c201856514cd009e0008077004e002c0a38001000a000c00f83cf05d60854001801f0126094c00287210ffe099c690811b035a084c031816e804f002c000800301ca024c10a8253064a085400180e50126094c03c800501221c843ff82671a42046c0d6821300c6025a005c00b0002009c002914e804f000c00280e51c65004e013801315e9009e05b832113923402005c00100ee002a009c6831aba424c0ab8f2c801f35740218e688017003c2fe800b00020014015801314122c445498073162a2b7c38a89d3104e09dc00b8027104a1dbc6d285bf0a3a29743e440278a8a172c4e488a3114a1a2c47e4017800a000c04881d508ae02c4021848e8027000400280030122004c96286b7002e274c020864100c2012c3bf8027255e0112013c7151046009a025c0050082000c0488b0d211e01bc022c91d0b5e02c4021c3f901b606c2020c00511f22a3200bcad913d22b6c8da8715194a029423587fa8027000439886830be23574849897d05ba005c4e980130c823cb42ce80b912b1004e0028a8d00262a3a00bc5fd000a01b400b402b8bfa1cc400280030122031c6ae83f90362036c0678e6907e21904036844d009e01ca009c8230025003e007800b000200140018033003e0f3c015864502d203fa015c07d005603c2019ca0b15f1007e00d87b1037e28b460c80a30205004e03783c6801f0004097800b000a003c00f806100262bcc57c8a87153a01bc968806907422fe43018bf30d6e1644445834f0222045c64e8517121e18c43258ae0802700043ff812f0016001400183cf04ce046c3228012803f0014000812f00aa1c843ff8003079e099c08d801f15e62be488887af026600640b880f302c601fa00fc63b0ffe004e0b680a300c600ac07f400f80021c843ff812f001600140018adf15b22a645418ad31a4201ac5688f9b009609ec90680dc8017000c243801300020394005800f0c82005c03c800501221454054801f16222aa458a8a7904a646ec163821303122fbc04b88b301b6045c843401f8c82005c00f8aa3161a012c3728065006620a40214033883a26442ef8f1b130a260c29f89a50611007e906801f009603a200fcaa516f62e041638b928017004c00184870002002c0068017800a018400183d10d0617c46ae855511463cb4430859d01e9004e000800301ca004c07e809e80270004009801715e62be4000800301ca2a74243800d1f3600f4570804b25a2483413d827c802f03f40004013800a03f4543400f800a2a4c546849b151d002e002800301fa444401e80ea801317c43208baa8003000c640801f0186000410d8005043e002c12c8c930c8209fc00b80930fe2002423a80e7002617c400740098066007c0a3800900160964419802d876e230a009c005002e007c04980130002086c10f8009044a0ef43208ed1009600b2019c01f002e024c00980010436001410f8009044a0ef40a386411496117446188c501aa00b619880ee802f007c0a38009044a000410d8005043e002c12c877f0186324c19483bd0c8209fc00183d104da0edc5ee88c52672005c2a2896308ea075c527401784fe07540db91f7014d004e00f814700120894005805a801f1a14305400b803e000410d8005043e002411283bd0c82030c13f8003018e17c4278800b042a1c9c41a8c5501de0d1c940800f01261e7c6aa851713264084521849e801f007c000821b0006031c2f88009000a087c320800b042a1ee4112814718aa0d1c94080c301de41f452583bd04fe09b41db887117921cca005c01f0002086c002821f0012089406186410006031c27885f1028e292c3dc83bd04fe1c3452f80a5169614fc2d6888f135e26144c7800f0126110c005863508b213a45cb87fd225d002e2f8800b017e0314064856f0c160dac09a866f0cfe192c2f78044801f000c06387b904da001410f82250c8213c41de827f076e0d345198b970d0a0762004c01f0012096400780010436030c00985f1002e024c72b8c930fe2007c000821b0be2001410f8641018609fc1a6834f09b21a140508817093e36e40774017803e000410d88f10652000c03c80c30156064c07787eb18c5004e478801f04b2001410f800104361904061827f0006024403a80710126324c198806701de0d1c0d2867f009638dc10c86090db22642004c00f0e4e000c0908079106a23c40048013008209940b39020801f007c10a800f04b2051c17880010186001450782eb0492005419e8295042618ac0d2400f803e003c0a3401391e2048403c80150175003e00f8001000623c410d8079001217c4061870d111e0d34002821f0c8213c413b87b904fe3e6c906827b0b96057431f867f0d0a13a4120811f025a03ba004c09103e20b340434001800600cc092801f005a09640008009028e001410f82250066003c0498a4b0c8a0edc0658c1517f22f74077882b0d6e190c7ac8517074d003e0a387ab076e230c3228821113a1bec0a0858703510026019801f000a087c02880930026003c0778009009623c40018079113a191402f812b002e33ec0e881390116044406d8633065a3f62000c033005a0002019c02d000600cc640801f044a051c02dc2f1182900ce060801f005a051c1758003012201ea016c00301222e2400f85d3042a00b40198093044a051c0618645076e) (ReplayFast.packedGroup 5 0x7c00280e5003600043c680910056009c04b80cf062e038423c847721e2210c2f2800d11461fac4548881067235d2006c67f133e163a005c0070002000c0058215028e1e5c04980e5025e0bc4016400b802e002c00387310002003c0ac8053103600342f8868300320074010860b114e00a420a801280430004029800501ee19040cd401d803a000200cc0010f1a0014001872102e21ffc63a801901e601fc1e78162801b005c000800f0016056400280070006037c0e5800301e61a5c2f7800500aa00043c6800301e6023c01388130bd2009400692cb0dce2852007c0170016001c0028003012200840119111001e00aa018c60b01b64df40d8402b800204a457940238042001c00d80010f1a000c0488027012e05e406d84df004600ac2f8860e8057001c00b812f001600ca011c0070006024400d8027012e00043c6867f0c96008c39288a904ba00e42764023800e006c000878d004e05e427e85ef0006024404b812f01f6488460c80371bea0ce406b885326950086003801b001600043c680050006008c0b280210d2e03cc081907902f1008600d8005000602440158097019e0082015c003025e006c000878d01e602244098b69037a1c8c0ba8b3e8047001c0058003025e006c00b80010f1a001404885ef004e025c067831701c200ac01189ad10a62362015c0050099009e000878d0006023c0448036803b309c588401780160004003800301ca056401e800300f200043c68005012201d400b8c19029600344d081750041005e0f581d2801b1c8c00c400b800e00043c68003003e056c0ac4007803a005c00680010016001c04e9331000a00240ef874f212619fc0264009800a018400080030f72031c34185551e5a357484980090b3a1ce416e8958803b001c00080ed0f1e03da00bc001266244ec351800122760cf4001807926621e344788d850342208422688c301a20002005c00101861e3c10a4007800e0004998913b0f1a00140018091001623942f78651029a357c079899f03de1c1c23c91e707e100360008005007e1e3c01d400b800e0004998913b0f1a000c32385ef02d2132c0a4808d00fa040c04c8003056a023c00280911e7607140418fab035e0074448843a800f0004998913b0f1a000c04881550316048c0cb85eb09960262000c047000e01dc0004007800a002c10f8027043619040188215028e09fc00080030122003411283b700de32645fc801711862f742d685cb04b2208439087ff025e021424a8093074248645f9859111160d3c0038111193a10c425e8f64801b0014005821f042a051c000800300f2039404982eb04a61ffc090800d11e2))) (q (q (ReplayFast.packedGroup 3 0x1a2420989f115f204dc57a4009801a0014003800b019a00048a78c550012050a008c0070006037c3a7867f0165003600580030cb60034341874f000e0d7c001400d802a0164006400f98aa001a006c00300f2001404880bd012a033c0e0400b80161d3c01780068017001c00280030122002c02b8034801719fc0248007800200140018091000e002c00682150f2e1e5404980ef003e006c0138097019e0c5c4cf85a311ca17bc0c3400d8006002c2ba8001000a00342e98017001e014c9be81ca801f003400081590d5e001a006c00b0aea003434185f1000e000c0728005003e00440488030801b000c00585d3000e) (ReplayFast.packedGroup 2 0x38c089874e8017001400082170102001a004c0050002003c10b40058012001c38f80010f1a006c5b4800302be204c081801f000a033c044812f028a002c8d281048017000c004800702be006c40981030e3e00043c68b6901a613f43a880fa8013001c001812500160034008800903be1d3c4528683075a)) (q (ReplayFast.packedGroup 1 0x40038009000a000c07280930f4202840774009800a000c003807900020a44061879b015603ba002c00500ee001a002c0050002085c00380090016) (ReplayFast.packedGroup 0 0x1c0018125000e01dc0028009000e0004001829101861e6c18c80ee8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438054 : (runProg 6 (evenMask 217) (s2438054,get4 s2438054 0) p2438054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h48 h58 h59 h60 h61 h64 h91 h105 h107 h112 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438054 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2781 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z809 1),Z3929,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1485,Z2124⟩,⟨⟨(R u7 Z285 7),(R u120 Z2908 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u148 148),Z4018,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1584,Z2334⟩,⟨⟨Z459,Z3325,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4138,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,(R u112 Z2483 112)⟩,⟨⟨(R u6 Z641 6),Z3644,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1319 u122 122),Z1892,Z2641⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3951,Z860,Z860⟩,Z1508,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3178,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4041,Z1004,Z1004⟩,Z1620,Z2362⟩,⟨⟨(R u107 Z507 107),Z3388,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1158,(R Z1772 u43 43),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z677 70),Z3750,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1380 27),(R u70 Z1935 70),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2839 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3975,Z894,Z894⟩,Z1528,(R u60 Z2239 60)⟩,⟨⟨(R u1 Z377 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z4078,Z1048,Z1048⟩,(R u1 Z1647 1),(R u112 Z2410 112)⟩,⟨⟨Z559,Z3471,Z559,Z559⟩,Z1216,(R Z1823 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,(R u7 Z1973 7),Z2707⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2892 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z931,Z3993,Z931,Z931⟩,(R u27 Z1546 27),Z2281⟩,⟨⟨Z428,(R u112 Z3293 112),Z428,Z428⟩,⟨(R u70 Z1089 70),Z4102,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1695,(R u112 Z2464 112)⟩,⟨⟨(R Z604 u5 5),Z3525,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1269,Z1852,(R Z2592 u122 122)⟩,⟨⟨Z771,Z3907,Z771,Z771⟩,Z1457,Z2038,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2785,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3937,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u7 Z293 7),(R u57 Z2926 57),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z985,Z4023,Z985,Z985⟩,Z1590,Z2339⟩,⟨⟨Z468,Z3352,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1733,(R u112 Z2487 112)⟩,⟨⟨(R u6 Z648 6),Z3663,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1334 27),(R Z1902 u69 69),Z2645⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2820,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z870,Z3955,Z870,Z870⟩,Z1512,(R u107 Z2206 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4047,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,(R u112 Z2367 112)⟩,⟨⟨Z528,Z3415,Z528,Z528⟩,(R Z1186 u56 56),Z1778,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z688 7),Z3755,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u60 (R u27 Z1384 27) 60),(R u70 Z1944 70),(R u120 Z2679 120)⟩⟩,⟨⟨⟨Z141,Z2844,Z141,Z141⟩,⟨Z898,Z3979,Z898,Z898⟩,Z1532,(R u107 Z2253 107)⟩,⟨⟨(R u1 Z385 1),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z4084,Z1057,Z1057⟩,(R u1 Z1655 1),(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨Z574,Z3489,Z574,Z574⟩,(R u57 Z1226 57),Z1828,Z2568⟩,⟨⟨(R u71 Z729 71),Z3895,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1423 u91 91) u124 124),(R u7 Z1978 7),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2896 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u91 91),Z4001,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u27 Z1552 27),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z437,(R u112 Z3300 112),Z437,Z437⟩,⟨(R u70 Z1097 70),Z4108,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,(R u112 Z2468 112)⟩,⟨⟨Z612,Z3548,Z612,Z612⟩,Z1280,Z1866,Z2607⟩,⟨⟨(R u112 Z778 112),Z3913,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1466,(R u112 Z2048 112),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2790 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3941,Z840,Z840⟩,Z1494,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2936 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z4030,Z992,Z992⟩,(R (R Z1612 u64 64) u160 160),(R Z2353 u48 48)⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4157,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1743,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u6 Z1912 6),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2829 u56 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3961,Z876,Z876⟩,Z1517,(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z4052,Z1032,Z1032⟩,Z1634,Z2372⟩,⟨⟨Z538,Z3425,Z538,Z538⟩,Z1194,(R u107 Z1786 107),Z2541⟩,⟨⟨(R u7 Z697 7),Z3813,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u60 Z1388 60),(R u70 Z1950 70),(R u120 Z2686 120)⟩⟩,⟨⟨⟨Z164,Z2850,Z164,Z164⟩,⟨Z905,Z3983,Z905,Z905⟩,Z1537,(R u112 Z2260 112)⟩,⟨⟨(R u65 Z402 65),Z3256,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1067 6),Z4090,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),(R u107 Z2419 107)⟩,⟨⟨Z578,Z3500,Z578,Z578⟩,(R u57 Z1234 57),Z1839,Z2577⟩,⟨⟨Z739,Z3899,Z739,Z739⟩,Z1428,(R u71 Z1999 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2900 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z4005,Z954,Z954⟩,Z1564,Z2304⟩,⟨⟨Z446,(R u120 (R u112 Z3310 112) 120),Z446,Z446⟩,⟨(R u70 Z1103 70),Z4116,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,(R u112 Z2472 112)⟩,⟨⟨Z619,Z3602,Z619,Z619⟩,(R (R Z1293 u58 58) u154 154),(R Z1876 u5 5),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z792,Z3917,Z792,Z792⟩,(R Z1477 u125 125),(R u57 Z2070 57),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2794 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3945,Z849,Z849⟩,Z1500,(R Z2165 u105 105)⟩,⟨⟨(R u71 Z308 71),(R u121 Z3036 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4035,Z1000,Z1000⟩,Z1616,(R u112 Z2358 112)⟩,⟨⟨(R u27 Z486 27),Z3382,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u71 Z1152 71),Z1749,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3703,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,(R u6 Z1921 6),Z2657⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2835 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3967,Z884,Z884⟩,Z1522,(R u107 (R Z2222 u105 105) 107)⟩,⟨⟨Z368,(R (R Z3209 u122 122) u125 125),Z368,Z368⟩,⟨Z1039,Z4058,Z1039,Z1039⟩,Z1638,Z2396⟩,⟨⟨(R Z552 u140 140),Z3445,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u120 Z1202 120),Z1803,Z2553⟩,⟨⟨(R u7 Z706 7),Z3820,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u7 Z1965 7),Z2700⟩⟩,⟨⟨⟨Z190,(R u120 Z2888 120),Z190,Z190⟩,⟨(R u27 Z916 27),Z3989,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u27 Z1541 27),Z2276⟩,⟨⟨(R Z417 u105 105),(R Z3260 u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1074 6),Z4096,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2424⟩,⟨⟨Z596,Z3519,Z596,Z596⟩,(R u121 Z1252 121),Z1848,Z2586⟩,⟨⟨(R Z761 u48 48),Z3903,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2004 71),Z2736⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2904 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z972 u148 148),Z4013,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1576,(R Z2326 u125 125)⟩,⟨⟨Z451,Z3320,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4122,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,(R u112 Z2476 112)⟩,⟨⟨(R Z628 u69 69),Z3633,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1309,Z1884,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),Z3925,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,(R u57 Z2083 57),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2782 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3930,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1486,Z2126⟩,⟨⟨(R u7 Z286 7),(R u120 Z2909 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z4019,Z978,Z978⟩,(R Z1585 u91 91),Z2335⟩,⟨⟨Z460,Z3327,Z460,Z460⟩,⟨(R u7 Z1126 7),Z4139,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1727,(R u112 Z2484 112)⟩,⟨⟨(R u6 Z642 6),Z3645,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1320 u122 122),Z1895,Z2642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3952,Z863,Z863⟩,Z1509,(R u107 Z2201 107)⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z4042,Z1013,Z1013⟩,Z1621,Z2363⟩,⟨⟨(R u107 Z513 107),Z3390,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1163,(R u107 Z1774 107),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z679 70),Z3752,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1381 27),(R u70 Z1938 70),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2840 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z3976,Z895,Z895⟩,Z1529,(R u60 Z2243 60)⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),(R u112 Z2411 112)⟩,⟨⟨Z564,Z3472,Z564,Z564⟩,(R u57 (R u27 Z1220 27) 57),(R Z1824 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,(R u7 Z1974 7),Z2710⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2893 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3994,Z937,Z937⟩,(R u27 Z1547 27),Z2283⟩,⟨⟨Z431,Z3294,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4104,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1696,(R u112 Z2465 112)⟩,⟨⟨Z607,Z3545,Z607,Z607⟩,Z1274,Z1857,(R Z2593 u122 122)⟩,⟨⟨(R u112 Z772 112),Z3908,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1460,(R u120 Z2040 120),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z826 65),Z3938,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1491,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u7 Z294 7),(R u57 Z2927 57),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,Z4025,Z986,Z986⟩,Z1601,Z2346⟩,⟨⟨Z469,Z3353,Z469,Z469⟩,⟨(R Z1132 u151 151),Z4152,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1736,Z2488⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1336 27),(R Z1903 u69 69),Z2646⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2821,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3956,Z872,Z872⟩,Z1513,(R u107 Z2213 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,(R u112 Z2368 112)⟩,⟨⟨Z532,Z3417,Z532,Z532⟩,(R Z1187 u56 56),(R u107 Z1780 107),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u60 (R u27 Z1385 27) 60),(R u70 Z1946 70),(R u120 Z2680 120)⟩⟩,⟨⟨⟨Z161,Z2845,Z161,Z161⟩,⟨(R u27 Z900 27),Z3980,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1533,(R u112 (R u107 Z2254 107) 112)⟩,⟨⟨(R Z391 u137 137),Z3246,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1060 6),Z4085,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1658 1),(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨Z575,Z3491,Z575,Z575⟩,(R u57 (R u27 Z1229 27) 57),Z1829,Z2570⟩,⟨⟨(R u71 Z730 71),Z3896,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1424 u91 91) u124 124),(R u71 Z1993 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2897 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u91 91),Z4002,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u27 Z1553 27),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z440,(R u120 (R u112 Z3304 112) 120),Z440,Z440⟩,⟨(R u70 Z1099 70),Z4111,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1704,(R u112 Z2469 112)⟩,⟨⟨Z613,Z3550,Z613,Z613⟩,Z1286,Z1869,Z2610⟩,⟨⟨(R u112 Z781 112),Z3914,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1468,(R u120 Z2049 120),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2791 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3942,Z845,Z845⟩,Z1496,Z2154⟩,⟨⟨(R u71 Z301 71),(R u121 Z2938 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z4031,Z995,Z995⟩,(R (R Z1613 u64 64) u160 160),(R Z2355 u48 48)⟩,⟨⟨Z475,Z3376,Z475,Z475⟩,⟨(R u71 Z1146 71),Z4160,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u6 Z1914 6),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2830 u56 56),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z3962,Z878,Z878⟩,Z1518,(R u107 (R Z2219 u105 105) 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z4054,Z1034,Z1034⟩,Z1635,Z2374⟩,⟨⟨(R Z548 u140 140),Z3427,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u120 Z1196 120),(R u107 Z1789 107),Z2547⟩,⟨⟨(R u7 Z700 7),Z3816,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,(R u70 Z1951 70),Z2689⟩⟩,⟨⟨⟨Z187,Z2858,Z187,Z187⟩,⟨(R u27 Z907 27),Z3984,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1538,(R u112 Z2262 112)⟩,⟨⟨(R u65 Z405 65),Z3257,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4091,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),(R u107 Z2420 107)⟩,⟨⟨Z579,Z3501,Z579,Z579⟩,(R u57 Z1235 57),Z1842,Z2579⟩,⟨⟨Z742,Z3900,Z742,Z742⟩,Z1430,(R u71 Z2000 71),Z2729⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2901 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,Z4006,Z957,Z957⟩,Z1569,Z2311⟩,⟨⟨Z447,Z3317,Z447,Z447⟩,⟨Z1105,Z4117,Z1105,Z1105⟩,Z1715,(R u112 Z2473 112)⟩,⟨⟨Z622,Z3603,Z622,Z622⟩,(R (R Z1294 u58 58) u154 154),Z1880,(R Z2617 u179 179)⟩,⟨⟨(R u1 Z795 1),Z3918,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R u57 Z2072 57),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2796,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3946,Z854,Z854⟩,Z1502,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 Z309 71),(R u121 (R u107 Z3037 107) 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4036,Z1001,Z1001⟩,Z1617,(R u112 Z2359 112)⟩,⟨⟨(R Z496 u43 43),Z3384,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1153 71),Z1752,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3742,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1376 27),(R u6 Z1923 6),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2836 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3968,Z886,Z886⟩,Z1523,Z2223⟩,⟨⟨(R u1 Z370 1),(R Z3210 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z4061,Z1041,Z1041⟩,Z1639,Z2398⟩,⟨⟨(R Z553 u140 140),Z3446,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u120 Z1204 120),(R Z1820 u164 164),Z2554⟩,⟨⟨(R u71 Z714 71),Z3821,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 Z1393 60),(R u7 Z1967 7),Z2703⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2889 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3990,Z921,Z921⟩,Z1543,Z2277⟩,⟨⟨Z421,(R Z3261 u125 125),Z421,Z421⟩,⟨(R u6 Z1076 6),Z4097,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1685 65),(R u107 Z2425 107)⟩,⟨⟨Z599,Z3521,Z599,Z599⟩,(R u121 Z1260 121),Z1849,(R Z2588 u122 122)⟩,⟨⟨(R Z763 u48 48),Z3904,(R Z763 u48 48),(R Z763 u48 48)⟩,(R (R Z1452 u61 61) u157 157),Z2005,Z2738⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2905 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z973 u148 148),Z4014,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1581 u91 91),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,(R u112 Z2479 112)⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,Z1312,Z1886,Z2623⟩,⟨⟨(R u1 Z804 1),Z3926,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1482,(R Z2086 u43 43),(R Z2776 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2783 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z814 u145 145),Z3935,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1487,Z2128⟩,⟨⟨(R u7 Z287 7),(R u120 Z2910 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z4020,Z980,Z980⟩,(R Z1586 u91 91),Z2336⟩,⟨⟨Z463,Z3328,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4147,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1730,(R u112 Z2485 112)⟩,⟨⟨(R u6 Z644 6),Z3651,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1321 u122 122),(R Z1900 u69 69),Z2643⟩⟩,⟨⟨⟨Z35,Z2818,Z35,Z35⟩,⟨Z866,Z3953,Z866,Z866⟩,Z1510,(R u107 Z2202 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z4043,Z1019,Z1019⟩,Z1624,Z2365⟩,⟨⟨(R Z521 u91 91),Z3412,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1168,Z1775,(R u121 Z2523 121)⟩,⟨⟨Z682,Z3753,Z682,Z682⟩,(R u60 (R u27 Z1382 27) 60),(R u70 Z1940 70),Z2676⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2841 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3977,Z896,Z896⟩,Z1530,(R u112 (R u107 Z2250 107) 112)⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),(R u112 Z2412 112)⟩,⟨⟨Z565,Z3475,Z565,Z565⟩,(R u57 Z1223 57),(R Z1825 u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,(R u7 Z1976 7),Z2712⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2894 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z945 u91 91),Z3997,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1549,Z2289⟩,⟨⟨Z433,(R u120 (R u112 Z3298 112) 120),Z433,Z433⟩,⟨(R u70 Z1093 70),Z4106,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1698,(R u112 Z2466 112)⟩,⟨⟨Z609,Z3546,Z609,Z609⟩,Z1275,Z1860,Z2594⟩,⟨⟨(R u112 Z775 112),Z3911,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1462,(R u120 Z2043 120),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3939,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u7 Z295 7),(R u57 Z2928 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z989,Z4026,Z989,Z989⟩,(R (R Z1609 u64 64) u160 160),Z2348⟩,⟨⟨Z472,Z3372,Z472,Z472⟩,⟨(R u71 Z1139 71),Z4153,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1741,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z651 6),Z3668,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1339 27),(R Z1904 u69 69),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3957,Z873,Z873⟩,Z1514,(R u107 Z2214 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3199,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1028 u5 5),Z4050,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1630,(R u112 Z2369 112)⟩,⟨⟨Z534,Z3422,Z534,Z534⟩,Z1191,(R u107 Z1783 107),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z694 7),Z3757,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1386,(R u70 Z1947 70),Z2683⟩⟩,⟨⟨⟨Z162,Z2846,Z162,Z162⟩,⟨Z902,Z3981,Z902,Z902⟩,Z1534,(R u112 (R u107 Z2256 107) 112)⟩,⟨⟨(R u65 Z396 65),Z3247,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1659 1),(R u112 Z2416 112)⟩,⟨⟨Z576,Z3495,Z576,Z576⟩,(R u57 (R u27 Z1231 27) 57),Z1833,Z2571⟩,⟨⟨(R u71 Z732 71),Z3897,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1425 u91 91) u124 124),(R u71 Z1994 71),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2898 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z4003,Z951,Z951⟩,Z1562,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z442,(R u120 Z3305 120),Z442,Z442⟩,⟨(R u70 Z1100 70),Z4112,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,(R u112 Z2470 112)⟩,⟨⟨Z616,Z3598,Z616,Z616⟩,(R (R Z1291 u58 58) u154 154),(R Z1874 u5 5),Z2613⟩,⟨⟨(R u112 Z784 112),Z3915,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1475,(R u120 (R u112 Z2051 112) 120),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2792 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z846,Z3943,Z846,Z846⟩,Z1497,Z2161⟩,⟨⟨(R u71 Z302 71),(R u121 Z2943 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z4032,Z998,Z998⟩,Z1614,(R u112 Z2356 112)⟩,⟨⟨(R u27 Z477 27),Z3378,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1148 71),Z4161,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1745,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3691,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u6 Z1915 6),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2833 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z3965,Z880,Z880⟩,Z1519,(R u107 (R Z2220 u105 105) 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z4056,Z1035,Z1035⟩,Z1636,Z2380⟩,⟨⟨(R Z550 u140 140),Z3441,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u120 Z1198 120),Z1795,Z2548⟩,⟨⟨(R u7 Z701 7),Z3817,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u60 Z1390 60),Z1952,(R u120 Z2692 120)⟩⟩,⟨⟨⟨Z188,(R u120 Z2886 120),Z188,Z188⟩,⟨(R u27 Z909 27),Z3987,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u27 Z1539 27),Z2264⟩,⟨⟨(R u65 Z408 65),(R Z3258 u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1071 6),Z4093,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),(R u107 Z2421 107)⟩,⟨⟨Z580,Z3505,Z580,Z580⟩,(R u121 Z1249 121),Z1846,Z2580⟩,⟨⟨Z745,Z3901,Z745,Z745⟩,Z1431,(R u71 Z2002 71),Z2732⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2902 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z958,Z4011,Z958,Z958⟩,Z1570,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z448,Z3318,Z448,Z448⟩,⟨Z1110,Z4118,Z1110,Z1110⟩,Z1716,(R u112 Z2474 112)⟩,⟨⟨Z625,Z3613,Z625,Z625⟩,(R (R Z1295 u58 58) u154 154),Z1881,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3921,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),(R u57 Z2074 57),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3947,Z856,Z856⟩,Z1505,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z310 71),(R u121 (R u107 Z3039 107) 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4037,Z1002,Z1002⟩,Z1618,Z2360⟩,⟨⟨Z501,Z3385,Z501,Z501⟩,(R u71 Z1155 71),Z1758,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3746,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1378 27),(R u6 Z1924 6),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2837 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3969,Z889,Z889⟩,Z1525,(R u60 Z2237 60)⟩,⟨⟨(R u1 Z373 1),Z3211,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z4062,Z1043,Z1043⟩,Z1640,(R (R Z2404 u43 43) u48 48)⟩,⟨⟨Z554,Z3469,Z554,Z554⟩,(R u120 Z1207 120),(R Z1821 u164 164),Z2560⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1394 60),(R u7 Z1968 7),Z2704⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2890 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3991,Z925,Z925⟩,Z1544,Z2278⟩,⟨⟨Z424,(R Z3263 u125 125),Z424,Z424⟩,⟨(R u6 Z1077 6),Z4100,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1687 u105 105),(R u107 Z2427 107)⟩,⟨⟨(R Z601 u5 5),Z3522,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1261 121),Z1850,(R Z2589 u122 122)⟩,⟨⟨Z768,Z3905,Z768,Z768⟩,(R (R Z1453 u61 61) u157 157),Z2011,Z2742⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2906 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u148 148),Z4015,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1582 u91 91),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z454,Z3323,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4134,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,(R u112 Z2480 112)⟩,⟨⟨(R u6 Z635 6),Z3641,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1317 u122 122),Z1889,Z2632⟩,⟨⟨(R u1 Z806 1),Z3927,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1483,Z2117,(R Z2777 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2784,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3936,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,Z2135⟩,⟨⟨(R u7 Z292 7),(R u120 Z2911 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z982,Z4021,Z982,Z982⟩,Z1587,Z2337⟩,⟨⟨Z466,Z3351,Z466,Z466⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1731,(R u112 Z2486 112)⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1333 27),(R Z1901 u69 69),Z2644⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2819,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3954,Z868,Z868⟩,Z1511,(R u107 Z2205 107)⟩,⟨⟨Z315,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z315,Z315⟩,⟨Z1022,Z4046,Z1022,Z1022⟩,Z1625,(R u112 Z2366 112)⟩,⟨⟨Z527,Z3413,Z527,Z527⟩,Z1174,(R u107 Z1777 107),(R u121 Z2525 121)⟩,⟨⟨Z686,Z3754,Z686,Z686⟩,(R u27 Z1383 27),(R u70 Z1941 70),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2843,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z3978,Z897,Z897⟩,Z1531,(R u107 Z2251 107)⟩,⟨⟨(R u1 Z383 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z4083,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1653 1),(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨Z569,Z3488,Z569,Z569⟩,(R u57 Z1225 57),Z1826,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R u7 Z1977 7),Z2713⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2895 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u91 91),Z3998,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1550,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z434,(R u120 Z3299 120),Z434,Z434⟩,⟨(R u70 Z1095 70),Z4107,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1699,(R u112 Z2467 112)⟩,⟨⟨Z610,Z3547,Z610,Z610⟩,Z1277,Z1863,Z2601⟩,⟨⟨Z777,Z3912,Z777,Z777⟩,Z1465,(R u120 (R u112 Z2045 112) 120),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2788,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3940,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1493,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u7 Z296 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z4027,Z990,Z990⟩,(R (R Z1610 u64 64) u160 160),(R Z2351 u48 48)⟩,⟨⟨Z473,Z3373,Z473,Z473⟩,⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1742,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z1905,(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2824,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3958,Z875,Z875⟩,Z1516,(R u107 (R Z2217 u105 105) 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3204,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1031,Z4051,Z1031,Z1031⟩,Z1633,(R u112 Z2371 112)⟩,⟨⟨Z537,Z3424,Z537,Z537⟩,(R u120 Z1193 120),Z1784,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z695 7),Z3810,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u70 Z1949 70),(R u120 Z2685 120)⟩⟩,⟨⟨⟨Z163,Z2849,Z163,Z163⟩,⟨(R u27 Z903 27),Z3982,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1535 27),(R u107 Z2258 107)⟩,⟨⟨(R u65 Z399 65),Z3255,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z4089,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1661 u161 161),(R u112 Z2418 112)⟩,⟨⟨Z577,Z3498,Z577,Z577⟩,(R u57 (R u27 Z1232 27) 57),Z1837,Z2573⟩,⟨⟨Z735,Z3898,Z735,Z735⟩,(R (R Z1426 u91 91) u124 124),(R u71 Z1997 71),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2899 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z4004,Z952,Z952⟩,Z1563,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z443,(R u112 Z3306 112),Z443,Z443⟩,⟨(R u70 Z1102 70),Z4114,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,(R u112 Z2471 112)⟩,⟨⟨Z618,Z3599,Z618,Z618⟩,(R (R Z1292 u58 58) u154 154),(R Z1875 u5 5),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z786,Z3916,Z786,Z786⟩,(R Z1476 u125 125),(R u120 (R u112 Z2054 112) 120),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2793 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3944,Z847,Z847⟩,Z1499,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z303 71),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z4034,Z999,Z999⟩,Z1615,(R u112 Z2357 112)⟩,⟨⟨(R u27 Z480 27),Z3380,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1150 71),Z4167,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u6 Z1918 6),(R u60 Z2656 60)⟩⟩,⟨⟨⟨Z88,(R u120 Z2834 120),Z88,Z88⟩,⟨Z882,Z3966,Z882,Z882⟩,Z1520,(R u107 Z2221 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3208 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z4057,Z1037,Z1037⟩,Z1637,Z2382⟩,⟨⟨(R Z551 u140 140),Z3443,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1200,Z1799,Z2551⟩,⟨⟨(R u7 Z704 7),Z3818,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u60 Z1391 60),Z1958,(R Z2697 u124 124)⟩⟩,⟨⟨⟨Z189,(R u120 Z2887 120),Z189,Z189⟩,⟨(R u27 Z913 27),Z3988,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u27 Z1540 27),(R u112 Z2267 112)⟩,⟨⟨(R u65 Z411 65),(R Z3259 u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1073 6),Z4095,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z590,Z3517,Z590,Z590⟩,(R u121 Z1251 121),Z1847,Z2583⟩,⟨⟨Z751,Z3902,Z751,Z751⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z2003 71),Z2733⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2903 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z4012,Z963,Z963⟩,Z1575,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z450,Z3319,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4121,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1718,(R u112 Z2475 112)⟩,⟨⟨(R Z627 u69 69),Z3632,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1303,Z1883,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z800 1),Z3922,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1480 u125 125),(R u57 Z2081 57),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2804,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3948,Z858,Z858⟩,Z1506,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3158,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4039,Z1003,Z1003⟩,Z1619,Z2361⟩,⟨⟨(R u107 Z504 107),Z3386,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u71 Z1156 71),(R Z1768 u43 43),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z676 70),Z3749,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 (R u27 Z1379 27) 60),(R u6 Z1925 6),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2838 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3970,Z892,Z892⟩,Z1526,Z2238⟩,⟨⟨(R u1 Z376 1),Z3231,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z4077,Z1045,Z1045⟩,(R u1 Z1644 1),(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨Z556,Z3470,Z556,Z556⟩,Z1210,(R Z1822 u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u60 Z1395 60),(R u7 Z1971 7),Z2706⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2891 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z3992,Z928,Z928⟩,(R u27 Z1545 27),Z2280⟩,⟨⟨Z425,(R u120 Z3292 120),Z425,Z425⟩,⟨(R u70 Z1086 70),Z4101,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,(R u112 Z2463 112)⟩,⟨⟨(R Z602 u5 5),Z3524,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1263 u91 91),Z1851,(R Z2591 u122 122)⟩,⟨⟨(R u112 Z769 112),Z3906,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2035 u48 48) u56 56),Z2745⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2907 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u148 148),Z4016,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1583 u91 91),Z2329⟩,⟨⟨Z457,Z3324,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4135,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,(R u112 Z2482 112)⟩,⟨⟨(R u6 Z638 6),Z3642,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1318 u122 122),Z1890,Z2639⟩,⟨⟨(R u1 Z808 1),Z3928,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1484,Z2122,(R u120 Z2780 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438054 ok2438054)
