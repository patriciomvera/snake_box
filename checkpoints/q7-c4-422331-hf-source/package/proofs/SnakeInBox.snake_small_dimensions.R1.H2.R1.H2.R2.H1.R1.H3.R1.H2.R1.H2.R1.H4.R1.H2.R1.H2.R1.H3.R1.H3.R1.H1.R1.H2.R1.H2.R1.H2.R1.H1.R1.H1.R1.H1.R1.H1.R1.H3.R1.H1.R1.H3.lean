import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 3288703019) (lf 5839151171) (lf 1957999)) (node (node (lf 927837191354318982) (lf 17046741118) (lf 927837191354318982) (lf 927837191354318982)) (lf 12349513876) (lf 12765570287405265141786) (lf 25233924184)) (node (node (lf 101715631349911) (lf 125354526933016) (lf 101715631349911) (lf 101715631349911)) (lf 175926021685296) (lf 123710025179297) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 15705309290) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 50032947060803) (lf 136904835899593) (lf 3522869))) (node (node (node (lf 303109) (lf 3539321) (lf 303109) (lf 303109)) (lf 3288719399) (lf 12617996333166656897094) (lf 16175194287)) (node (node (lf 10134659219) (lf 1835143) (lf 10134659219) (lf 10134659219)) (lf 11584825526706189451290) (lf 123709890977997) (lf 208915598770236)) (node (node (lf 102814874558611) (lf 16912449576) (lf 102814874558611) (lf 102814874558611)) (lf 13624729795) (lf 7181459491) (lf 3326221)) (node (node (lf 2886000675) (lf 139654083887216) (lf 2886000675) (lf 2886000675)) (lf 7315497035) (lf 131407411962059) (lf 3506497))) (node (node (node (lf 684626317392527492) (lf 1105925) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819226791) (lf 66526426767385) (lf 13577312605488510795824)) (node (node (lf 12147957909) (lf 1187880) (lf 12147957909) (lf 12147957909)) (lf 4094074909) (lf 1826911) (lf 141304358887647)) (node (node (lf 6241394717) (lf 15033909306) (lf 6241394717) (lf 6241394717)) (lf 8412634141899923931268) (lf 13134568224772871192612) (lf 3162395)) (node (lf 1368103) (lf 5436465227) (lf 68726792478765) (lf 3473751))) (node (node (node (lf 253969) (lf 14362386518) (lf 253969) (lf 253969)) (lf 3959857203) (lf 16711884953) (lf 811059)) (node (node (lf 711652314142883974) (lf 15704662122) (lf 711652314142883974) (lf 711652314142883974)) (lf 8523341883) (lf 140202833862863) (lf 141304358969569)) (node (node (lf 2080595991) (lf 119861129461846) (lf 2080595991) (lf 2080595991)) (lf 48933703852041) (lf 15235342503) (lf 3408169)) (node (lf 10994736874783114616866) (lf 16040845519) (lf 130307900350637) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 14832836805) (lf 69826572574799)) (node (node (lf 401425) (lf 10201653272) (lf 401425) (lf 401425)) (lf 170428463464470) (lf 122610245001371) (lf 136905775456441)) (node (node (lf 7969822190145161576596) (lf 138548666662936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 175925887369248) (lf 141302345474209) (lf 3416479)) (node (node (lf 10625473221738958618640) (lf 17047486590) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12175328513094859710530) (lf 61030211084331) (lf 3473719))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (lf 4228243499) (lf 12617996332616565440534) (lf 16040943823)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 12752216234) (lf 16980353243) (lf 17181941996)) (node (node (lf 120407194820755) (lf 117659824472116) (lf 120407194820755) (lf 120407194820755)) (lf 42336097181763) (lf 15369789635) (lf 3260687)) (node (lf 15235113123) (lf 7315497029) (lf 1071986469458493610) (lf 3178821))) (node (node (node (lf 630801) (lf 1187973) (lf 630801) (lf 630801)) (lf 1450033) (lf 14564384921) (lf 141303419347177)) (node (node (lf 1677910035) (lf 12483436602) (lf 1677910035) (lf 1677910035)) (lf 68723570810925) (lf 69825364451407) (lf 140204310388927)) (node (node (lf 85837127663781805736280084) (lf 136351925076026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 13490512067) (lf 130307766132933) (lf 3490077)) (node (lf 11745419427) (lf 6375989319) (lf 68727060930637) (lf 3391835))) (node (node (node (lf 385055) (lf 1835141) (lf 385055) (lf 385055)) (lf 417827) (lf 9150593986187843141784) (lf 2015458)) (node (node (lf 1253401) (lf 16644186232) (lf 1253401) (lf 1253401)) (lf 8523341855) (lf 122610245099679) (lf 141304224686305)) (node (node (lf 6375596055) (lf 131955757547606) (lf 6375596055) (lf 6375596055)) (lf 128106595147973) (lf 1071984269831225510) (lf 3162411)) (node (lf 102815948431523) (lf 62127843418185) (lf 132507057823949) (lf 3457387)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 14765719748) (lf 13503521126143666798638)) (node (node (lf 1450129) (lf 12080701492) (lf 1450129) (lf 1450129)) (lf 12416614552) (lf 120960977551514) (lf 136904835801273)) (node (node (lf 1269787) (lf 13422362664) (lf 1269787) (lf 1269787)) (lf 5570601027) (lf 9445746397716005126304) (lf 3547567)) (node (node (lf 1008894837821505680) (lf 138553766936676) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 129207314784459) (lf 61030076801067) (lf 3391803))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (lf 7449600047) (lf 999917878962077846) (lf 17114718415)) (node (node (lf 29139004497941) (lf 16644104312) (lf 29139004497941) (lf 29139004497941)) (lf 104466155389082) (lf 15101305037) (lf 2089087)) (node (node (lf 981871590655615122) (lf 128654940913716) (lf 981871590655615122) (lf 981871590655615122)) (lf 11953832472922519257092) (lf 1859747) (lf 3277077)) (node (lf 55528894275619) (lf 14832738507) (lf 62129722712165) (lf 3424585))) (node (node (node (lf 9887797121271134814212) (lf 1089576) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62125695672361) (lf 136903762043081) (lf 141303419314353)) (node (node (lf 5838675991) (lf 14362484822) (lf 5838675991) (lf 5838675991)) (lf 8523341883) (lf 12913148743045081579550) (lf 1153061708850118846)) (node (node (lf 10805813397) (lf 119860189937736) (lf 10805813397) (lf 10805813397)) (lf 13893165251) (lf 129757741859012) (lf 3178789)) (node (lf 1333091880732508196) (lf 14027448523) (lf 110016382146554406048989228) (lf 3162463))) (node (node (node (lf 1433745) (lf 15704563818) (lf 1433745) (lf 1433745)) (lf 33538661834789) (lf 51133398278219) (lf 2089207)) (node (node (lf 48930482233367) (lf 17046839422) (lf 48930482233367) (lf 48930482233367)) (lf 139650796044462) (lf 140202699579551) (lf 1157564759124345056)) (node (node (lf 12819112095) (lf 15034171482) (lf 12819112095) (lf 12819112095)) (lf 128106595131529) (lf 16175145189) (lf 3522861)) (node (lf 129204361715875) (lf 132505178595529) (lf 139104127590605) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3424633) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 14765555860) (lf 132507192090831)) (node (node (lf 3422724115) (lf 14362001415) (lf 3422724115) (lf 3422724115)) (lf 34638576115739) (lf 68725718605853) (lf 1121531562716496056)) (node (node (lf 10404224882845128286226) (lf 15301640232) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 97322144410151951708749891) (lf 7181475939) (lf 3195149)) (node (node (lf 2617548835) (lf 138554169589866) (lf 2617548835) (lf 2617548835)) (lf 129207314768067) (lf 13355929156955920744490) (lf 3375425))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 1777753) (lf 62129856946225)) (node (node (lf 10268876947) (lf 17046757502) (lf 10268876947) (lf 10268876947)) (lf 33539064504349) (lf 139103322218653) (lf 210015244501054)) (node (node (lf 1946378261) (lf 139650057355316) (lf 1946378261) (lf 1946378261)) (lf 15369543875) (lf 59930162520101) (lf 3424537)) (node (lf 55528894341157) (lf 15906513101) (lf 68726792478821) (lf 3211601))) (node (node (node (lf 1417373) (lf 12483338298) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 16711950553) (lf 9445818464107209818288)) (node (node (lf 84023517438318590189256710) (lf 1835153) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8523341871) (lf 123710025195679) (lf 141304359002361)) (node (node (lf 1302559) (lf 131954818023496) (lf 1302559) (lf 1302559)) (lf 1646665) (lf 15638225063) (lf 3227943)) (node (lf 1400875) (lf 14966972619) (lf 132507057873101) (lf 3342691))) (node (node (node (lf 1695879) (lf 16644087928) (lf 1695879) (lf 1695879)) (lf 11363464594523139899412) (lf 52232909840411) (lf 25233924184)) (node (node (lf 10330573011789929414664) (lf 109961363914776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1144019321196232862) (lf 9371950412022486253726) (lf 3187075)) (node (node (lf 14966579355) (lf 136354072559706) (lf 14966579355) (lf 14966579355)) (lf 8560262138234951729288) (lf 16175145161) (lf 3391797)) (node (lf 1053937981860438178) (lf 8265082710607389065360) (lf 8855504637150434525356) (lf 3375473))))) (node (node (node (node (node (lf 548899) (lf 3506545) (lf 548899) (lf 548899)) (lf 3020251173) (lf 5839151123) (lf 69826572574827)) (node (node (lf 1187857) (lf 1187847) (lf 1187857) (lf 1187857)) (lf 1482900) (lf 122610379350219) (lf 141303956300009)) (node (node (lf 88520954912905) (lf 128653061865496) (lf 88520954912905) (lf 88520954912905)) (lf 175926021685280) (lf 141302345490641) (lf 3293443)) (node (node (lf 1318945) (lf 16107962480) (lf 1318945) (lf 1318945)) (lf 58829979623499) (lf 136905372803273) (lf 3359031))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (lf 4228259887) (lf 12617996333166656897046) (lf 140203907735759)) (node (node (lf 10403094675) (lf 15301640199) (lf 10403094675) (lf 10403094675)) (lf 11584834533905444192282) (lf 139103322218715) (lf 208915598639164)) (node (node (lf 120407060603027) (lf 17046683688) (lf 120407060603027) (lf 120407060603027)) (lf 15235375299) (lf 13060772240729089523746) (lf 3162383)) (node (node (lf 3422871587) (lf 138555109113976) (lf 3422871587) (lf 3422871587)) (lf 5436448837) (lf 131407411962027) (lf 3522881))) (node (node (node (lf 900799099506311300) (lf 1089543) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040452263) (lf 15101272279) (lf 1657386792661942320)) (node (node (lf 12147990677) (lf 12080021521) (lf 12147990677) (lf 12147990677)) (lf 8389107765) (lf 52232909938767) (lf 141304358887615)) (node (node (lf 4093878293) (lf 125356808634426) (lf 4093878293) (lf 4093878293)) (lf 1630279) (lf 1603340847750348836) (lf 3195163)) (node (lf 2751782947) (lf 5436465223) (lf 68727060930661) (lf 3490135))) (node (node (node (lf 385041) (lf 14630469637) (lf 385041) (lf 385041)) (lf 3557187619) (lf 136904298930377) (lf 679987)) (node (node (lf 963853893275631750) (lf 16107044881) (lf 963853893275631750) (lf 963853893275631750)) (lf 69823216705583) (lf 140202833862815) (lf 141304358904033)) (node (node (lf 4228112411) (lf 15034138710) (lf 4228112411) (lf 4228112411)) (lf 12101460469257547055112) (lf 16040648871) (lf 3424553)) (node (lf 10994736881380318601250) (lf 8781650092566125297862) (lf 139104127639757) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 14832836757) (lf 69826572574767)) (node (node (lf 663569) (lf 327687) (lf 663569) (lf 663569)) (lf 170427658059798) (lf 122060556427466) (lf 141303956185305)) (node (node (lf 7969822186296669536392) (lf 139648178307096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1597507) (lf 9445746397716005191888) (lf 3449251)) (node (node (lf 123705863954585) (lf 128658162139236) (lf 123705863954585) (lf 123705863954585)) (lf 120410416455883) (lf 59930565173323) (lf 3506487))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 122610110881991) (lf 16040943791)) (node (node (lf 15944596496403) (lf 16107044871) (lf 15944596496403) (lf 15944596496403)) (lf 12752216218) (lf 14832853149) (lf 17181941980)) (node (node (lf 120409073901723) (lf 119858847760436) (lf 120409073901723) (lf 120409073901723)) (lf 55530236715075) (lf 15369789603) (lf 3293455)) (node (lf 124256223805603) (lf 7315628109) (lf 1062978719843958954) (lf 3195205))) (node (node (node (lf 368669) (lf 10200743941) (lf 368669) (lf 368669)) (lf 3288719401) (lf 123709622509769) (lf 141303419347153)) (node (node (lf 47830433718291) (lf 13422362641) (lf 47830433718291) (lf 47830433718291)) (lf 68723570810909) (lf 69825364451359) (lf 140204310257855)) (node (node (lf 10805813403) (lf 138550948364346) (lf 10805813403) (lf 10805813403)) (lf 118211393167559) (lf 1062977070778040516) (lf 3178785)) (node (lf 95668720124038) (lf 7449731143) (lf 68727060930605) (lf 3490139))) (node (node (node (lf 647199) (lf 15301640197) (lf 647199) (lf 647199)) (lf 417811) (lf 1794139) (lf 17114800375)) (node (node (lf 18143619768341) (lf 16912449553) (lf 18143619768341) (lf 18143619768341)) (lf 140200551866543) (lf 140202699612367) (lf 141303956250849)) (node (node (lf 6375858207) (lf 136353804124246) (lf 6375858207) (lf 6375858207)) (lf 119311039013061) (lf 1108013066850189478) (lf 3195179)) (node (lf 129204227498147) (lf 12396576851988690042896) (lf 132507057823917) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 90673421238059478307651620) (lf 120960776175764) (lf 13503584176538449985582)) (node (node (lf 1712273) (lf 12482723847) (lf 1712273) (lf 1712273)) (lf 16644513972) (lf 122060489179290) (lf 1153058410315186392)) (node (node (lf 50029725442067) (lf 14362001448) (lf 50029725442067) (lf 50029725442067)) (lf 6644342851) (lf 9445746397715736690848) (lf 3383707)) (node (node (lf 1008894837821472912) (lf 139653278580836) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 120410416439491) (lf 13355938164705535475786) (lf 3440955))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (lf 11879702699) (lf 1108007568621101206) (lf 17114718383)) (node (node (lf 10182728842672787832836) (lf 16912449543) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4094124085) (lf 16980386013) (lf 69826438225983)) (node (node (lf 981886983818403986) (lf 131953475846196) (lf 981886983818403986) (lf 981886983818403986)) (lf 13490495683) (lf 15772442819) (lf 3277079)) (node (lf 29140078370853) (lf 15906480331) (lf 68727060930667) (lf 3457353))) (node (node (node (lf 1286289) (lf 12080021509) (lf 1286289) (lf 1286289)) (lf 7583703085) (lf 119311441666201) (lf 9445818464107210014928)) (node (node (lf 47830836371475) (lf 14630469649) (lf 47830836371475) (lf 47830836371475)) (lf 516143) (lf 123710025195735) (lf 1153061708849987774)) (node (node (lf 14832378013) (lf 15034024008) (lf 14832378013) (lf 14832378013)) (lf 14430036163) (lf 129757943210180) (lf 3227941)) (node (lf 1333088032240467976) (lf 14027448519) (lf 110016824881924623630434348) (lf 3318163))) (node (node (node (lf 1695889) (lf 16107044869) (lf 1695889) (lf 1695889)) (lf 1387141674136125476) (lf 51133398278171) (lf 17114783959)) (node (node (lf 48930482233365) (lf 10200875032) (lf 48930482233365) (lf 48930482233365)) (lf 139650796044446) (lf 8265145767599913156766) (lf 1157564758855909600)) (node (node (lf 14966595743) (lf 125358956118106) (lf 14966595743) (lf 14966595743)) (lf 8560262142083443769540) (lf 16712016101) (lf 3178801)) (node (lf 129205167055019) (lf 132505178579145) (lf 139104127590573) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (lf 129754184655018) (lf 120960776175764) (lf 132507192090799)) (node (node (lf 5570207763) (lf 14362402902) (lf 5570207763) (lf 5570207763)) (lf 11584834534455804051498) (lf 1567303803656044572) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 15704342568) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13356277955) (lf 6778806339) (lf 3244301)) (node (node (lf 2885984291) (lf 139653681234026) (lf 2885984291) (lf 2885984291)) (lf 981897982156300482) (lf 131407546245323) (lf 3408193))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 66526426882121) (lf 1657386792662171728)) (node (node (lf 10537312403) (lf 10200743953) (lf 10537312403) (lf 10537312403)) (lf 68723570860085) (lf 16980353229) (lf 1720444884026638398)) (node (node (lf 6241361947) (lf 109963645616186) (lf 6241361947) (lf 6241361947)) (lf 13758963909) (lf 1603340847750594628) (lf 3473689)) (node (lf 88253503491431971867082756) (lf 14832738501) (lf 59930565189709) (lf 3342673))) (node (node (node (lf 1679517) (lf 13422362629) (lf 1679517) (lf 1679517)) (lf 97318457409680) (lf 15101272217) (lf 9445818464106941382832)) (node (node (lf 118207768879251) (lf 15301640209) (lf 118207768879251) (lf 118207768879251)) (lf 8523341855) (lf 123710025162959) (lf 141304359002353)) (node (node (lf 2214846487) (lf 136352864600136) (lf 2214846487) (lf 2214846487)) (lf 44535120453701) (lf 16577847529) (lf 3309863)) (node (lf 58827831894059) (lf 16040714443) (lf 132507057873069) (lf 3375461))) (node (node (node (lf 1433759) (lf 16912449541) (lf 1433759) (lf 1433759)) (lf 1387141674136010772) (lf 12765570287955625001034) (lf 3080313)) (node (node (lf 10330573015638421454856) (lf 117657945423896) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4228358193) (lf 141302345490653) (lf 3195139)) (node (node (lf 12819095703) (lf 138553095848026) (lf 12819095703) (lf 12819095703)) (lf 8560262142083443769480) (lf 16712016073) (lf 3424565)) (node (lf 1053944579064430763) (lf 8855378520966094717072) (lf 9298240007368015970476) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234859) (lf 6107586627) (lf 62129856929871)) (node (node (lf 139273) (lf 1105937) (lf 139273) (lf 139273)) (lf 4228177943) (lf 122610379350171) (lf 141303956299993)) (node (node (lf 6789122479188201341064) (lf 131951596797976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1441185969645944864) (lf 141302345474265) (lf 3326211)) (node (node (lf 2214846489) (lf 16644833400) (lf 2214846489) (lf 2214846489)) (lf 58829979639883) (lf 1117024664621449416) (lf 3408183))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (lf 7449485359) (lf 12617969311018801217558) (lf 140203907735727)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 105015911211163) (lf 123709890977949) (lf 1711436585126035516)) (node (node (lf 120409073885339) (lf 102266661453876) (lf 120409073885339) (lf 120409073885339)) (lf 1017924579749298371) (lf 1876195) (lf 3211535)) (node (node (lf 6644129827) (lf 139654620758136) (lf 6644129827) (lf 6644129827)) (lf 6241787981) (lf 1071986469458690250) (lf 3547567))) (node (node (node (lf 237585) (lf 1187845) (lf 237585) (lf 237585)) (lf 16040583343) (lf 14564384969) (lf 1657386792527724592)) (node (node (lf 6641530511650192507012) (lf 12080783412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8389107757) (lf 69825364451415) (lf 141304358756543)) (node (node (lf 6241361941) (lf 128655343566906) (lf 6241361941) (lf 6241361941)) (lf 47833655337027) (lf 128108474425541) (lf 3244315)) (node (lf 3154452519) (lf 6376005711) (lf 62129722662989) (lf 3539287))) (node (node (node (lf 647185) (lf 14630821978) (lf 647185) (lf 647185)) (lf 3557187603) (lf 136904298930329) (lf 203416228479026)) (node (node (lf 963857191877664902) (lf 16107315312) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823216705567) (lf 122610245099727) (lf 141304224751857)) (node (node (lf 6375596059) (lf 125358687682646) (lf 6375596059) (lf 6375596059)) (lf 12101460473106039095304) (lf 1108016365787955398) (lf 3457321)) (node (lf 102816082665643) (lf 1712209) (lf 139104127639725) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 14564237461) (lf 69826438324303)) (node (node (lf 1187977) (lf 1105960) (lf 1187977) (lf 1187977)) (lf 170428463366166) (lf 122060556427418) (lf 141303956185273)) (node (node (lf 7969822190145161576584) (lf 12080021544) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4765294659) (lf 8302034753247350751392) (lf 3482023)) (node (node (lf 123705863938201) (lf 131956697071716) (lf 123705863938201) (lf 123705863938201)) (lf 129206509478091) (lf 59930565173291) (lf 3522871))) (node (node (node (lf 73735) (lf 3441021) (lf 73735) (lf 73735)) (lf 4228243495) (lf 122609976533143) (lf 140203773485263)) (node (node (lf 29138736029715) (lf 16107233392) (lf 29138736029715) (lf 29138736029715)) (lf 104466155389082) (lf 139103053766861) (lf 16980476124)) (node (node (lf 120409073868947) (lf 15033860148) (lf 120409073868947) (lf 120409073868947)) (lf 55530505150531) (lf 1925347) (lf 3326223)) (node (lf 29139809902627) (lf 14027432139) (lf 1071985919098699946) (lf 3227973))) (node (node (node (lf 630813) (lf 10201636888) (lf 630813) (lf 630813)) (lf 7583703087) (lf 136904298930391) (lf 141303419347121)) (node (node (lf 2080579607) (lf 13422960712) (lf 2080579607) (lf 2080579607)) (lf 1564735) (lf 69825364418639) (lf 140203773386943)) (node (node (lf 10537361557) (lf 139650460008506) (lf 10537361557) (lf 10537361557)) (lf 13893181639) (lf 129757943210210) (lf 3211553)) (node (lf 26940786663461) (lf 7449862223) (lf 68726792429645) (lf 3277149))) (node (node (node (lf 9961593105864873607174) (lf 15301910628) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 52233044189259) (lf 2040055)) (node (node (lf 13745439023113) (lf 16912621692) (lf 13745439023113) (lf 13745439023113)) (lf 140200551866527) (lf 140202699612319) (lf 1157564759124410608)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 128107132035269) (lf 1108016365787725990) (lf 3244331)) (node (lf 129205167038635) (lf 12396716465226540220432) (lf 139104396091597) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 14765719700) (lf 16175194347)) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (lf 16644513944) (lf 1810525) (lf 1153058410315186360)) (node (node (lf 50031738724379) (lf 14630469672) (lf 50031738724379) (lf 50031738724379)) (lf 6644359235) (lf 9445746396616225063072) (lf 3227913)) (node (node (lf 1008894837687255184) (lf 131957099724906) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 129206509461699) (lf 13355938164705535475754) (lf 3522875))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 1108004270018969750) (lf 9372026984762365821102)) (node (node (lf 10182836931262867980292) (lf 16912539772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8389107771) (lf 15101304989) (lf 210015244632158)) (node (node (lf 1286173) (lf 136351522422836) (lf 1286173) (lf 1286173)) (lf 13758931139) (lf 15772442787) (lf 3375385)) (node (lf 55528357437477) (lf 14027432133) (lf 62129722712141) (lf 3342667))) (node (node (node (lf 1417361) (lf 12080685108) (lf 1417361) (lf 1417361)) (lf 7583703081) (lf 136903762043033) (lf 9445818464107210014896)) (node (node (lf 5838659603) (lf 14630920282) (lf 5838659603) (lf 5838659603)) (lf 516127) (lf 123710025195727) (lf 1153061708313116862)) (node (node (lf 14832345237) (lf 125357748158536) (lf 14832345237) (lf 14832345237)) (lf 14430101703) (lf 16040927459) (lf 3309861)) (node (lf 1333091880732508168) (lf 14966989007) (lf 132507057873125) (lf 3342687))) (node (node (node (lf 1302663) (lf 16107217008) (lf 1302663) (lf 1302663)) (lf 1387141674136125460) (lf 52232909905995) (lf 2023639)) (node (node (lf 10330320810210796666888) (lf 98966247473176) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1144019321196232862) (lf 9371954918371161129118) (lf 1157563659344281824)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 7969930299079227113608) (lf 15638241481) (lf 3260721)) (node (lf 129205167022243) (lf 132506252353741) (lf 9298240007368016167116) (lf 3309935)))) (node (node (node (node (lf 73733) (lf 3473785) (lf 73733) (lf 73733)) (lf 1433647) (lf 1761367) (lf 17114734831)) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (lf 11584834534455804051482) (lf 1567320846287601692) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 16107044904) (lf 102815008792731) (lf 102815008792731)) (lf 13624713411) (lf 6778806307) (lf 3260685)) (node (node (lf 3422855203) (lf 136355548954736) (lf 3422855203) (lf 3422855203)) (lf 1053955576194228418) (lf 130307900334251) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 48934106505241) (lf 1657386792662171696)) (node (node (lf 12147925139) (lf 10201735192) (lf 12147925139) (lf 12147925139)) (lf 68723570860077) (lf 16980353181) (lf 141304358953183)) (node (node (lf 2214830101) (lf 117660227125306) (lf 2214830101) (lf 2214830101)) (lf 15369576645) (lf 1603340847750594596) (lf 3490073)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 59930565189677) (lf 3359063))) (node (node (node (lf 1679533) (lf 13422862408) (lf 1679533) (lf 1679533)) (lf 131953275027600) (lf 16711885001) (lf 9445818463007429755056)) (node (node (lf 118208171548823) (lf 15302008932) (lf 118208171548823) (lf 118208171548823)) (lf 4228341807) (lf 140202833862871) (lf 141304359002337)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 48933703852101) (lf 16577798311) (lf 3326247)) (node (lf 58827831861283) (lf 14966972615) (lf 139104127639781) (lf 3391845))) (node (node (node (lf 1695903) (lf 16912523388) (lf 1695903) (lf 1695903)) (lf 1507509) (lf 12765570287955625000986) (lf 25233924184)) (node (node (lf 10330573015638421438472) (lf 119856968712216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 4228358177) (lf 123710025179345) (lf 3219847)) (node (node (lf 14966579351) (lf 139652607492186) (lf 14966579351) (lf 14966579351)) (lf 8560262142083443753096) (lf 136905372803301) (lf 3473717)) (node (lf 1053944578930204834) (lf 8855446076609906966672) (lf 9298226494919463764140) (lf 3441009))))) (node (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 6107586579) (lf 62129856929839)) (node (node (lf 270353) (lf 1187975) (lf 270353) (lf 270353)) (lf 170428463464486) (lf 121510733373595) (lf 141303956299961)) (node (node (lf 7969714099905612644488) (lf 136349643374616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 175926021586976) (lf 141302345474257) (lf 3350935)) (node (node (lf 2214830105) (lf 16913268860) (lf 2214830105) (lf 2214830105)) (lf 58829979607107) (lf 1925227) (lf 3424567))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (lf 3154468903) (lf 12617996333166656798742) (lf 17114718443)) (node (node (lf 84672462880915) (lf 15704342535) (lf 84672462880915) (lf 84672462880915)) (lf 104466155389082) (lf 14832853197) (lf 140754468831452)) (node (node (lf 102815008776339) (lf 109963242962996) (lf 102815008776339) (lf 102815008776339)) (lf 1613893) (lf 15772459235) (lf 3244303)) (node (node (lf 11476983971) (lf 139654889193596) (lf 11476983971) (lf 11476983971)) (lf 6241755205) (lf 1071986469458690218) (lf 3424579))) (node (node (node (lf 368657) (lf 1089553) (lf 368657) (lf 368657)) (lf 8781505959783715651750) (lf 16711885015) (lf 141303419363561)) (node (node (lf 1237015) (lf 12482723857) (lf 1237015) (lf 1237015)) (lf 8389107741) (lf 52232909938719) (lf 140204310388959)) (node (node (lf 6241624093) (lf 131953878499386) (lf 6241624093) (lf 6241624093)) (lf 47834058006599) (lf 130307497681093) (lf 3277083)) (node (lf 10846892702916925472774) (lf 7449747535) (lf 62129722662957) (lf 3359067))) (node (node (node (lf 385031) (lf 1835013) (lf 385031) (lf 385031)) (lf 483379) (lf 136903761928345) (lf 2023651)) (node (node (lf 963857191810515078) (lf 16643981329) (lf 963857191810515078) (lf 963857191810515078)) (lf 8523341871) (lf 140202699612375) (lf 141304224751841)) (node (node (lf 4228112407) (lf 128657222615126) (lf 4228112407) (lf 4228112407)) (lf 12101460473106039078920) (lf 1108016365787955366) (lf 3522857)) (node (lf 129204361732267) (lf 62127843434569) (lf 139104396091621) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 14832672917) (lf 69826438324271)) (node (node (lf 1319057) (lf 12080021511) (lf 1319057) (lf 1319057)) (lf 136901614280857) (lf 999920078253801626) (lf 141303956054201)) (node (node (lf 7969822190145161560200) (lf 12482723880) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 5033730115) (lf 9445746397716005191840) (lf 3514795)) (node (node (lf 725166411895472272) (lf 136354743648356) (lf 725166411895472272) (lf 725166411895472272)) (lf 129206375243971) (lf 61030076801099) (lf 3359035))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (lf 7449468967) (lf 1108007568621101254) (lf 140203773485231)) (node (node (lf 29139004465171) (lf 16643981319) (lf 29139004465171) (lf 29139004465171)) (lf 12550750362) (lf 139103053766813) (lf 140754468831452)) (node (node (lf 837756402579759250) (lf 125356405981236) (lf 837756402579759250) (lf 837756402579759250)) (lf 55530505183301) (lf 1859779) (lf 3227925)) (node (lf 55528088969251) (lf 13758980293) (lf 1941613) (lf 3375433))) (node (node (node (lf 630829) (lf 327685) (lf 630829) (lf 630829)) (lf 3288703017) (lf 123709622509721) (lf 141303419314385)) (node (node (lf 47830836387863) (lf 14362001425) (lf 47830836387863) (lf 47830836387863)) (lf 516155) (lf 69825364418591) (lf 1153061708850118878)) (node (node (lf 14832345243) (lf 117661166649416) (lf 14832345243) (lf 14832345243)) (lf 14430052551) (lf 127558718603460) (lf 3277089)) (node (lf 26940786663433) (lf 100949364644900102929465414) (lf 68726792429613) (lf 3342685))) (node (node (node (lf 1302673) (lf 15704342533) (lf 1302673) (lf 1302673)) (lf 1482805) (lf 52233044189211) (lf 16712130775)) (node (node (lf 18143619768329) (lf 17046683665) (lf 18143619768329) (lf 18143619768329)) (lf 105015844126878) (lf 140202699579599) (lf 1157564759124410592)) (node (node (lf 10805829783) (lf 139652339056726) (lf 10805829783) (lf 10805829783)) (lf 128107668906181) (lf 1108016365385072806) (lf 3309867)) (node (lf 102816082649251) (lf 123709085573321) (lf 139104396091565) (lf 3162479)))) (node (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 14497120404) (lf 140203907735787)) (node (node (lf 1812111379) (lf 13422878792) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 68725718605901) (lf 1153058410315055288)) (node (node (lf 50031738707987) (lf 1835048) (lf 50031738707987) (lf 50031738707987)) (lf 6644392003) (lf 1859683) (lf 3178765)) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (lf 129207314800843) (lf 13355938164705535279146) (lf 3350935))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 1108007568553853078) (lf 1974385)) (node (node (lf 99516071190675) (lf 17046683655) (lf 99516071190675) (lf 99516071190675)) (lf 33539064504365) (lf 139103322218701) (lf 210015244632126)) (node (node (lf 2214830107) (lf 138550545711156) (lf 2214830107) (lf 2214830107)) (lf 125907840311491) (lf 1876069) (lf 3408153)) (node (lf 55528894308389) (lf 14832771277) (lf 62129722712109) (lf 3359055))) (node (node (node (lf 1679505) (lf 12482723845) (lf 1679505) (lf 1679505)) (lf 91882494582086001678942224) (lf 15101272265) (lf 8892402629997261095088)) (node (node (lf 5838725143) (lf 1835025) (lf 5838725143) (lf 5838725143)) (lf 1040447) (lf 140202833862875) (lf 1148553160883421374)) (node (node (lf 990879889489084564) (lf 128656283091016) (lf 990879889489084564) (lf 990879889489084564)) (lf 7896134315035445444742) (lf 15638225095) (lf 3162407)) (node (lf 1333091880732491784) (lf 13893198023) (lf 139104396091627) (lf 3514795))) (node (node (node (lf 1433735) (lf 16643981317) (lf 1433735) (lf 1433735)) (lf 1387137825643986964) (lf 52232909905947) (lf 2039929)) (node (node (lf 10330573015638421454868) (lf 102264782405656) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 139650795946142) (lf 9371954918370892693662) (lf 3162371)) (node (node (lf 12819095707) (lf 131956025983066) (lf 12819095707) (lf 12819095707)) (lf 8560226109437932765320) (lf 16712081641) (lf 3375413)) (node (lf 837765199746654370) (lf 132506252353737) (lf 9298240007368016167084) (lf 3342703)))) (node (node (node (node (lf 172037) (lf 3506553) (lf 172037) (lf 172037)) (lf 3288719403) (lf 52232641470487) (lf 16175194319)) (node (node (lf 3422740499) (lf 1835015) (lf 3422740499) (lf 3422740499)) (lf 11584834534455803985946) (lf 15101305051) (lf 208915598770268)) (node (node (lf 120407194837147) (lf 16643981352) (lf 120407194837147) (lf 120407194837147)) (lf 15235326147) (lf 7181459523) (lf 3293453)) (node (node (lf 6644080675) (lf 138554572243056) (lf 6644080675) (lf 6644080675)) (lf 1679437) (lf 130307900137643) (lf 3473729))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452267) (lf 66526426882073) (lf 13577312605488510795824)) (node (node (lf 10537345173) (lf 327697) (lf 10537345173) (lf 10537345173)) (lf 4094074925) (lf 9298167940976811278492) (lf 141304358953151)) (node (node (lf 4093911069) (lf 119859250413626) (lf 4093911069) (lf 4093911069)) (lf 15369609413) (lf 1603336999258325028) (lf 3522841)) (node (lf 88255274414894044026257412) (lf 8707854109071898132676) (lf 68726792478797) (lf 3424599))) (node (node (node (lf 918828892453732484) (lf 14362001413) (lf 918828892453732484) (lf 918828892453732484)) (lf 434227) (lf 14564270233) (lf 811091)) (node (node (lf 118208171532435) (lf 15704342545) (lf 118208171532435) (lf 118208171532435)) (lf 4228341791) (lf 123710025162911) (lf 141304358969585)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 44535120437257) (lf 15637995687) (lf 3375401)) (node (lf 10994520702001000833058) (lf 16040714439) (lf 130307900350669) (lf 3424613))) (node (node (node (lf 1695919) (lf 17046683653) (lf 1695919) (lf 1695919)) (lf 12349513876) (lf 12765561280206010400794) (lf 25233924184)) (node (node (lf 88520954929301) (lf 15033630744) (lf 88520954929301) (lf 88520954929301)) (lf 4094042145) (lf 141302345490649) (lf 3227907)) (node (node (lf 14966841503) (lf 15302656100) (lf 14966841503) (lf 14966841503)) (lf 1663051) (lf 132506789388489) (lf 3506485)) (node (lf 1417261) (lf 6107619411) (lf 9298240007367613317292) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c57388e8960f238428c8b05944614f2581c9e90a792c06068842295ff128c3554afd8cfa205457dc713106a2a8a57cc5190a792bde47085af0b7223b420586ac95eb0e7424947a38db61aa2388c7110f452bbe1338288936b26d43ef4783902e1a0239ec287039a0c02387c8c1036e23143878ab511791c3e46081b7118a0a0c57388e908721e0c460867f103e1c3c39e80a901a22bba579c32f0a752bc620086f695df10e407c803d119a115c46c4aed8dd21a9a3c1c8d108921e0c573829495d716bc3564ae98b721a823c1c8c1036e09f446247358f0620dc39a4ae788b22362572c5190b6214ea37dc8250df51c6638c806c95c70d0c2124ae181a2109256fc25f05112b76058827495b70acc1814ad984c20acc13947178e2e014256bc8f10c0623924dbc9b710312b5622188d08df3205c384882913811bde37c86f695a70b0c3514ad180da184439587d30fe92b3e3be853c959b1aac35484bd0bd90ee61dc83b50a952b2e3108ac98392159a55dc35515752b1e00b83530aca15ac31081ca958b2b144a9844d129d2b16228846312c52b0e310865a958300f407e44ad895e12b255fc34d0ac91de655587788fa315e42b347818f021f4433d4abd907629a433c47b390021eca55dc61f0ac928b6010801f04be28b433e4ab98a4a153a55bc3430add2ad60608282956721bc2dc886a95630b5c35b4aaf88c21a5a552c28f0d2d2a0634f8a5d944e209a3b0c877154a03c44258a8110a6008400f884f04be09dc3bc87090ec22974230866d0d252ab630b89f4955720ac3b04aa984be09da552caa510ed2a9e3be827a954b2a044298021003e213c12f82770ef21c243cd88670dce1bac370887b10e621fc161825505ae0c02551c2d70d711efe40d87be954320dc3de4a9f88c21a6254ec25503ad2a060788a0d109503c606880f094e712cc3554a3f8a4e19a251ac4a90d59217e1e28a808fab103c14147d18e2220823d7c8230fa103c63d780f1018e217a396c7d50e0f01b4383872c90bf21dc33e8867102a1c4c41a885f14a221fc16b8675147d1ebe06887ae90b70aec14e47af90be111c539885f01e2031c3378a09086a13044338a3510fe0b5c1a18023003a2a6c3d7885a953715ec3494a7394e60b5c42f844714e6217c33780f1018e282421a84c106860d3c42d8023003a1ebe35c88350e261ebc1b140f181a203c2531c5e900bd074e0e9882081e303c443b80c710be298c43f82d7018e298c43f84390cea10cc2608a998d722a5641a87130ecf205433d41d383a61c443b3476390361d8a521ca270fb503c642f866f01e2290c16682d710fe1b4c26e88669487031c5218a6310fd290e21c80c7148503c60788a9505ae29ce539887e952f2a443514a958042007442788670dd621cc12a83070f3a1c2c3b181d695271f6c29f4a7b867a152a2f6c5ed14f52a464da877a951f1f743b04a8d89de2a2e31886ce95130d3c2b2473794fe1cda543c24101012a162bb8692950729fc3cd4a81878e1ad253fc82b0ef129f626984328fbb20ac3ee4a7b8bde017a53cc9cf0ebd29de40f8a758fae1cf2539c6e110cd29c619e854e94df0cec2084a6d8f0620dc3cc4a6b8cf629a638588188e83208c3a04a5f9032206c3ce4a438cde1a4c521875f14bd298e3398a6294cf05fc17b4a658d720f3435b4a63946a219a530c66f14111c96036811b0e4a1d0e412874294bf213c52ec021003a075c12a857710e5296e21083cb0d69296630486b48ecb0ad4351470d8e1a1d9252bc4b30dba1aaa52ac6a9097612f4529c5f300bd29463398a34949f18743684a4d902e292e41588289493289c3bb4a47888e1a62522c4470d2d290e38988351412130435c4a41939e1dda51fc8670d72110c51ec4c1086528ee26e8432943b28743b24a3989d210da51bc6010acd28d626e8a33888610ca518c49f091928be3888780945b205c415877904ed28ae37386968efb1f843be4a29867a12cc2084a27906e20d2512c53f144727a433f4a219032206c3fe4a1f8f662876400881c8eb3204c3ac4a1b85361e3e389878e94330cf41be4a178ae61a4a50ac45d0d25284e3df881b1075284633a834f088a10d24f3c9e70ef1283e13082bb04e52836060828f04fd282e33586e108ca1a5a4f7c3b113dd28262238432940f097c41a883b0e261c2c3bb87990f0e09d418180eb0511087e10f81de940b153c2a683bd0bd6017a4fbc3df13ed280e31983df010128060fa85ac8b2b14642d8859493ff18542d649fd8cda19a24fdc5190b72164a4fcc8270fcb20dc3f249f7848a02024fac66b0dbe1b3a4f9c531003127c617582aa93df0ecc35349ed83ca0ab24f5c52b0cd127a63ee89e79056205a4ddc9bb0009279633982ed09e21b5a4f1c2ab02fe12323f0c70d0fc12786068828893bf12ec02f49dd8556276e365866893b319c44ebc52d0cd112b6256805e8e331c9437ec0510dfa1c6237bc6f70009275600280510dee208c38b49d390461bda4e8c815139f20dc3c149cd8d5a272e2f285e300bd27261cb89c789d6122a4e2c2e10d6d270e2e189c185861a824dfc34f085d26f61c98324937701b437d88250e4926e6392806c936f1a7c4dac70b105926ce18f831d0b4926c605e8282935f030420b49ad8a4a25fa4d5c9630876254a4d4c02701460534097806f00bd) (ReplayFast.packedGroup 6 0x17d62fa805d0bed2e9629e85430a360cc2179c05b00b217e2178c2f300f60bc25d1c2e9099e1ae25d0c0d1087a10925cfc83b0d6d2e7648b89831312250412a82d106012e6e33e8b9993ce09ca4efc4bd13bd12de25b84b900bd2e5e1e18420972b0ad44a24b9384ce2e461678286901320243324a8780722a1a5c7c625171b0bac3684b8b804e00a420b4b89888e10525c3c8b101011c8e4118722970b0c741ce4b83804e00a420c4b818dea1b3a3f7c8230fdd2dfe130827296e71b645b94b7d84be27825bdc66b0dbe1a4a5bcc5b90d3d2dde12a86448d071a0c3344b758b5e15425b9c66b0d9d2dc60fa82ae9433117450c4b6f8c4e1b3a5b6c6eb11b11f7e40d87de8e73206c39c4b3384be2a5c56947b1905a206c3d84505888a141258ec5250cd12a5e4168b21051109fe05e827e8f1b1e943c64a85893e014a504c015014a2bd241aca9700a5206633a86688f0f121c155405396ca014a2d1ca950d69141633a89be897f06dc13b43178db6187459942998cda2a12029c13701261414047805300ae12fc28988d511da0c5c46e84950b4623443c388e90cf62bec40b88e510561b8c41488f10d3e16bc14c478787fe23b446e805500ae1bac37088e50bfe23c42e184c50d3e209c41b87c7106a11ec35a8b0d06fe180458e45a3826e141418b878711d219bc504842f0cde212402b8b2906a60d0420b80a10b451e1e18b88dd11da125433d8817105620a434f85b911c21c2e33a89d6862f141409b8093011e014c02b849516ca23b425f8513062e14145b2805300ae12fc4768819026e12543858786969b20ac4148ad28f0f125409b86b10126023c28987870ae21bb23c3c52511da23a433d8817105620a45b1869e8e17024c04785130dd619bc50488e50e16031c4728827106e20d4416881b0f0e0b5c14686b70382180430188e10a4e2cae2b98566919311043404819826e024c282808f00a6015c5b284bf0a2623b424a8819062f23c4370831711d2232458fcb430ec928662c08a189033234446a84c50d620ffc5b288ed092a2a8c41c882b0f9211f40888b4c853313141ff881710322054415881b106e1f2441d8b1f08fa1ae408882cd05322caa50cc093011a28623ffc8010ffd2dae292854c96d315cc2a64b6786be075a5b2c4b311b12d7e339842e96bb19cc3344a7b8afe29ea282c8d90a0a2b525adc6730d9d141646c850508b223a25acc5b115f11ef647085b10e1e2be2393c72700d9141646a87bd098a23c446c85050872125420484b311da024c0488b590c3a19642d789b7936e19e25acc8e516ae19e44708817105620a434f85af0b862374293855096af1c4c5a7ca4d0cf1152e2b8854a8f7b10e433e88d507fe10e440a88370f7a236422d8b0111792cce33886ce8e13274433e4317862e1afc24a805700a623b454b84bf0dc21b8c47488e515f6237433d88170e1220a4385c7130e152a5e24f88d88e2716cc34f46c7802a04b457a43178ce204dc038806f00aa014c36b82a905561b1c0988013062e19a2363c12d0b4727cc33443178b4607e209bcb5f169e1b1c474866b16ba12545ab88ed0d8e23a45a7866b16b6239418b88c5026e2d9434f85c311b904de09b8b4f0d8e23a43358b3311a2130441387130f7a236422c849f154a235445e89d387fe2c02385ca3f11c10c5e161825f11820c5c54b8272862f06dc5ac4137892a130459988d116ae23b436388e9169e19ac5ad88e508721a4c5b388bd154a231446082c304be095446c849f11aa1a8c4138829105a1c4c384870b0f8e201c3cd877b06020c24139827507fe220c422808308fa11ec3328163062e067c09b8097000a274c0c44aab955620a25b3cb3311a21b1c474843d0af623325b2cae7142d2d8e2d7854c96c30aec35146c796861b1a4eec8170cf51b1e5ab88ed16b623945a7849500e601bc02b80530eca232434f85af0b8616cc46e88e10a4e2d8436385a50736005409889dc8d8f1b1c3344b61890619a436385a496b72d6c5afc4fb11b12d6e24a8b4f16ae23b4049809116b623a430e86590cf616bc4db4b5b8c3a2d6a5aecae70d252d6e04980910aee196a5abcb3300e601bc25484b309e5274e4e9874a969f2ccc039806f09ee127c27c4a458cde29125a0c4c10ecd2cce5a78b33168223b447884c1092a2d5c3b388e895f719ec2e189b68ecf2bec3b34b578cde111c3498b5716b315cc46e4b57954620d438988270d3e170c2bb88e496ab1a8c0db8b53906628bc1394b4f96662d04260849500e601bc27d84f5090a2d3a5a8c835106e1fe25a7c8ed169b23c4038806f05ee2a8c41a8713104e1a8c15a8b2a969703040874b498d3e2d1e52e86b4968b26dc33d4b4394d620b25a0c07300de12a425984f4967f14d43344b3d84be09ca59dc0e905212ce60548b2e966f16bc3544b35852a0a02599c4dd11b12cc614980c105292cbe1938416965b11545524b2b85562322594c093011a2c9e1a7857b08a20dea592c2d715462c8e143883b1643206c3c34b1f8f8e201c41a847b0cca1ad41bf85170b1e18042d288e0963b238458dc52d0b492c663e187d70f1527ce44388490a5e27ca58bc1b704f52c5616b828c962709540ea4b1195422052587c2550c7929065208288961b180c35a4b0b89521aaa584c7130f7a2c02583c6010d9d2bde387843915ee)) (q (ReplayFast.packedGroup 6 0x174c02887ec9803111c337869296731f7453f853f167209da52ac67b1802205a2f3ca551312261c43488d9184e26044c2867b102a289c2928c370bce260a61bc6031389179e2f38c358ae21532618c571186130ce28f84050f8530c629285e70a9930be48f8c1f13390ade15b8c2d836609ca52ac57d14aa261a613c5dd1856277c3534a55888e2e2c6138b6514a930ae2f986a89853007c0108276984f111c3378693184b10442a486ae982b0c9c55c4bff94261ad22becbff182a15f44c34c238e2220fa2bec57d1311308629385dd0a9915f64968bfb052e09844b8896307fe0b4415986b9107620fc39587110a2e2e742f3857d0a99307e12a8300983b0b841444c1b87be0d5a60cc5250ae619b42b24c15982a262260bca95113930565fd889d182720ec534867b1309304628f81e0981f0ffc606c7c30f05302e1ff897097ff2fec5ff8919125e264c39ec261113a20ec41f877b16421c4416882b30e7a2dfa604c2e505c61c625ffcbfb17fd301e2bb8694953719b454d4c05822e2752601c9cb0d51300653f884097ff262448b8a491259235646a8011001a003c3cb4bfd84c21f0a524c2d11082292435c4841856621025fdc98912e213144b14bf984ce0a1a5fbc1e70b512fd61ea83dd06f52fce16782b506010dae1b5836f0cad2fc640487cb0fe61a045268ae8884f03442134bef807a075a5f6c23f048606aa5f5c1c90add2fa60fa8bc90b4d2f9e01d803708692f960be80e497c310f458048b5916a2b1e4cd85b9132522e60bc812e916b266c450899291632bdc46e48ad8b7214ea454c2b515d122963f987cb1143146429d4885910a26542dc898c913b0b8435c489b80f613da44bc07900ea13da44ac5330cd122464c28953088223fa446c33b06e9222643c8984910f05f4073408d8a5e1592021c08d008522162d985c3131521f606888fc90f3258c21f88fe90e321c44a04875882e05542084851826e129c42848718d420aec496486d842a169a432c31d066a17fa430c2bb0b86216454886a090bb00ec01c856e8bff169440d85fe90b306dc5074851890612ac40d805e90930e641c8848306821042423c45d108715ec34c484184c220de0db827290570b3c180482588ba208e2c086989037169410b85ac9027097c5f048118a5e2b1a00cc8750031203e430881a901b21f4409480b90d22042404c879101d201e440880c8fe721c440547d990ba20223ebc855100d1f4e42687f28f9721b43ec47c990a21f5a3e3c8590fa51e5e43287ca810321243e44035908e1f1a012c025006900ae421802a8037006c3cb4043804a010a020c025008100fe042802d007d00460088080801f003c040400d801a020200cc8ad0031206e44d8018902722d400c481191420062407c8b10031203645c8018901722a400c4809912e0062403c89100311fce44480188fb3229400c47d7911a00623e9c89500311f2e44e80188f93221c00c47c7910a006203bc077003101d603a8018807700ec00c40398072006201ac035003100ae01580188f2f210400c407980f2006201bc037003101463cb8050800b1e5c002475d8f2e1d72036c7d300d91c0e3e987028e3b1fcc38e47058fe61c12380c7f30e011dd63f987748dff204c37f475390261d4a397c8130e5d1c5640987148ed720943b5476990461da23abc8230ead1cae40d872a8633206c18c47c3905620223dbc82b0f911e4641587908e5320dc39443cf906e0f3a3d2c8370f8d084e3d282128f2b1e943ca473f8f4a1cfa0a4c7d702911e9e3eb87ca8ee31f5c3e14665902219923a4c80f0cc91cae40586648e53201c3324721901a1992291c7d90a450f3e3db83ce86331e9c18c42138ee2084a0a4c749029101b6395806c8e3b1ca403640518e42014238dc71b00a11c1638e8050800b1c1400247038e060012380c70100091bfe37f8004940314d45004ac780222b1a527c671149d2b2e2988aca940700ec50140d9805e03624ffc52d13fd095e04482568313021c0c440b3803e02ca05ac01f016906fe01081be837700840dd41bd804206f20e3c031038d0cc6011833087d7022c1f5403f803a00fa1f6c08b07d90d5e01d8356808700d402143f981260fe21fec09307f90fee04983fa818b009c062425b8122096a12ec09104b9063e047818e8327023c0c94041806a01020cac08f0329087e100821e93ef00ec4fb40e1806e0382072c03701c9038e01b80e2839700e40e540e7806e039a0c8c08f03210d060148340970b0ebc5c24ae3851a0a240e0866315c615b25f1c43f16012f863308269037614f25efc39709152f761aa856e97b72d4435b4801872e14b431485a48fd320043f44bcd979a19f25ecc1c1068615aa55dc67515752a2633a8a8897af167c2484bd584e61dee40d877a97a7205c3f3c82b0fcd2f4633586d0979f07941234bcd9052205a5e5c17905552f262ec85db00bd2f1e0f682a88e471c8c0364bc5842e07e25e1c67309ba1b4a5e0c2cb0d4508c6118822f050d2efe05882cb04e92ef60a282749777198c145471f80a21f4c38f4bb9898a2ede1ff8420976b16cc35046fb8df600123d6c8130f592ece05482749763198c58047ab904a1eaa5d7c1a705512eb60fc82a8905320ac41486a0975707d41544ba989ce1b5a5d3c63d0d42292c3fd4a638b5e19122fbc5eb14c5) (ReplayFast.packedGroup 6 0x106a09bc08f012604dc28a4ce389661052670c08f0126144a291c3eb00a21eea002c0050a45337e19e8cdb8aea2ae2617ccd519b6337c45788e705a230ba66fc67b104233763888caa99b709844ce88ab10e6238c16882b30cf6205c40a8a7f0f22289c15b8ad904ea0a7414d8a650d6e06b40b28097027208ac036871d13721bec3b7874703c230cc08d4cd985a2328c61186b8985f30bc1598cbf8f3a1e6c3cc877b0f22289c15b8b7f053a32fc14d4cd788ae127c64249bf889626fa66ac2d10d7220ec41f8a690e2219ec617c2b3185d3306660892c99a719b42bb8698857b0af4668c5cb0d41333e112822f03a9333610786a099971044664c31d174b0ebc1a047ab8f561bf40da8ba4998f327c20c4cc58cda275a661cb4316c1330615189889943147c37f4b9d868a32da524c44508211c9622484148afb12a420a42a38afa0a8c48b8b9d0e4a261a438cca103111c9616882bb10e21304392846b17f629843c980c7166521c616882bb11ae219c13086b9149220ec41c897f0ef6292c13a8a1b015211ac438479384c212542378b89053a02a43c948238ef609d2233c4671045058e38f876f057609840b14b9d922e235c44f8261052e1b944c182d105662e743ce879b0f321dec3c88a27056e2dfc14e829b0d7232fe53286b7035a05941158cbd9372180c64a4cbb94961e12548ca9116c132ce548827482c7283c0b18cb299730cf420b4cb78802108213cc01f004209e265ac1d90c02182c0f0876f0e3e316c46f4cb3854206b40f0484388ce210a658c451137d211e3368846995f2b7415b86fc99570b44651c2b3183d326e021810e982711746424c119946122a151c57d05461a6c37742a398260a8a4e8c76903c127364cb8519131d12fe05484be854709844c38917130a22742608cab11fe0a8c5fd844905a219d421980c705121dae4e8867a854723fc2608987052e2734260898709521234088891711ae219c44f826112c6133c2668c9b18f619f440b88150f22273c17089c504620a2414382a31372035420f81c30ed61bec60887c2993711ac21c843b193532b61f485b50c7532ae2608cab12e22fec26484cb05c22714074898511ae219c44f82610cea14144a98891007a19fc63d8817103a205453f87b3139e2b741188289050e26e406380c903861bf421b86fb06860ca41b14cab81d2261413084a9091a327c20a841908720c9c33f8817103a20543ee87b3139e32ac4bf833d12a611a401e836306860b8414480c70cea10da655caeb187d32a61c48480956f070455b4ca7807a0d8a652cc9f0921328e0bc849099431c743a74c9f829a028c06249cd8892273264ec2b30539326e2608297139a2fec2828950939b12a45c18411082a1234245814d014604bc18e83af00fa01bc4e6839c8573098415c4bbd8bba1ab215cc2b9177932661d586fc992f26e464ac76b03c12b7613082b915b915f62be892c840b0af435082050535324617282e3137130761338c1c853f02ec0ab426d85360a7c136811a98f30eb41fc48c5918a0034008800f0fad15f64c4891718f209842be82bb12e20b446488777145e1e3c5138833053a1ae42378b6099230b446488261057609d442c80a912fe21c44138a270d7215cc6008bfa90e325c4130829710e22d842d7849517122fec4b186b907fe20ec395851716d132464b8898516860aec1308b610cf6205c40a8791144e0a7423786b898f331e44c44c7d82ce057407d416382c631f263cc46b0afa245c168872591ae219c44f8261057632444c28a1b105a209c3bd878f144e09d414e86b70d72299409c809718f205943924a1b84c20aec5b086a10756286c649813b028a0a743c9c2750ef31dec3c9473784c20aec5b086a107561de46498141028a2efc39b80fc9927126c38287cc8ef306cc15b820b0ef2075a648cb430576235c433826116c21a846458c8f828a32363c0827499170eac24d87cf00a21e0415b4c89801e1f22520c00f10111d863b08a411851286e1308a1a803b007c00e80f101f1321e1b388ca990b0cf42084c8396fe0adc640c1ad13a931fe19c841098fb098415b82750e0a025c3a3811a98f70adc4f3c9e70cf931e613082bb0c16183c115898313020a6c29685770f261e543bd883310b21a845b1897e94370adc1028a1b0eed296e2668a5a87970f2c2104c7783c20a8263ac66d0add31ce28c893098e324c4301893298df1aac35485f3095931b62bc8a8898d7147428d86fa8afb15f4585898698d3260c301898098cf149c2a64c65834e07da51ec78510720a2435c80c71479318e39487db0a793186229834f0869317e042808903ad0c4e18987c298bb29a43c94c5b8a5a169a62cc4511535315e4c686031315315628c896698a7119c54d4c518a3e1caa627c53503d6169a626c011001a00e2625c03d03a930d629285d51869312629385e10aa1311e01e8366988b149461a4c43836e1e045bf4c418fba30fe0db8542987b10e420a4c3b87b22e1261cc6150ac90ade13082b68bcf1ecc39d457d8afa179c4c3891712e225fc4968c3914aa261261cc261122e262414b8c01187226041688841056629243bb8a7f0f1e289c3cd829d05361adc5ce847703b218042eb87290a2e169a61cc44704c2245c0db851916721e6c14b82b30aee2e72613cc330f86101e20386fe8ba7))) (q (q (ReplayFast.packedGroup 6 0x11645c54d2785221a5a692ccb30d41348e30185949a43072c2b74d1f8c1a1c8a3d4c7a906610ba6174828902d21ae268ec5cd187e0e9c34f4d1b812e046268cc2c919a1033617480cd05112c4633e8b110849345e254841899fb33f43c54d15859a130436b4d13860e04fc1804d118dba1b3a687c24d046218f2686c4d70da5342e17382310d6d34260f985a6970712545c14d0785ae0a1a581c1b7160619ea682c17f055b05e41564d038a36147437b4d0184aa074267fc255105533f63b88ba099f706dc12a8c7b0f3a0c0267bc5730a9d33d62e1801899d70f64248417382e60642673c44308292be60dc8af899bb17842ef805e99b3016c02c85fc99ab0ffc3954cc3842e0aba65fc63b144219ea65ec16d0a1932d611381a103bd32be15582af047a2f12655c2c3036e31ea64ac5170eee14ea54bc2d704be2a5c4e0406b8b86095441c883d14961ffc035864499231464301853b19172c3c3d5c7dd0ff5120628c8ceb16b10fae1f587ab0f710f0616381870611027614488b305aa1c8a035c5c30d420b1416382b50d3e321c1d2806b07820f0c1e383c519261c5c58783ff0e821ff43fd87bf0f6e120408c809d0851321e350869f058e0b141d2852298f71f7c3bd8c778a7a31463308272909333bc24f8c9f091a21242484c3982e6063a617cceb0a75309e46c800f001a202a612c52d1871286e16485cf0d4100ce01986fd143530260ba80e096c714bc29887f294370f240b589b891670a24116828a868b10041a2842490c302b4132827481630b0c3bd87df04f609cc05880ad0cc2098c29e853f0b9a173c19589d48f63003c00880368f2718542b3478f888210f44b54777864e10422a5c33f0a951da60458085190d1d8626486b48e7b13144b2473781420312237c6e90d550ca6259849f12f5069639e8163123a0b84445884f117e0ca448f81a508de20e435b8603198a246a2c4c19b040607820d2c84f117e0aec13081a50d710ca6445884f117e0ca435c846f13b90ca615d8261034b20ec41c877b14961e445b086a1057a0a6c14e85c90b8604ec38f8c930eaa11cc39581a5037a09ca171c19f0379058e39e8cc102c60b8c19482d10b1111be15d826114961e445b086a1057a11bc14e85c90276324a2c4c7610e6e16223b0c67704c21d8239bc8610576236c2b98cab0f3614945258b630d4116262c48cdd1065162615d8b6114361314237879311310ca617182e108b2238c43988ab05760984194882d104e1dec3c78a27141e09d415b829b053a1adc53281ad0152025c0b2822b0e4e01b437f8cef0ede25dc0f0847718a10ca6471887305762d8450d84c50f2625a2171ccd905c50b962e1864485c70aec13088ab10e6238c17086b9107620e4525879116c21a84102829b053a04ec1d5871f0fd61c6c3bd826110b2283c2e881ad0b1a309c64941638e7a330466a82e50ed20b8c0b1873685c7058c17188e7115e0aec1308589105a209c3bd878f144e283c13a829d19ce29940d68165065226e22c4c1630b120b8e1718737898a110c4b542e38576098439b882d0ef6283c13a81ad08860b8c266896a8e6f10e4473887708ae116c4ad8907007a1cda3b4c2e105ca058c47388af10ee0aec13087690992132c237882d104e1dec3c78a27141e0adc14d8ce70d6e06b465e446f8996132415d826116c20af4237849709320a7437e8795137220fc673476985ca058c15d826112f21da4416877b04ea02a4677476985ca058c2c4c8e710ee286a13cc5c30c75058e15d82610cf6205c40e8815149629fc3c887ff144e2d8435082bd04f209cc67382b90b5e17242d981ad02c60a6c65a86b682c70ae413082bb04f21acc674871702c61da42378c7685cb0aec130899d115621cc4718c4305ca10e433e8c7b102e20545258a7f0f22289c5b086a105720eac38f87eb0ba21ddc14d85890d6d1dde40b8a4b16c20aec35083ab14fe0ae460484c919150b9647188730576098417082e50eee28bc3c78833053a2d842378a1a85cb267415d826104ea02a445942e385c60b9447388af19220ca639388e7115e21dc21c82bb08ae116c4ad8907015a32bc37f85c907d20ca435087b1188d2bfe3ca88329167105424a8cc28e7b3304617873d124222cc22c84c10dce2bfc48a84c519ee244a459c45905660b4413086b910761dec64a473d985e0984660873d184a22cc475899f05a20acc65f4c2588b2309467a8a7f19f31e6c6554cf78dce12cc6718a6119ee03fc2874cf78dce12cc6718a610a1e02840a880c499eb09841598c9584ea02a46714c2588b20acc16888e311561b9c1308aff12ee132426584c512d230943bb8a7f0f1e289c3cd829b053a1adc18084770456093c39489b90b22069464a4c258dce19bc3498841184a2632679c36919e30c6c1a04cef893e10522f3c5e7188d1cb639684d0942f19b450b4c9786420f5c1ab4c5d89721aaa612c4b318492d660db8b58985f09846178921117e222c48f891d05a20acc54a86b919ce1adc53286010c06246c2968c97123217742d381d90536317433d4c978566098433d881714fe1e4456c829b053a06c40dc8165192d33b65728a43161930be1308c2e997f32fc6514ceb8fc21c82674c08b0112190a673c2e314a7182c35b45f18be2294a670cc5f036e236a09bc13719c1339601380290966) (ReplayFast.packedGroup 6 0x2386038843b0cfa04de40a8a27156101c6037813711c201c447486e10dd62b5a038c071117b023c54280930a1a01bc0488d7d11e2220e35e866880e3024403888f110cb19c4334407188b622f421c844311a219f440a8aa1139e289c09b88e10c1e1834441808305ae2e8c03889b8826f01bc09b86eb11d21b8c4788d7d0886234403781370dc623c437588e91106020c6be843b08b622f433e8815144e273c55082d7174603445328071051a08bc4dc4137826e2764478413780de014c04886b113fa1bb2039c33910c901c6441884501a20d14144826904d61bea037c093011e2a14288806f09ae23c409b845911d2130421c8afc80df04dc22188d108b223a422d88bd0126023c5428511098210e4038806f00e623541ff867d161220520b3c16708452d96388830895ef093465b4ad58c162a7617386b694b70b142e58bcc87970f341e549f39542289c52d49a9825a12323dec03d1539128e0488668878b0ad43504057858a0c0202ac3c5079a18ea029c093011e014c5b286e70dba23a425184c10a1a2b54047805301262d9437388e90dba1ba425184c10a1a10e447888e500e201bc02a807300ae131446a89f311ba19e440b87dd0f7a123422b848b07320d0457b84190b3e26a417b82a89b0b0b5c4f04b6d8732122a5b2c0530d552bde02986ac93e7023c029809309461304286843911e2239433e8815144e2ef4245848d00e20154039805711c22e141ce86030832005c35b89a903f20b3415444a391e20b5c4f940538946014a4f9ca9911e120d61058300812327cc474865d106a0c9c29288dd012223b45b285171b0d20d629288dd012223b45b28411083214b457b4091906a02422fec12d055d0246049808f012217f46c2470f8b7214f22fec5250a5a237421c89f311d2145c470870f0b722c12048c09111e227cc5a088e881231a6c048805500ae14b429285fc95cf02e423449b78b7226da458c2c304e902460488411083214b429288b0954f170c6cb853a81230c7c02b852511ba0d0455388e501220dbc46c86e3026d2a9e4f988e9064e145c2e1853b0cbb1f8440e867a8123024c04886570d8219724f9cae7106a01c40378073082a02a45b688e50a4a237429689f311c202f44628d8b11822d640db8aa696db2db46ca4d99825a12426cbc7e1105e1a7a6cac13711b1364e18f83409b231f8441789c09b1f0c7c6ae4d8d8f861e144f04d8b80aa1494296883511ba145c02b82c311da1aac35685af0bf21b944748b031181362613481c31a0d361e575853a8adb199c2b64d858a1a23626becd7d11b1360e06084149b0314fc33082769aff043c08680b901cd35f633d8093011e20545138a850a1a35ee2608aa2959f06dc56788409a8f19c46a34d798b62164a5d2c9b31749294e38387f68447088c5294d77851e01026bac2550cf6288431e4d7389d204a42464407888e1042202c405080d12e635584b90bda1aa26b8c3f708ae142a579c5cd15e535be35b8a651a6e08944dc4b919722252a6b6c0230042150a6b5c0510fda17426b4c53918a1359e33d89e915c9359605e80c3026133ae675848c9ac722f40078011001a1f4a6b0c25f050d32de12987188f630c3465b4007800e1ec22f8c0070be133760038cdc9807001c6014c6f800e31ba626c00718992fa60038be880ef001c03b4897800e225a428c00710a101d60038074806f001c01b4079800e01e201cc00700712f9e0038be68077001c01d485d800e21724efc00713bd17de00385f6896f001c25b4bc9800e2f22566c007159917b600385ec895b001c2564a05800e281202fc00700bd272e00389ca9abf18042c94d5d877a0d026adc4c50d69356622f80c49aaf0ebc1cd4d51800e35426aac14f02612e6612f8b990cf5354e29686710add3546300885c8103001c04089cb1a9f030c1414d4d8cea15ba6a5c6dd0d4d1a9616186a4879310941e4842293ab06d40d789d49a9306c4131827681ef034407b446388c62a6a548ca91141d3426296862b1a11351e31386d0982f131460b4d458dba1b426a1c4c51619074612781b503a135061ff84c50845217e42f83ec9a7f116437086969a7b131435c4d3b891634e61f085a49a6f05740af86b89a6b1b5c32386d29a6709541618ba69a630c04697c6a11a5b292c3cd4221845a08820d1c1a3033209ca110c22106012b8e06381c10519215659087bf15c5009e36f8298800f001c42a8027050534ae3758298985b0afc6164d2985d60aa2434c2bf04e6081e1038300800f001c4344ce58892105a640c1f305d60ac25c5c2c305ae097c41d883f0ef62c843888273050e2e0e0e68b3385860c0256dc25f05aa035c1444a5f83663202440c67d14be0c0a426c2cf15b500a630186b6800f001c426845b1715002e0b780e6800f2e0c00340098d722994396400790d2002c00480070052009c4408797093e1062440c869001600240038d2910122ccc67282d71102001c0058009059e1f1c16680e9087e203c5288c090555339659982d71102001c005800910d234a44048a57101a2d3e5a78ad2966734ac6728b3311013396434800b0012001c6948809154620ec5038a69058619f4406843919c934ae434800b0012001c5998881098a203c2218b8a966721a40058009000e295c4068b33018e0344528880e8f4329d43d04d2990d2)) (q (ReplayFast.packedGroup 6 0xe441fd86ed0a1539be33a84349cdb18f431d86a10d3e0fa40a382098412324a735c3a5192539a612082f685bf05d405280e685bb0b7416f89b89ccf137c26d8e49801e3922732cceb170a12424f3c419082202a421c89e704e9398e31386d69a4314946904e618892360a672c0c119c930162b785690a4a161208ac1151809397e12081ca9c37149470d4c8b96b216c46454d2d9a5a328a72ec2bb1b162bfe57f829c9cb702a46734dcb888a372a72cc41710ea031272bc4ff09f6104272ac4e11a21383e3188e0e9ca70d4c01d4e5185860c0a727cda10ad52ce659c88169c9b170c34f4e4b846e1962724c00d0022201a723c207049e075a32dc62b0c52001a329c61f0c42001a10cc65b0ca6086412d4e458ea61c6a721c255174d39061a98355001a00ea71fc011001a003c4074e3d9c1a367c2ab84369b8316cc6e04e3b8dea1b4a71cc05b02a20fec2864e378a6214bc01b4a77807a1a0453b80f883a700f40e986809c6b0f4c1ab4e3388b637bc20a4ddf89b2377a68fc60f1a3d3726328864904353266246848b024a0e4402f4b3385860884180827310d207340e38dc90379082e161879d105a20ec599830313822b4c1058d6f02823262541c301150609ca718c66f088e10ba717c6dd178530e628a8c390a1538b622e858316f538ae5ac877d10b138a62ef85731832159c6f081a70b59389e3738a729837159c60d856a9c4b0ad41688765078a0c0c18084970932084437e8d6e93a30b3c4e84e2396861a8a0f8c1f1001d352e2598d4a9c4318cc3684e1f8be21ab270ec2af02ee04c270dc575157d38661c187189c2f1b6c5664e158db61aaa568c27d16620a0a25cc6e9097120d635b8a6515a108461088834840f08341034e1383d20aa2708c667137d35de05c8a8480a7014c6bb44b980a612e22f8c0530be133760298cdc9807014c6014c6f80a631ba5f4c05317d1003e029800e801b014c006401180a600424efc05313bd17de02985f6896f014c25b4bc980a62f22566c053159917b602985ec895b014c2564a0380a6280a502c053140927de02989f680bf014c02f49cb80a6272a6aac2af055205dc6aa4e0f869a15a2706c053189a0034008800f007615a2705c0530956129c02f4e09887e1a02387c5190e1d381e3718bc29483014c0088a40970f014c27584ed170d381637d86fd04c630b2701c2d71341380616b82888a27199c53843b78a1e144c1db83fa93a3274433d4dff9a5a0f126fec52f0a621f226fdc6811bf30b3c4e84df780a6272c2d34c8980a600446444df5829e36b26f9c0a101c12f2e0bf8bca9be3090c0e54a3b889a28ea6f7c053096212d402f4ded894e12426f5c053001e003400887c69bcf16946f385a89bd3199c36485a49bcf14d46f2c23d03ed378e02986ab097a300a257c053095e300a6f0c3d706420e6a1cac017072a07e26efc0530722017c252811f0919377631986d69b5b05d46d6464b8a1e192c28640ff81fe376e0a8818e9bb316cc4984dd582fe37526ebc5710acd37560bb848c9ba704941574dd183da169a6e7c07d00fe0bda6e6c439087e11044968929124e136c6e5c34b085d37263ab87509a370b14129830090271c5c38d87230ea6204c68749d190421c4440a89cf102e1e4452582b504ce1d941e282bd17f20a7414d83ab027616cc38b82210342274223dc47f08f6059468d4dc78c461b3a6e2c5191819037e06f80748083014c0204c7987a231e26e1c3fb0a1537063ff863c9b7f085412d4a5d938a29741e24dbd889a10ba35dc7c310721aea6ddc1c9035522b628c88ac9b73099c4924db787620e726dac943036e243a6d9c17b05dd36c6249848b029e04ba6d7c9470b86250a6d6c0a5025d368e02986d31b461b3a003c053001a001a6d5c1ef055136a606e84329b4f07cc1544da580a6003c008800d1019368e0bd89f69b43090c626c053189932462d88c90834b1ac40d242a384de0a8a57cc5bd15f115b6029814d00bd15a62b6856887d7022c1f541638d62058a6bcc5c3174d275601089d4834b09bc0d242a38d620a8a039c31f00e517a628c8d788a9717a42a548118cea2042546c6731519318633a8c60908719b44214beb8a622faa69fc66b1a7d354e3138d529b1f110c6714c65847631922a3c5471b1d30260528c0896c714b45b14abf957e367e029800d0022003c42e4a8780a62a1a626c00f1899367653f8b7e967b0b0c59e4d9b802603126cbc2bb1a49365615a8cfe9b170aec3504d8785ae35826bec9b9058a1bf251bc1c1146d2f6e2b9866d0d312d4e3ff8b7696530ad41e28d2d19fd2bbe0db8c3f0efa2dfa542c45f0829294e0db8b98943307d42d348f1905a1a82476c2cf15dd23a63ee8a7f18ed239612f828a91c3069c0e548dd858a1a8246cc51d033214f2468ca530c25233628c85b116091f46338861d0fa1230600a80c4917b15ec2b24845952a1ada251c5c70e2d024e2eb86ac80a7014c46c408f8c06020e5ed8b0e80e306dc12f82c316a62702037c4490865014e049808f0106211402988ed150a01bc03888cd08ae143426084a311d21b843758a1911e2239446e8b2911a22a8c03588c0894701c44668457117902460a0830280e301c44788671094501c603888e9012227f2038c071150a024c04788e111a2110c2868cb78982168a56bc25f04e9) (ReplayFast.packedGroup 6 0x9747058b331d9a0bba19bc3e100210bd619b825d05ea120c577817f05dd0bd617a82f085f3156c59f42f584ba0cdc17a8333081e0dc41b782f91d5e1b243358de9048a16826f4c66b1c1612ac24f8c4f0d9e1a346f4817b1d9d37a60c882ef021e2bbc03b80e5090e029a364ce0b0952127c37a8de9048a1b242d0c2ef02ee124c2d086689bcb261c4a08889056a1a8c6f28a4b1cee24d26f4cc4f0d9e199c6f48e8f090e0bbc6d98eca9d5f097419b82f506da185c4d9840f1c16313c75782ef1b663b3e0bb8ecb814e01d2757c617047a08dc75786588d971d944a142f5877633241a084ab0926005417a42f984ba0eec67982f90ce6139c217836f0d950be619b825d1d9605fc2418aef05f13b2e19b825d077633cc365836f085e10c4333817b1d1e0be2365ccc9095610243654e879d0e13da725c2451c950cde19b82f08d9710c46d68492866f0974254849f092a0c9c19b817f0d9a139c36584eb1d762a1c1fc884b1d953b3611e823704353b2e27586cd0d8a05fc74482370cb23ad2425c5170add0cde12e884b002a0c7419b484b966609741dd834110960bba75ace9312fe14ec3f0882f1d631a7c4c34de58cf2205c52586a3130d0cde19b8492966701f40bb8b850925212e12e84a9093e091433886cf0af615e437a4647931e268c553899c866f053c17ac177025d0976166825d066e0bd432385451d1e0ce46ea833d10963ac459980790fb215cc6f24eb19932316e0f685a70ab628fa425c9db193207b42d386c9147d191e3238dd510960bda613c80700f2130454c8a408c8f3754323884b066e1b3427584d71366309a425c2f5066e097411e85fd10952f7e48e8b8b1265191e17a833704ba2db44d48c9909161f2c0f68cc90d5a0dbc1b68bdf18b615ec405850b0c8e1bb25efc25d066e0bd44d48b6d00ee01e46ea86ad1b4a0dbc64c81ed09162f7c33385a10d9e3ac43f0881d0cf620243708c269d6332542e18dc900312f7e75885a6909709144d9807685eb212c6ea83370a8a3a3c5ef82f49bcb00347654bdf9baa0cdc425854504ba276c747848d17be04bc02c8de50b4e0bd4758c6c90cd12f7e5ef800c9097375442582ee9d1300446134ba5891612346648e851d69212e12e8337048a2bbc4d98ba5072201dc1b7884b0829379e411883a909708dc11e884a95df09145fb8de6866f09745778eb1066e3a242a282cd06720cf47328e9b025a1f6433486cb0ae63b2e40380790982202435c883b14d219e421d8e3f09a6309a74dc9a91d7e122a19bc07f047a08dc5c28d99092201dc09283371d352cce00683d91b31068e0d18b329d3f25244cb89a3133a3a7c49a4e5d84c23972764c67b1d193b1e31a8d9e9d1b25244d28e8d123d3b0e761894a98e331c449c4ec59296269c761c92102c624da758ceb105e1212e05d8e9a803b00744254ec1928a16cc4a34eb195de15144ed8eb09d1301f45c28e88993b098464e4e7f89820c9c73f4aef95de0974732812d1d7e04941528dd51d820bdc11b8077066a3a6a760c48b05d6271c26b8011101539fe73f889706663a0a75fcb85063a01e2577c6ad15dd36d66da89249d7b123c74284149cff262435c883b0fbe29a433c8e7e95df2bbc1784ebb86d23ade18d835695df39940bb8e851d6213ac36686c509ae1b2c54383f915de0044006812f00b60d0475ac36f08292bbe0bb8e85059a08dc32c8111064e3adc33484150a2e1a44140892d15de097c75a894b1322266449085b1159d3ad64428eb51286243c75cc2c319f53ade33484150aae0dbc6024eb5910a3972759c945128625246b3894687f30db41da83f89d6339940bb848b170a01fc1774eaf8ca2086a756c00d00313a2e74588b50d7220ec534867b1cfd3a160518e849d57221435048b5916a269a754c94b126e21044904ea7876a196274cc52b1d313a96161892e9d37086c02f425d9d3609746ea800f0a623a6274dc25d1baa003c11e8a871d3614ac0d54ea38b662e9a750c42b06ad3a6e74d807b1d420dbc0098e651d0a1052750c07b002e004c1a0805b025e399274fc5b31b153a4e4428e9313213a763508943057624ba74dc5351d1d3a661208e9783de06aa74ac2eb05da003a749c9990b62267a748c9931336359c4d049e9934e27a433d4e8f848a08f42d34e8d82c624d2745c7db0fc2289c40e86b90cf62692744c17f02ee123a743c07f05f13a160a6812e9d0726ac4c2425d84ba3a0603f807d05dd39f64c88e7d133d216e130885a9cfb2b944cc4aef932a251c4c6899f123a16e42c1c2bb15dd097612e857104ba005c73e858306820ebc4e38dce9cff265c4c788ad134539f612e8e7d1b9d27a64f488b49cfb33ac092807d002e13ac4e3838b07ae0f441a0836f06e22d7c73e86e30a1539f60c88415166235fc13e8c9e9cd3096c377865884bb097435fc53113f9097635f807d04ba14ac67582a51cd206aa73dc995123a26344ce89330a322c0a12ecceb024a0a9403f85850676017c12e821a957b2af435c4a258a32289273cc97f1302359c4c246bf89d61afc5454e778f0a205c33c890716fa25aa739ce7312692a2e3388a8a8d7f1afc73ac5310cd139ce49989311ace24ba6a8cd510c062d8a738c07700ea01e4520869b0d6218dc31a83590c0200ec01b849f1cde203c21d8679102a289c35a84c10916)))) (q (q (q (ReplayFast.packedGroup 6 0x379424f845919de15ec6648ed68b07264c4a689a71342248c2c189389d8b2e2c5584de58ae607da696ced71cca2e145b0c07d1d091a262a28688881b103434882808d1319a4344827c8aab07dc12e866b0ae615ec664834107763b5c33484150aaa2d82686c6d91615160e2e1858296c31a2c36842098cd61b8468641f7841212a410481f70ae2103c6f28ec5133a26944a4891f13461254168828316c234b449a4ec59bca07dc1048571092a2b4433d881714963b1477dc6a3056a2b4c4924ef9856a0b0c4924ef78d461a7c5ca85b30eca251a104c6ad04113bd6660894c841307dc2b882089de7034460e4a2394461e3c21f894e9de3116c6c14ee382820c22104cee31bca082250fca1f188d08262358ef31de22b441044ec98b6618f2104ca431d923b14777863b102e20743018a4b14fe1ffc7318ce904113bce4a48997123e268c4d2899d1847180c4e28c231b293bc6477887f129a26844e889a68c77251c0d28932841316cc5da87130c0618f431d8147074a0822777c945034a24c26eccdd912653bae167894c891f05f40ba848e9dc707dc2b88de503ee15d4400833f07f62b447648ec51d1a20545138ed11dc613047754e33817e38ca771c6ed1dc6116c2854d3b872e34ea775caa311de3baa69cc3971a713b8e376848d0a22052c7714eed8572324a775caa310fe25344e889a09da70e5c26a848a96cb09545b2882083c30a8414e822903c13ad63388ee69cc730a44294de59bca07da65ec5450cd1309e149810486df39140dd436d84aa246217ccd9f17d62172050c0a1006d07de51a82f9093e07dc26c8ec7091a0dbc1b68cbc866f169411f85aa83ef3ad417c8e631da6135419b849f0b0a0dbc19d81f7001a003c6f58e4905c2309a0fbc52d0c563b6c2d381e703ee1052769c33705f2398c24f8ed31d8d398e24f84d71d8e12341b7836d0a1a05b45d242f99d6a0cdc12e83270b0a0da417c840f1cc63a2e77584e89cc70a0c74544e98ce2398a17cceb5066e16141b7836909d20cec12e832705f23bac745852d082a19a405e80c30ab6225c627805e9d173a2c7624eeb8a5a20046a384ed0d82354c33885a70476367a745ccc11d1a250c6da8daf0cb719742a142f99d6a123419b858506de0cec20a8ba51d16028c17c807489d314b440086751d32284427480070cb6169c2b781e718c93a767498679102e1f745258e7d0a763a72774c6f50da13b9e36b8ee109153b96269842e9dc71bb4288816d031d3ad619b83270b0a0dbc75a83e3092a103c24f828319823b144a18945128e146455343e387c6399445a84149dc30f6c5c24ed38dda3b4a75ac3370b0a0dbc19386711dc2125424f8eb50a2e19a2770c3e31cca10542768e849dbf0aec1504edd886a02845f34edb8a6a07c42d34ed9801e202a6dcc11f025236e402f4337866e3b2e2bc8eca83ef017c0fb80bb00ed3b5e24588b509213b2e66486151635310e3e582b518853a2e2468ba50ada028c6dccc4f00e9290e12f8db8917339942be88b582f23a1219bca350af20cdc76588b9064e22d2511c8fb087623e245ac4d3098222d4087c10f1292263c4cb89a30b72227452188a0821f3a2c33d8e77102e1f7408748b592be26944b788b50876288a45ccecb066e15e4664834100b637b445c80a305063b4276ace77021e1f8440e867905c22522768ccc11281043e1708ed08017043c13f800b0215107e20f87c29da70dbc1b6850a9da3250c45689449d9f110c53e4ecb8af23b1e66483410776122a760c40d05052cc620a8b3104f939de168894a96bf0b444a249db836e24da365c4eb09da3a222acc00d025d0f8e2458ba500fa2e1219bc25d0af219c430e8cc906821b4436b805b00ba37b432884ed09d604bc009800d03fa091c2ac866885e31b2c3518b7917290976178825d066e2ccc18f831b07c62bbc17b8245048231d212ec3e30ae609741dd83e30af60d02323c6a51ced0f8e5af833905e22d7c19b831f0636097424a832707c6127c20484a906663a4c4ed8e830c8e3ac633c881714963ac219bc31f063a16ac74789b3054a124c0bf833693b7276c74c4647931e265c28c86469d3319d42174e4b85d613ac00843e396be0c7c18e82f104ba382c62d825d09520bc45af831d0636127c59983e30dde392c17b43e385d60f8c008864f07aa2a2a62dc1ed0b550f8e17582ed002213ac31183e296bf2d7c12e8e0b093e0bc41dd8ec10a8a206462d8e9905ee2cce0bf8b329d3301fc03d8e9909ee1b1c03b4ec184ba0bc4705849f1d820c9c76381ed0a5a169c2ad86689d8f39e44c14c5598aa2592760c5711d81392e03f83f91c953b0612e83bb0af20d025afcb5f1bcb15144324db392da24dc5be890896bf097424f84a907761254193834110ca15e428b89d91d690dc62738b5e85eb05ec00342f185e20bd42a28aef04ba127c1b84b6192922d8449a437184ba3b0417a833d081e10242548ec706e20bd42a28e8f04ba125416680431bca0a4c6d9810a9d8f1f5412e4ec185ea15145ae4e87894a017a4edc17f0cea13945438011048a15ba1b8c9db04ba127c1b8817f1d0e0bd42b889db04ba382c1b8817f0a8a19d42728ecd1d8d276e17a83710a8a276a757ceaf1d821a7a757cb611cef24cc38989309bd305541414aef8cd619a2364c2890b4324f406888f686e3) (ReplayFast.packedGroup 6 0x14cc1cc881a9d0f374c1c885aa9ba7374c02f46f98df219ea73fce0b193139e601f81d68bb317641c883f30676129c1df4e71810e02241834e6d801a3222127c2ab0552049412748dd8b9e2372734c3ab0a75093e0f6805e81232084388881714960b1c04886a280af093c02b43f988ae0fe2721c49f1ae138860db870e94831f9c5258b79148227ea709cdc11079379605e84189b8f1fa441e4dbd856a390a4d7c439135e22226d5ca4b16ea362a3ddccab1c16331a1f6c7070f760fb20afc16902bd364615d82610535057e0af80fa87db0d8c1b283a307d9356624f8ef09a770b5c4d24cbd824a32ae705848c84bb09744e34c4189d6371a540ca810d6d290624a837f0915289609582aa915b382c441c4191ab21042404c10f0aa11f4e0068a408f0f003c008800d1c7e10ec3ec455d89423a1a2a2c3970c3216921fcc49f08210e4e2088419018211a218fc12d055509761c9807883ef0e4c00841a985560abc11e81f8821f06a41dd810f0ae615ec6c989fc829f00440958492821f06a4254810f03520fe412e81f7029e3b2c3e9414f877633cc18e8493029e36b400a812f18820c9c24f8333115909760d4825d0f0e043c0d483f9093e382c2078283064e124c09685450aba0c7c29685311d2d157662d8e931cf239ea2a2c10f03520eec1fc8cf308123a6424f840f050612541938ecb0af23a0c4c28679102e1f74525897f144a220c4cc43f98352097419c81f70f0e06a424f8575067207dc2a288191d06382c2b8810f092a124c62d812d197a15742c1880d07f22022620c6751471309e161893496af010c61349e98cde36f2441cad31261156e0f282a887f300645ab87f2821f043c6208d3a86e313ac27683370021043e69d83390666161465581a9093e12a42048d3b0672156c18d84c1064e0fe41b8810f13110fe62ad81a9095232ac69d849f1c160c7c4f484eb0d960fe43128259110619624dac9b50e1d27a6199833913d132ae0d4848504ba0aaa44accab1059156e69d89b30ab6225269dc1a904ba07dc67dc485055508561f08634835306a46208214975f2ebc450893098830c7c4fe4baf914230fc48d48ad9d06261433c8987102e1f744c088ad12fd085610a81a9063a122a10ac6ad042927a61938989002e00547418ed51cfd203e1d586a0866f19c47104215842a06a418f8864866b0b3c4a14215864e06a410a831d063e0cdc19c89e90982043a10ac6ad03520ce43e981a9063a0c7c10a8c1109d6004418d825d0c4a19c42b7823b149e0c742488125066a201e6e4805e8fc3034447242158352085419c87d38666161210ac1a9063a304424882150ca2049419a805f0436079400884d50ddd08560d4831d09223044092825d042a0cd402f4215842a09643e9821a842b00443f0821505511f861ea83e10cb11f4e0f2823f1d4e017a19bcc111a760cdc00845558cd61b4a104c66b0dbe2e3a0d4c80f0aaa07dc104825d0d5a06a43e98e9a83530c9c61d8d99182206a42758dab0fe61f5c4068577003216cc2b98d91114906a661d8c110aee1f845d782a903de06a400783dd07c231d23f0cc3b1b320c9c23587f3003600d44068019100e180c2d98573114a15ec3f087dd0fb220bc3fd8e6c912f2f9c44b480f998a1552400c4d70d951f4e709848b091a0ebc092805e8aab07dc12e8555100234243e98ecb101e07d40078bbf82560ac2407c6ad0aaa2efc3e981f70a5a082412e8327101e26a440487d700321f243e5880d188219ea5dfc80104ba19c4745862706d22ea41ab47d38aaa07dc12e8bab0aaa2ef42aa81f70a5a276412e87d3101f130440784890555203e6cc85a51012201c30085a28fa715540fb852d13b215c4104857508d626a464c803b10121f5c01b802b003600d400c88070fb220340ff81ed0cf6097c2d38817103a2054300855b149629fc3ff8a27139e168c21b8ad505d2203c266880b1cda26e473885c90dfa116c5df87d28aab1ab42aa81f71bca15e47638cc9182208246cc8cfb1d760d0402e8a3509aa187c03f83b51cd1289651288a10b72276a529c997131624c4529891a9d770c9c40487d70f961fcc3e48519036e197429f4cfb8af233246cc867119f6271c30e84e71d761b2c5f580769bcb15540fb825d1cca04ac0968ee71bca3bf2780c3dd07c215ba6f2ce65024a161419d8de49dfb0c9c74d84c11df93b9e19386711dce139c2758ebb1d2e14c4007863305f13bf63e580190fe633b4403455583ee15142b88e65067e04ac096812500be2194334855d0aaa160e0f481aa8aab01e474d84c10cd215742c18555101200643f98ec18c06168a74bc8090f9600646b387f293b7276c4904ca180321f243f98601191531062e18c41102d2cc612f84808fab32843934689933e180c4d3440d85862ed2104c7d5166210341048b31082a02f435f880a84132cc4344825d064e11646778209017a15dc4fe86bf0f922d8c3e580191922201a6d5cdab001d39a6734858496633b045984de59c26017a67dc4d7091528d6298800f0392160a4f4c9e91349160e74b800e8aab201c74b8e4883ef28d46f2855503ee3bf42bb8f01064e160c660863b1286243c4a58daf124a0b0c16b8cfa9e073304777863b1286243c492860319153c062bd8cc906820eec780489b80fe226a780c40d1dff3b5c20a4efd83ee)) (q (ReplayFast.packedGroup 6 0xdb47e6cb59122d3f2e28c8ace912b24844c8894b126e09540db82b304c22a0a352cd970d4a250c44a890e9f9313ac2768010978f24cc1618bc69f8f24b4659c2c30d4a097c6594fc581523f0e24a8414992b1f745258c95092a2de27e0c00d002200920a8c19102a2054c20a4deb859e37aa7dfc0b9082d3ef64c185c312fd3eee4b1894111fe3cc415a88290f093ee665d8f3091633ee4521882d0ef622c44964fb799923edc2d44fb9878a1a944924fb79992151c2d64a6d851229b47284323864619a279cc4191dae03141918f389f6b151c0874fb3858609ca7d8c4eb151528562c08a149f5f17d40874fa58aee3e927d6c3571b4132c63368cb09f571b9c3494fa99efa0c846d04fa78d2a13fc34c462b8c5616b27c2c03b007201dc7c285690a5a18d27d2c61d1c193e8e297856697d7005c00783570c662faa421c28f1085069e298800f1d2a18cc0d34fa185d60cda7cfc63300ee0d240464f9d85d637721a8c63106a215927cdcb2115bd2b2e565800e9f3316bc6224f9787ba0f842b24f958d46170c7524239847208d42b344fd89fa140c349423f847608fc2b34f93925e3e464b28b7d12013e3e4b7893916fa242a7b6cf6d13213d2e7a589689f1b0d544f44f8b93422c3c4914f8983da176c2d34dc79b8e269a7c3c9590c06255a792cc571325371e16b8f788d8f04b436389a883031464301818093ef07a415746c79e4a1b1a0cacda1150e27dc2b341818b26371c35b40e381c606540c04f85807200ec2b54f83891612340958da1064200ea4dec35113793dce008800f1ee53e0629785311ee5393e12f892e848715ac2b282430c6931a672782f8977f31a44c441a78ace07240d38bbf1c1936862b58da10ac93dfe00b8b6d1d353df61ed83d70ac90f7e2b383df0ad53dee3fe882d161e1c4c48d4a0b851e282a64cc3d706e5128602e84a119313de64d38991133e248474789989eef0764123455b8ab6017a7bacd3706052f1e12f8bc69eb301ec03e8f588e3321bc45388df0e31228e43588a311b61c627b9c03b006e10da76aced5055d3dbe2dc893097af292c51e434b885e10cc5eb834b1edd3dc61bd8379076a0ff2578c28f15e13dbe6048db7892636dc2464f6d933224dc4cf8c8b12413dae2d88b0e9e933d244994bd7885e10cc1908c0909252c8e59186b6978f32cc35145fd84d61bfa256c4ad0bfa2f1c03b807505ed12b625686ad0bc62f5a7b4c059140906a602f81250351374e2ef8dd29ecf1544087854c9ecb03542124f6381aa23927b0c4ed1ebf0bb43694f5d84be1caa7adc711060d3206126863c97572eac0968c809eb30e640a74bab8c5e07cc5d58533073216b27abc6e718dd3c565808b191e611f660068011001e1f62781c6b11e0538a63368e289d1f16c404748b9895222e253bc44114ed326e33a8c9a9c7b189c78a852d1a8e2a3433986cf09e2367c11e85ad1d1e0ecc5438de10add31d6313866b0dc21b3c26b852d09c21b440bf8a8718ea367c11e85ad1d1e0ecc6f048139ada204a1f5cd6d07d5321e0458c8687c70f8c2084bd797ae017a714c5311c5135be0448d6e86eb00941ba48b991723a8271cc53110c9074e22081d29937001c71e415582aa38e2233c4671935058e137816299eb004467a4d2d881e34b26cbc2611b2d3c2622d8f08950b12ac5424bf780b22fda76fc2611dbd3b962218ee49c9705fc72549bf8cea26fa6eec6711bb928ee3378a3a97d314d45f44ea189521042511c6771445399e1ee8ea09aaf1374733439580fe0e522a5c5250a950c7618e8d569eab021c04483089ea7025c0f04f518d5a0ecc2fc4af18cde115434c440388062bc27a7ce810dad3d3614786989e63099c79848239046082a7a5c9651252244c64589669e9324bc2d889309e8f2c3c4864f45802a3cec2494f438566281a548c1b715210dd601d807906e93ab624f84590821142e0078eac87a3142c1e883ad875a0fea790c00d1e41002e060828f08c2002a7a0c01501c137d62458df509253cfe068828a95ff099c15a83c5059e2bfa79ec947161e243a79dc3db07393ce602d839c9e6f14a43344f3589523c5a799c2f30d593cc616789e09e5f0e442d24e69874e39a2504c0a51412124c1d8848c989331247054f2d872e17fa795c17102f60432794c69f0d460ad46d74cf5801a003c67a87ca9b9719cc6e5431f85da0c7c03a4cbd8bd632f42fb416d82da052c2ac4f2782e20bba792c3b10925206e246841902ee3a12403c39710350e2e1c588069e47175c3d14ba98ce62ea243ccab510f13c8600780110f951abe2f686ae9e3f00541ce4f1d8586294a57ac55900222bd278dc3c512853c664bf85b913013aa64a5893713cf0acc13089e699130bc4754899097570bac5d58076974b2e9478b4c43801a37ac4628c4319113c5e2468e85083120de161825f106d3c562738b5a9e27036c01b4a85817e2a12788c15b03113c3e76b84189e1b327c73245fd83da17f2785c45f08213c2605f8cee9e0f0c9c2a14bd7824a2f5c6e9437587fa0dd2257c4af0d55206e40d8e7e8ecb23dc3b289088137026c0594f0588be360a77ec1f517560abc0bb81251dcf2f242a24edb8466196276ac23d05552fde5e4861b17ed3b2e0888c9c9d770acc1804ea7928209844964e9780f20e722a2c5350a8a003c30d8eda9d17) (ReplayFast.packedGroup 6 0x122636080e30c3a19c42978e4b1f92293c32886490c9e1b0c2448321056208ec2b746c3821e14bc1928491077e157c0928bcf00bd1b063388b1d01c60c7e013858481c719c40718b1d1992191c27584ed063e2b2c75b861d1b4238340468d9300ee04b46f646479f3a3b1c6648351029d0c7e071867109d613b426b8c3b034e3adc6d0852f0a4a2e346cc8ca481c719c40718f9d063e187436b82ed1c1a0d4432346a5891626a412e46479c1a39d41b9454196f23c721a4c997131e268c48f84850a322de41a4882c86e701e4096849307ae072c2b443518ce214bc1a8431f81c619c458e831f1f3a19c4013849f1462122c4d4812b06fe07dc12e81a70fb2383471f87d3073a1fcc300843b06e61b744f743739e421f4c6d289fb17a619e212ec67104b90c7e0718f9d0ce2009c1b984a9091a122c4d48393025607dc18f825d9efa14c412e431f8ce2069c706831f1e410dce0138e8301c6009c3388b810c621b1c3008f9d0dea3d840d380110fa63c846d286810fe6290440b40e38ce2009c27584ed09ae069c55c80e30c3a271c70686c506e609fe20c841108d202e413f4485932e263c2dc89a286eb0b0c64643739c1612144f640e386e6038c7504373804e135c74184ed09d619c437a8373138e0e4c3668cfa86e719c427584ed034e135c37a89c70c663f2400683719b4a23141618bf081c7009c26b846901c612a41c984a90ce213ac27681a7083202e41b989c70d9a0dc21b9c6710d8209fc70643498fbe29a429e867b036e24d2071c67109d613b40d384d70dea3a4c4e386010c662e1c7e4800d003235d43e44027804e038c273850481c72764071866b06ea34341ba802708ba337c335857b0d261b647168e9301c61b844238373066634b46db84151c160d24094800d1bba17d4766434988ba15ec35f834886eb009c22e8cdf0cd615ec34986d91c5a3a4c07186e1108e13ac27686c11c1a0dcc19983750d7e01da1bac45d0af6211c66f8e9306e634b420a848506e90ff6420877d16b10dd622e8415092a0c9c66f8e930cd2145c05380c717ca210c1ba899f12960b3c44a43759d5e20b43ef8b2114860a2416783351b6a15021b9c45d0822105c24a84a701520ff41be80531162261a071c66b004e11742bd86930dc238b435f89d901c63e741b981cb1c1d0dce363834986920ccc012803b1ee10d2620884a706ea0ff41a4837281c7276435f866b004e11742bd869309d613b436286c11c1a3e7c0968cfb1cca1042013c02709ce2984718835506a6038c4ec85599bea0e746db805b1b59038e2738e3106a60d54223866b0d7e27643638be6804f27643358b1d004d00e627584ed1f59009e335802715de191c335803904723b1a01cc0e30c8e2f1c0138cc90cd613ac2768eb71b422e346c98e651dfe016c34785590c661b0a013c6a5004e191c66480e30cd62f1c01c8f9d1d8e14bc1a8814e8073038c3238bc70d4a1afc664866b09d613b475b8b8d1b3200e25e3c68d1e9d00e633586931b421b0429780390ad12e3625384a91b2617d40878da08d4b1afc32380e30cd61a3c22c869108123ec47b08b8d1d35191e33586470d4a2bbe36f85770c3a1b0c5bd46a58c8e19ac5e38ea10822105c749849501522bbc50680b90d7e19a4297880d0d4a1f5a577cbc71d42191c7568aee978f191c75680e308c21a3c5858aee8d873ec436786d109da0bbc12086c30329191e33586470dbe31042bb861d1ec2271a323c6bf1d5a038c3358ca11f3a33dc7508411082e3a4c24a80a91f5e283405c8fc703961a344c38bc70c8e32cc3008fa30fad3ebe7568ca119ee105c07186bf052227f405e817299ef3e74071866b0d1e3ec47b08e889943038c67b8fae86e30dc436887cb19421f5a7d7c411090a3ab476a86ca99ef13b42758ead0cd61a3c3488b8d938e18cc36549c7971a3832071c66b163a038c0a88d3f0cd63eec23089c719ee1a547a7cb0b1f5d33de0a88f4e938f038c66481511f76102469f86bf1d36271c75b8cf69f7719ac34b86990db23eba67bc6bf199219ac2048d990d9618cc175807706e21a2c04640e381c6149467b4f7b8dae05dc6db84931edb0c840464f4f8db22bba071c15101c5399e1ab85649a1b18c47a741518cd61b7c60340e382a2038c69f8d0d15df3a4c7dd898684ff01dc11cc52f0cd1038e3358b1d01c613ac276823904123e9211cc15101c62bbc35f8d3f047227f413f852f194b01dc365423989da13ac11c812d1daa003211cc6bf09da19ac36582eb066e01dc36c868b0a5e3ea411f82391cce329420c4e678bea086c7054aef8cd61a5c20886c519f51b0e2b4852f1ccd038e071861d13e9038e0a88f7b0d7e34fc07189fd04fe05ce297880a81c71afc3dd8fc700b21a2c07280c501c6125420c41519a7e11840a8887509da010c0b98d7e81c71b6402c8f9d0cd6038c17686c315de3834297807881c73a4c7ce86d70c0218c47b680e30022191c00c4fc79f3a19ac7d88f610aaa1b3c74a86c71e42004418fce6d118a18043f98c8b0031039600a812d063e03944d4840b014d038e09580e29ef734fc669827d082e02a420884951d423a4c7e3898682a334fc3358461141a334c7508411082e3a4c02184950152054479586d70c023db45e386479ef61f7c7e787fb1496191a0a8c1511afd3f3e4c0863d1e8e))) (q (q (ReplayFast.packedGroup 6 0x158c2ad8e9c8ac7139c013867d1ce6205c40a87dd139e0cd4575853b0ab7145c4324335866a3e421d6c02709ce00e46bb8889002a13ac20c8ed7073a0ecc3568e931d5219f4123c8171496091a0d4c03903520ccc71c8076835313ac01c81750822117c79c886482eb13b42758e8909da13ac17583ad0ab605d415481e50351156e01c833b1bca154e43284138a5e14c403b4403926224cc5da893687c702e422f8412875b0bac01c83ad055604942ad43ad80b6017419d82ab025a22b21c5ccdd0a990dfe5b6848b091a0e4408f8bc91b710dc6293854e86a3331c246434988061f0a18fc9cb0d590c5e5d58e8885df25a4798890484ff2d0c13f42df997a154a13fc6a30d3e2b4c7b78ea4846b14ac2a641fb801e0dc20f7c3e30cf106ae2fb855282eb003c0f78e95055105b605f8e1e8073276401c40a58ce22c7201cc671163a00e4273816d014a05d424a8e170ce2009c0d58b5d0a5e3e042ac8433136210e42b741ab89ce069e3388d0c82eb02940b680390c3a2ea4273848b1992206a0b6c0a5007218745d482cd004e385c27386711f3a279464d8355086e10bc0638449181237cc246849505060d2433d8817102a292c4e786cd0efa2b7c49b4105932224dc5818920814b00e42738671020a05b4318863302ea12ac2538af5034e0292094c1291b6d069e0bb817b1e8a36dc51c80171ca502960ba84a9004e00e405284e70ce238ea0bac16d0c66041401c84e70ce2122c2468cc91e2e35cc0ba8f8114720d4c01d85631e7601740fd81aa82db041401c80a5063e139c3eb816d06a23b1c79a831682db139c3eb80a5004e326c13f84a90715041601c80a5063e139c33880271f3a191c0b686310d8e3e040d384a9020a18c433886c3140631a20d3c671091a3e0c09581a682db139c7ce8671004e27945c08e0d09521a92052c4e70ce23b3c5188ee5014a05d41aa8353140600ec2ac8e951751041637a8f60807327643388b1d0071038e5c2854e807300e40718671004e041424f8a3103fa122c1bf8cc910361b4c6ee86d70dc618043188e93046a05b43fd881705be10e41d6850c85bf19e44ce8b0f123d041601381050952125474182df0c3a009c36042df85be00e407187d70ce21b5c68682ef0a5e06522b7c56f064a1e0a177c6710dae0bbc686824106ae15a23ebc67100fa3dea18bc6710d9e009c37a4105804e3a0c01c80e30ce2122c1bf8cc9062e206c36b86010c3a0412328c52f0a6201d218bc48b199219c418b8f351ea201f402e823907390b7e3388b1d05bd157e4cf8b0f12411526798896c87271524087438b891601fc03d8b851e2d0b7e01c80e30ce2009c18f861d1c2e34d43678649021e206c24a86710c3a1b3c371865084ff19c43198b80846b3a4c52587e7046a3aac5ca89fb1e3508d64cf89990bd226420fec6dd16150416749855f102e1f9c4c085930a3225fa01cc38b020a15c401c41058716385c01384d701c61f5c1c584ed09d618740fe8e0d004e135c3388beb01c604141ab8569046a09fc1a08d5d076a195a082c043002a14bc7d4808d1dae124418d8413025e0b7c1c9829308d2052c08241fd8716385c01384d701c607f43ebc4950ca33a0c1f1855f8cf226121f1c81714960bc44c3432594fe292c64441fd8716385c33884eb09da2fac26b80e3004e07f45c38fc9001a36942af8393188507f60fe83251aba043a192c67109d613b45f581fd00ee009c26b80e3064a0f8a0fec02709ae0e2c70b84ed01c600542af839303fa15be4cb898f123e12144a48fcb1269157e0878e6519b204ba0fec02709ae3a0c1c58679102a273c40b8a4b0a5e005430e867109d613b45f580e3072607f43688887048215bc1908ed70922104c097846902962d5a0fec52f004e385c30e84ed0ce2194436281fd0ade290c0e08b9105e2091c34e828714a62ba419a4247878a250c4878071124907f600a83210abe1244123812f00b207f21c5c02709ae0e2c01c8801092a12a43eb40398ce2149455c8339007120061c5802709ae19c427584ed100e14bc1ab88010c6621042b48a871dd1210601384d701c622e423484eb100e14bc33884ed17d601dc05c8d171aba1ab2403c38b004e135c27684eb01c619c401c8da1032a3ea418d8a030da23b5c68b86f48717009c26b8671071612542548b1d0faf3a0c360ce931d6226121c5c4d709d613b4744867109d613b45f584d701c6009c432852f0a4a3ed41f18077064b2b9c20c40e38ce2038c296862717560a9440384e905da367a152c67109d613b46cf40e38ce2009c07186c10c3a15c41928f9d1a6a0c5c36782ed0dc61924087838b092a382c25386c310ca14c41528e9713620d247418679102e292c36689870efb3a942a0c54116f224c2366c6a3132224dc4ed8b98854b124c1528dc88d8714bc4de8010871719240878571091612344d4839303ee0494152838b0a622d8c6fe87cb101a1f5c244c5b900e10e2e1c58d9e864b038c36085710ce2009c27584ed09ae2fac7418489092a382c2548483064a193c5c3800d1e4236944db87f28c9f0bac67d43258c3a14bc7258fc9149e079412c8649048e043c2af8324891319c427684eb17d6135c07186c10ae218740138e1509120d5c3278b87001a31346cf8f211cda36943f9884b1f6a16e458183930fad193e03b812d1da9) (ReplayFast.packedGroup 6 0xda62d1899686970c943018767132d0c9674889a485bf009c37982df1616267a16fc4c1004e0b7c18bc9a713463b044cc42df804e1bcc585429f8bb621b432a427f8ce22dba12ec0110a1509661f28b7684a716fc2e0871a84930044006800f0fe5091e21d86788437321c5bb41fd83120c1a0fdc255038a21c418341f7978609145ad41ef8ce218cc36741e786420d5a0f2c12b1b6d06ae29285710ac9069e0068f72829f1c6c38b86ff029e0354459419384a616dc31e414f8e461bdc06a83c8829714946eb412f859e2502088c2551cf104262b985251b41040e2ee8809184103961248f76807326044bf8fcd1259009e01c8103004e135c3718e42804f009c705810301ca185c2558bc9189e042401c852d03961f42013c0e51392042401381030c2e0dfc74441098072040c01380e50af201ec03f867109d214b40ca402789da13ac74480e5020604440728109004e00e408185790bb2185c782812f0296030c59a412f89da042401c8f050326039408185790bb2185c35e8b3f029e0ccc03b80bd082a04bc5e4805f04b20daa0a7cb3f007237947cf410981ca040c36581090223382c2418bf68213040c01c857901ca176430b811102962a1408180e50c2e00e42ec85790222052c084833309da064c0d3414b9792017c12c8654822313b401c810301ca0424199814f032604440a581a7825e09720a5c039020603942ec814a829f35dc5428ee700ed04462ec864d04b2151402f8077150a064c097410989da13ac013810301ca185c70b81090222382c13f8c4909063a2c5fb8b87188636920a5cbc900be079c10d412f82460a7a088c109004e052a084c4ed09d60c5c072c02715a2040c30e81110072039419e814f092a04bc072814f0956044469680390666091c01386710dae2ccc74085590211053e12380e509162e140888e811d69044607282470206044477086250c46122c24986c70256053a088c03901ca0ccc08182470af2121c08882eb007219c455f8e0d0a620dca088c6710dad039601c81030af20c9425581ab02220c9424a80e5025f040c70b8027048e0d2c0f741118206187401c8325094e12ac0728111048e040c2bc87d70072117c0818af5025e069c6d840e5848e039408180390af20b7a072c0270072040c2bc824701ca07941a581111c2e121c0fb40e5820600e407281fa83ef22242bc81f707e201041a6837683cb091c01c81030af2117c0fd848703c907ee363812d025e124a0f2c247020600e401385790222117c0f284ab092a385c0a78dcb01ce25fc08480a907c6261c33d8a4d0a81053e008814f1b6d07de00881fa83cb122c24689a9025607dc097800f073a00ec7e083f3111904be1f88c988223009c0818e17048e00e42bc807f00f60c9424a84ab03ca04bc00a8a091b6e04447428109069622240d581fd06d10d2e01c8673088a0d2a084c19108be0422097c039020615e4312807f064a129c03d824703ca36c41ce84ab025e20041f741fd8cfa205c40a8a4b139e1d9417881fc87df19c404641e583ca0c921f1c9351346121465943258efa091e2a989b1048e040c70b855309d613b4006864f07c6125401c833d004e0c9448f89351292263c54889a2848f040c27584ed0aa6003401c83e306763994091805f04b204442b180271c2e0cf461d862509ce35dc77f855b11120dac2d78247126a25244d182cf1cb9091e33e824702090f8e01c855307c6040c2bf83ef095606aa1f7c103007215fc20c80bb03550f8e08184eb09da154c00683e30c9e12542738e170072009c0d381ee87c713ac2a984ed001a158c01384e70072154c1f188890206385c1f74563825a27c20f7c88903dd154e27684eb0aa63a222a4c61d0af215a21fcc5f714f507be0f78949134625ac4838fb905e10fbe4bf89850cfa205c5258981130e22a44a043699292268c2428afe864b19ec192881682130a4c08443359186338445f42a5866a24ba13fc4ed09d614d4007862f10a1097627684eb0ce214b431382f9054a21741b4856e83fb15244a541a788be3efa0bac96d12121f8449b410393b2040a0a5c9851282279c4964103807205d424f84d708ae28c466b81fd091617d40d38b85021e01f41f783d70a1a0dec0a5818f020633ba0d3c17507f200e20bac6c3004e261401c8563067a0c9c0d38175092a191c4ee417582ea122c2b18b8507ae00e46e58027034e3b8419e85f5021e0c9c13f86710aca097428b8d7711123a720d3c56302ea12a42458b8504fe069a2b1c03919b6009c2b1898f126a265c4ce8783095209fc352480187ae0c846db4563804e1e0c25485628f0705d43bec0391e160d42361c02715a109fe0138ad1014a09fa072c039088a117c00980e484ff009c13f8984890f0bb4512427f8d8612a424a827f130d053e243812b029e3b620f2ce0b03ca34a2366c59313f23aaa361c175091a04944d48039110638e474d46c197ca029a0bac0a5004e05d44c246a59d3e20b43ef8b59123d191e74986a482eb05d42548e93092a191c193867b102e1a963ee8a4b0d3e39f2323c1750952191c0138e93092a139c4d78eb08c8f05d425480270ac515be33884131591158e24a897f1d2639ec57d81a9020905d627684eb1d1205d44d88552875b104c33441a9933214644c8417582ea139c01c8027035235dc44483ad064e)) (q (ReplayFast.packedGroup 6 0x6942b88c42800f003c008800d0076313425b8815144e0b5c2a2852d000e3c8409b86011a9a38fc69e81030f2d001e2f187d90a6e1514296800d189a003c008800705ae12dc40a8a270d6200ec09b8a110c0238fc2b48d3d05ee1e5c04084a91036093c2608ba48bc714dc2a2852d001a3134007801105ae009425b8815144e1ac401d8359026e18042b48d4d05ee161471f85d71a7a16943cb83911992206c12784c11e6904de09b84b68a8b12dc40a8a2704922ac4301825d09723a2225bc0250fa61a9c34044a18a4a15aa210c1b1080a1f0a1bcc4b70d5107ee007800d055604c402c8bac8213128412740818bc63cba012c00f001a00442a280191d12042472481fb118a0b5c1bc880d004a1f2c7368e8f049202041e140259d12003c008800d06f220340848e49000e07ec46282d70d8e38fc35380251eae23542628d3d10762c843df864f1ac61194085c28f0182042a1bcc00f001a004401d83790f0615cc1bcce6d0212392416b800f001a00442a2801919ea19b46a8808283f704247248e8903f61b9c6d2800f001a00442a280191cda0b5c5c5866d1aa21ada0fdce6d001e00340088545003209543638e3f02123924353803500560b5c12f866d1aa21e1c36588d507fe131469e8379104620ec41e883f01ae1efc3ff871103f61082365c00d001e00442a28e891cda19b40848e49003235443c38d6308ca1a4c16b86cb1616202c3e547878212392416b86c71c7e2df45908b9e82133a2422c8011001e00343e4800f001a00442a280190d8e38fc01388d507fe3a24370866b0d4e00ec6268d53021209243e585b10f0e23145058a9b1ac61f64068803d108220c44018b7707ca389c1418da51bb62de424a8514908329d43b880fb0846060c26083b6904735042628bfe8f0f097c3638e3f0022003c006803b0cda04243e58545003231340138d5311aa09241ff84808d8f003c00680110d8d15160078011001a00ec3c385451e411e1e336800d001e00443638e3f0f0e358c2bb80d11f4a00ec612824910462034412c6e51599208e72481730b722a5c46246c78cde1b1a1b9c25f06e51e1e14c86eb1d110a6623082988d8f111c5f346a79d120dd421c86a71a560972353c00d001e004421c8375104a38fc3c387d90d4e1b1c21e8e891ac634fc3738e4910463692412c66f17cd208e21c8011001e003401a8025003600ac003810b018202a4462848385ae097c24146c78d4e0dd421c866d0d2d1a9e1ba866d10461e1c3ec837508720044007800d004a001c5f38e3f087a3a246b18107051e2314736825f0d8e203458584b311aa0ffc35385f113961f2c24082488d8f0dd43c387d9001a003c008843917ce38fc21e8d631cda0a3c462863700760b0c08487cb19ea06dc36348239d120dd437086870d1a003c0088637001a3e123c3c63706ea10e40078011001a00ec0128787104620943468f710dc23e12412c43915360dd2411c66d06e9202e3618da48f0f211c1ba437b87c620921bcc4c51649041e05f818d020d0dd6007800d002210e401d80071cde1f4c007800d00220dec00c84391c7e1e1c405843f1ac60de41ba88c486f30044007800d1e0a030424a84b3082e369419e8afb0f950dd63e98e3f087e358c0078011001a202c3c3837b003210e412f867b102e292c1bc87cb06ea338c4e18da486eb02a405f8c8d06ea0acc40687c70966295c35682f713962f1415443798022003c006837886f71f4c21c800f0022003401d80071cde003c008800d007600943c3880b07ee15e41bd481b954639221bcc33d0076009440584570aea0de2404c4571451201e02c81ed1bed199e33385e11ba11006200851f0f85200620b83bb17111fce225834f086100de06e80db159600da216c675085a05f46d047e18cde2cb23ebcdff17e51e0e336852518321df66f8856a8ca7318463680dd0ca51d96469802711dd1b2e1c98eac8d8f31ec47846c38b863ae235ec45919dd076e0ed829a8ca323fc798894088273db42098f7d1ccd104e2988651082601e470646a59d7e225c03a8e9b1d7905ce32689b113fa1afc0b9464f97623612326c5770cda1bac22c86928c8f0b3415486428ac70d5c71a807f0ac5190e16b8eea8bcb2fe42d0828c8bbb2b1c4d345d992e625ec2dc89748adf21f44b045638c3e08622adc5250aee3da42acc54b0aa7353c02f45458cda06ac30f81088a832a8c16b8f9b1075038621a842f02fa0382289c17d1be5142e276892c89e7380c56f893289db0b5c56f40e19be6038420a801509760d02275c4611f7d139e66a897c8947171425144b78d56179425b44d788b23eaa253c1b70b8631ea243c5210f85120e161882287e73df41ce43f189e6009c27b43ef84ca02b413b42718fba1c3c0d88af9149614645bc8ae91cd209c416587c30e36101464943e38b02144a1e1c6e70d51069e21980dd034d0dfe16182d715a6082c419877b16421c441398b831a0d0dde1378efa86e70b5c6c2836b9642082a1b4c6e91ae10d2e2928818864b180c5584317838215a20adc15d02b60a2216fc4c1004e0c5c19282de83f7344c32183c303f50c960138c6f09521bcc27f8e57117239940928e1e862f0c5c4cf42df8982009c16f89a10ece267216fc2df0982009c18b849f0d5613040138e57064e0c941a58369161a33b441d8a6b131d) (ReplayFast.packedGroup 6 0x39ba1f0c9331c06097c4d084550cda238c4558873123a20642968525011a263406d81b7086610d41a883550aae267c7d5802b1e062f2c27a43b382fe0aaa1a8c20b05862f520cac17f03290a9e4cd8993134e26d4574421585ae24e200ac01509263afc72c412987c22a2200ac01500fa04a20c8c357048504360148980811b14bc298807480770d4c046402b904a009c254802b16161b9c0868ea1080e345c230868b08ba1a1476b86ad007617c42f980c301761eec44d8215082500ee254802b021a345c76b86ad07663a8423088250076327c0c8854080770434750803b161506466758f1e821b00ac5858d2d0afa117434284a90d5a151c334402b96161b9c4c0802b104a2c2c062c6e7130500ae58586e7005612a44128027021a111c23086850322345c1a88c9f113633ac27b8dd50c3e03142a08059054e27ac0fc461f895222922a0cf3301890646585810d08ba22a437384a9064e39940928e1f1992122c2608ced12fd043625484111cca049470f812b16161b9c0c8857d0056327c09688a9004e19b435f8e9b0d4a130429783330636187c3468043021a031c2a0890d10ba24ba454cb0b0dce009c4c448a5804e04b44d48ceb13c613da176c45d153507be2aa8a8b03de0bb400348978d5630ac4ef42398dce08e2008c6e7104a004244ac4dd16b50ede08083b686ff097c1bf44a793860b0c253882c82a7054c0c7c171076d054e1db8153031d2236277862316b5221e1c28e189107351c13f817f01020fc243ec44701c310bc21a80e102fa37cc20b487192de0ffc4be40a7814e01d2436c5ef13bd2196639892e862f0d0c18b473d8da205fc3674625800e0fc431289f4885b1cf44b943e188a215ec1a78cb107c210b242ec2d71d1d054e1db805b02a6370a428c91d121e30dc48d484b89662bb23bec77d0ac9206e62d880707b60c72406c0d116022c6460e4793803210ba271c49508f9092627084e28023118c717844d09ba00443c98a8d0491202e147846517b5186e33586e10d25138e27180068ad703ec07e809501690f7e1ef856b1d6e153a30cc6190c36001a401cddf18211f663368c06865b1bec19686fc8fa718a45ee45ad8b4e16b41d9839a8f971b3c3688b8f02fe001a3e4c5b304aa2c3c4508b790c02181432284970ace0fac1af81c11625042e230810a8f8f19bc1aa8f971c6105de15782a902ee0bda3c9ca8d0f261e5e17682eb000d1e4e5468555066e13c627880068f0f02ec03a47838a621b960e48bed0acd1b2e29783530d8f3a6426d842d9cde10b474c46a7944625ac483843d12b51a1e06184b5082918d648586031205188600381cb1e01187e7cb8da08b0314b41d98de10b01178e6b6886a80f3159c1ef863480ef180c4ce407580ea01e403b80068b03166c2b2411f823e12422a4c6210c3e001a1d2c3a516ed151629687928a47146463a89028a0f10fc4e944b79ed2017a256c57f14e10f8e33b8ad0877b031c52843ad88b6338a1becd3d06f7284c6a042f99c163c3a12ec26f0cea1b842268d2684933c9c1db42398d5231742f841fb8e1a1ecc5898bd906c507de2628aa2826f16041bd833d07c62854029837d0a0e304a084c6390611040e2268faa81033a0436883e10da500d64ef8414804b26c4012402b804a005400980350db212a44d48d991bca12b461d4025804a1ab40158d4f0be100ae0158025010200d435686e5020617e41de84108207272c0618414813f030c4e54081806a00ee347827c8057009435680350db2016410b827d05520abc015868702560eb417b4025806a12a46aa89df03d209f40128687047100d6355803b095200d201dc6a90d56004c6f48c03195e028c14140358d521aac6aa821713bd009603c807700ea0092015ce1d0551006e223834f0af6141400ccbf51ee1004626e81f6801b25542d88956800f00340078011007639b40038e490ce200ac00c801b1e42149417c8601006a203425b881d0ffe2c3c2d78d4b1d1100d600d8f210022001c7248671001a003c01d852505f218040158019189a354c1248e6d004a1f4c353867d0b6620743ff8b0e803739b40078011001a00ec62680071c92354c124802b003216c428c80250fa61a9c33f88170fba14f40da8ae510421c4440e87ff0ce200d400d8255161e2ddc3008605074630141ac80811a26148a040c00f0022003401d8c4d000e39246a98027059a07ec6f5402b800e39240078011001a00ac70b880c805700943e98e6d189a001c724800f0022003401d85490fb21a9c338861d03561f2c33f881714961f746a9884b0ad2009c46a8249006a006c015810316f21c3c2dc8af315d23a244628495028e06d40d788a50e2e1c6c19582830dee101477880a90f86358c04f8a76800f1ac401287d30d4e003c008800d0cfa205451382d715621ae404086010982326c7448e3f098a1e5c003824905ee0422003c0250fa61a9c0038da50cfa2054513800d189a003c00882d70d7213045588601193638fc267803b0ad239b404888210e22015c40b87dd006a006c01580291a3e097438b85710af21f2c3ec851915e5040e2b88e210f950206008800d001e1f1c01287d30d4e19f440a89cf144e00ec62686b70d7218042608569193638fc2628e890f2e0204462826713c235646b140818022003400787c7004a1f4c0038da504de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a740c480ef01a2179c26887f308fe17841878366839f1a044108711102a273c40e87b31546130416b8a651e322acc3ad88850c6e1b245d18d3702d20ba42f38307051a09ac13481cf137e17820e7c0310e2e1bf43ab86f70f72071c42f81cf06ca0c341b348578c3a2792401c439087611042f384f70cea137c6d447d58a9219d401d812d0a622aec56547bb928a16e44a1475b8b9a16fc4c5473b950e15a2366cb7b1981121e1348486806f0d4c1aa8675006d1b26360898b0b9e1c62360c5c10b72228a2f3c9670b7225922f0c9570b7225522d0cf6f125d13de48185b91201138612486d4891f110c1aa842e86ff0b5c105408f89960b6c35c4011802225041bf808f08b20dde1488bda81631304282401192860dfc047866d1b6a0a44423801106ee28ac4a0401186fe23dc0478925129600444168857118e224c058893a86ef11644a04011811e2494008837712950dfe4a0890f08c2023c492837f1c4e252a1bfc01110ae231c44984f706fe250c4a683d38dc2285a047ca0d011e389c4a0408f928219344a3845904fa243c029894b07a615cc292861b129a190c2a685af091e17840478944891f09f402989410c9a252c1e985250ae6153c19f84590d0e017a240c03d0a4a15cc3368b130382153459585af0c022a021e9c90f128e095422c88f70022215c4638893128636bc794882d105e20c441987df0ec62c843ff87111e7a2ddc1e083c700d60f4c02b848107d61bf401e89b9038a2c4a240c3e500220fa41d1893b154e2c9c33086c887a70f1c30088f7118e224c166864305ae0b4c01386e10daa234449f846309ba1384450893b127a16841ae835f07fe2102035c2d5030a0c1a008c941092a215c463889300221b9c370894b129a190c0358925090602a435e8ce7127e24f469e8b8b121d01ae035834b12821164695806b092a360c1bd88f7080e0c9c008890f0dc2253432186e71296251c33688c71126250c6d78cc91d1e123c4a2893f0932125c1e9883b0fbe2c8429d85430cc2146c4ea80c91c010f4e296840708b234ac558860100e50dee22c8d2b0d1901ae4a08459121e0044370894d0c861b9c4a58d2b128e12543368857118e24f41bd8359026e250c747806b128a2a8c0fb84c1127e2db46778b3f00e90dee49e8941002211644878d2b128e09543708643129a1b9c4a58857118e24ec50688f70b4200f421e837b127e33bc75680a9064e03e439d87390f661e746238d1300ae0fa4649437b86f607da008c94108b234ac4a384950cda118c50b893b121e004450688f7007a0ed449e85a1087a0f4c20d80a90186389c07c8c3912961cec1f28daf16a50f4e193803d0d0e105461c80a907ca179c07c43b588b2101c3438c39076a0f4a008c94108b2285c4a18d2b128e12542408407064e0042240c93d1282116450b8943124a290c4878d2b128e1b044a58b0b127e0ffc2408de312891b064a08459121e285c4a18d2b094e251a0fdc03d0a4a30540fd4011921e2494253894b0dce00444a68c9106f22512266c4cd14b11a961a784d31d310f361e682250e451a36228866f00823164593857b069e1e4c28189e88373171c15f81b918ed1a2e33d8a4d13851a163ad81c68c4331ac29e853b03620cb22f9c6751b1e19a42efc52f0a620282247c44314fa134c24f848f1d790b762cb85990c0e18143ea41db84ce1bfc37d872705ba076a2cfc41518fe02e21e9c3fb07a6136c217459b9a7e111c1f8456d8db22f422aec5870d990da612f8a6c826712cc1b440bd8c4e2c6a03ac0bd00e904860908074824f049c03a40b9817201d205bc0b700e904b609680748147028c03a4013802604ca098c013026115064cf89210f7a2572288c443130d13ae005890488cb0b5c4d343e1938224b21b5c50d0d1e144208fc43d1e29003e08f810b004e003c76841238aba200a08fcd4f19b902ee47a81a511ed003e05d85e10aba33742938ed30246047c1b5800e824717842ae8ed30176149c6ef859f1b76003a05dc5e10aba042c66e8f0907c201d409180bb1462339c36043e187320ce417c424f849e17842ef856d0d790dae0f8862a849f17842ae8491091a166c26985e10aba3b4c6098ead1d6e3062085ccdd024a1784127859f092633740928ed51796042c003424f8a4e374c743410b8a4e009c69c85df1b9e093a073c10b051e11845a5816f09d633940734073999201cc6ae85a486a30dac6b040c584be1192005c3e106a2002c062899e811b02fc18f400b86a2002c4d0826f011a25a434d86f10a8225dc2628bdf15451506230800b1342238c455887319de02a4241435180162684046896911c622ac4398e030a8e26342a0828f123a24cc12f81b706a2267c4c18b0b07860de44bb85af132a13d61ff85190c3d11960db8350801713d4232899f166e023427a8c530086151c4c6891d12d2009c4bb83ff0be6265428c800b0c3f097c0db8c628be719b429686271a8e31d413f88830e7a0bac31083f107b22802005c00b1265119601389770d3613d4046896907fe19b44c1846518ea2a9450b89951d2624cc4c6851913823d74416454788c2285a2a0c66d155d13de161825f16a90f8604689331086010c005408d87c2115404689fc87c330041f084f58dc2260a06dc57b18c204a406d8e3687c328341f0441390320236046855701b6) (ReplayFast.packedGroup 6 0x70429b85850acd0f4e1a787f315c63532186c9350882249c2f98a10848312e4496415f831e1dac49a40df831e24d447a890d1256037c21f870911ea034449a843f004e24e417a8601042a230c429888f1b0a362414686610cc609ac0e0822f0cf6205c40a88210fba289c55089f30e222e8c21289b90e460d0c37d8569061a0d1449385790aea24cc49782550a76344c25140df925219d40c789351256009c49c82f5042a23d406f89d7087224a430089351256009c49c890d1186223c4988c710c1e18341208927007a232440a881f144e29d40af4241804e31b41a78579089614c42b48cc10396249403d823b04821f5415840df925624a433a818f126a2434013893905ea180410a88f507a60fec49386a518da0d3c2bc85310a5e10bc21a85691982037c2728c09150e0aac49243fb925624a401389391186223c01e88c90882205440f8a2714ea1c2c498860f0c1a057e35c815f0e590f4e33a802713ae31c20c7c291121a0f4c49483fb031e24ca1fdc929108e18dc2238bdb00b624b21e9c3d3023e24b21e9c8f5108e249c21e80d112720854496837d08b219344958bdb126621241e9892e85eb1ac410a8844831f111c669405b820211340c782f500b613ec25884b514c238c439b8cf1082d016e20383fb0636339c080818f0682016c6cd80a114c219bc1488fa70aae20621fdc10119ce113433789e9086a137c6f943b5934e264c4d084a712450bd6337844d0d2e063c0808290831f0404337818f18020ed425882f50aae19a217ac44d0cde27a421a84df054f37cc7a08341082d063e22681010cde063c4f4843509be13ec6f98ce6831f11340c786cb05ea0a9c67342f5889a1b2c2588341082e0a9e35f8074831f155c3414101889a19bc0808aa5051e2bc46c18ce50182142427d84b108ce33cc7184101889a104c06e866f023e040c08084650e163de2080c11f089a037433781030016040417a818f1272248c16181b70e160a9a0c7c18f121a085438583d39d1e24c20c7c10104be063a17ac66f132624bc4c88e4f031f0b5c5eb89c082031c2c74940dd889a19bc2b986930a4a1b1c36583550772040427d843301ba063c78941018cde113434c85250d961b1c1aa8b89020202e426f818f8f06001a080c44d0cde10cc080836a823f047c22c83d2823f179c08f84590dc2187431986310aaa0924003807d031d0976319824882a7091417a411f8dc219ac27083fb023e389c4b6411f84ba282c1fd85230cd61b841db801108b2179c32681530982389c4ae811f1211148e0138e2712da0ffc4bd43fb8dc2116433583b704ba179c50583fb004e19340a984c118ea0044033861b0a460ffc4bb8b291229186e4898b2912d1148e133861b0a4623cc27587c30f36365230dc2cf04ce363478a8519087a255a2f3c4590af6186a271c5c30789054e36a8e8102a5138626e86ce88c7290c1dbc6d10d9e0bac124425d8bce290c1fd83b7121a31d422c891b0a3234ac48e85b1004e245444588bf109e1b8423189110bce004412e891307fe1ca43a48c2f0fb61e9c193832b065e14f457c81b1022a138416686d50982138c20844e18cca1e5464e43b787f6138430f85e7002231d422c8d2b04ba259c1fe896884bb1b8423184591a5619ac34b8a3b09ba3e341db825c8c3f179c0088c7508b224a469584dd1e922dcc364893689c3116437084e11a5629cc3a044e189c21b8453982cd0bce004463a83fb08b2009c6958e930f5e0ffc30f81a90a321b0c4ca44e18bce004463a83fb08b21b8427086d50ada01fc26e8d2b08c61d043bf896d12d238ac4b3477f804e0fec63a85e700221ebc74984590dc20ffc3bf861f09d6129c0d447af92f625dc71589748e8311643a089368eff0344749861f0352146442c89570efe00f421e884087f719341fd8e2713210fee4c685e7002231d4033836d0fad0ee61dc83fa8eb7255c5da89588eaf0c6c2a745558dc20cdc12485548e831b8450b890d18ea3d242f380110d932ca449945e78dc207bc7d082488bc32c3c5a88d5a8bbb13745288da3085d16861ff84c7019e108a27bc3bb1b2513c616d8f7489a3043c75643d589de13c21b4c49917810bc61ff843b1819019e442869b00ce121417886eb1e310bc634d888500ce121414c869b110a019c24282f102e61682178c69b00ce1214442826f05221f620b4c6df0cda07bc1ea87ca80cf1a6c4428f1900ce177430e8671039e1eec16788850d36019c2ee861d0ce205a4535879c82d3221478c8169039e1eec559875b1ce2084437e874d0cf6205c40a8a4b139e0bc434e88ed0606031c78880d114a2179a0e7c6e3171e0924367406785ae019c0b4c0910cf5019e54a82d70eb62994033806100c61b22033c2d700ce1a040e788210e220842033c2d70d6e180434d8aa30982299478c875b110a019c3648ba3099634dc0b485e70bb20da43a085a10bc2110427b849f1cc1019e16b86b70c021a6c55184c11e322acc442821d00ce08bc1a885a109a217843a085e7087e34f427b8d590bb11d067088c6c89a33c6433b880308760dd42f3848f8cea123a0e7c75b110a18dc55986fd0f72217c3a687170f5e1d0455184c105ae299435b8f190d02205c40e881510421edc3d989cf0e22073c03480671a1608bc112866304ce09ac134828d06020c1c37b8119018e)) (q (ReplayFast.packedGroup 6 0x1ac407785170a4a14bc2988f2500ea2cbc55340ef810219b4301891b04aa0b5c03686b10c6a044c4cc86010ace07040a48e930d3e20b4419876316421c44589828d01de0c1a0a4c6030102260422c891b05ae01b435886350226266409b854d1f0e16bc2408aab0d3d01b6040860313021ac431a811313321824305806d05ae246c12a81b30f361e645258a27154613040c7814903c60b146684149858e052435041e391be21bc1e98c92831f172424b86a112ea063c5ca41b39a360f040358719092e25d40c3c9fd0d7a0426297853100e901b624a860313021ac431a81131332237c43788a70c12182c63882c3030e20b4419877b0e22218408483770156125c16d84990e322bdc03689b91a361dbc168891b1c0a06cc00181e304250b6e16d81851ca10dde7568f0d0d79042631c85c90b9604241e081850e31061e301811313320b0c04089c102933aac2d78b6a822719b4358808101bf135c5df40ab92ee180c4ba40818156044c04086d90af615cc33580df0fc221f42ab89fc81bf02ac300811316e6020436c80df09de15cc335873d023e05244968011023e245c4c083fd12fd0526335800b0522166c34b40818af615cc0558601022619ac36c873d16e6047c01583f1010200340a48982801b25644a88957122225544a7800d09ea249a0a4c187141a02ac0898573023e0524015835b92e2245c4c0897f125a0ffc59841878156044c300866b0db21cf45b984c10ae6047c1f881490056020401c897111fe1f6c1ff843d1611020633586d9004a02020a4c11f12c5044e5df8e27015702ac013857306ed039e1ff8be0815715cc2bd8381023e0e2434485730702047c792857b0712146474980e7115621cc47184eb12b224744bb89a1007a01c4307860d06b620b441388310fbe289c38788a115e6023c17e81af036a0cac39387170dfe0b1c24c8187022602ac0a4435b823e26844ac84eb11c621cc455869f11ba126424b87050dfa1c5c02d873113720bf44b48185107610f439c856a81cf15cc1c0811f1e4a15ec1c48e9300861814301860712460ed44be825518e2039c5bc8ae9092e0b141de40e7823e257c416882f0fbe1efc3ff88a116ee0c9c1ae835b00b6039c4b7887115c2242a1dec11f12be23bc43f88b716f2126438286fd141a1cc44dc805b121606144b7803d087a01ac3d0856a8713047c7928e93132a266448d89751336129c12a86090c1624c41c4869f11ba126424b805b0e32259c16d8a0d174618d441f81851eb50e264ca811f1336255c416882f104e1f7c3df87ff144e1e945bb83e9077a14ec2a181b5071212641e9c08f0e310e2628d865f11be21bc453808f0e321c1c4dc87b518d60e24089847e877b047c4cd895706ba0d6c5dc805b12cd0e064c0857313060e044c3891712fe129c49643818ae63a4c2bd86050c0e261c4a98381141a23fa1c0c91704aa15cc4bf851912e2227c43388d704de00f41de8499092e0e0457482c50e0a1bf439889b9030a01ac3ce879f16a61f7c39c853b06ba15aa1c0c03d0a3220b441787df0e721ffc387853b07022dda1dec03d04aa14645538b79065e20b441788330fbe1ce43ff87110e1e2ddc1e08381836a0d7438286fd0e6226e40c2856a85f70bec4d043778bea13445df43758c2a169a186c6030bd10b261648ccd18a10bf604787231a3e1d8217dc11f130502ce2238376800302cc0008f5285eb130c26387268483182426485a2831f1af424f8ead14621afc7bf80a282bf115469580dc82a724dc07dca571259037e3398b5b0da20bac1ea4057831e24d447a890d1186214c44780df02be054c49b867b102e20544108a4b0f6e289c3888241125203ec49c82151b123894551808f14ca024402b84c1125a0bd40638289051a198c13581c50e3a26e43a386fd0df6046424b838108fd0bd633a8a3281f7243447a818f126a037c0af8153126e19ec120892901f6249449683bd11d903ee47a818f126a037c0a98937121a057c33d824112520c3433a881d0ffe3e7417e80c705f603ec4988dcd06ea0bd44f242fd85fa24c42968b5c85fb3e7433a890d05ea27940038355086d0bd6300861d05e903ee49a8937048224a41868f9d10421c4440f8a75103a1ffc40b87e71496230c429888f05f624c407d8289051a024402b8661038a0bf4003815910ae27944438dd91abd0bf6247892c85f73e7433a86270a5a13a44f282cd000e0a340e087d281f70b3417d834f124e00f407d82fd0806381c49642fb92620b3433a893705f60f4c300861d1d9224ca1e9c6750dae0c3626e892c85f7095417d89330d4218740d5806684832054550881d0ffe10fc06883ff1622141c2d083c91a820d0c260892d127219c412082cd0da613a436b86e31262180417ac93304aa3b22120cf3101a2208438888170fce230c429888f13c20a3404880570cc207040e28d5300da26e4498876f0dfa221c65a85bf0b31054e0af80df031e24d447a8153125210fc0688f31124a090449c821506f90906338892d0dba0edc3188633037f09247af800682a706fc49686750dba38bc26e8a8d1a22054c52841bf831e24d41208933121a19d40af80df11ea230c4478939042a0bd46c4860118e2182c304892d0a5a0c34340881d102a20843868a270e221ae404784c100da1d541e98927007a1ef47238b13037e) (ReplayFast.packedGroup 6 0x3de28c871f0e361dbc37f830f0bd2166430381de81bf1c6c38a8110819f127c09584d90919032e09f814301f902d605c84168103005c29a808081671c4c4b340ab8af604a2050cd4f0715003e0078f66811b023420a409d888e19bc718843502fa0a9a035c9890c9a19b44eb806a8103169c2d583db073501b603f807b09f101ae036893900d620b43ef899b1342248c5ac89930cda15cc4c484d7133626844d385b300d620bc3ff80191f1501b6035882f0ffe266c4d08019124601b44c985b1010101b64d0892300d620bc3ff899b003201b44d385b301032c3c4d0406d9a9e26242f883c280d701b44d389a100d6266c5da82c5132616c434f81470a3223bc43f88b70032248c7c587fd0ff61f7c3f3870f1cd227ec0d7871719260e1c23886f704d61caa036ce27131101ae4c48239133626844d3806b081a24e2035c99b1342269c2d9898908b2006409b895f12462c3c2b9852510161ff4402854d12161d8c388803d1b2a2ae4589801106720cfc0e085fb0506160c03a403b819e032c4dd401980da006408f86010102037c01d899b0c0e181404e80a1127201ac298852f00ea0a0a035c06d0032180404080df0076047c4cd86070c0a02740508939016603dc134826b0cc619844b7866d08b21a64147890b01a2248c12a85b311de21fc45b85650ace0d0c0e080ab105a20bc41987630f7e1fa43888429174201ac1e082f512be26e437f8cdf070e0c647928599065a080c68040ab81a216cc38986a10932125c16280ab0dfa1efc4dc84c7085102ce0368019023e180404080df0076266c3038605013a028449c866d08b21a64147890b124609544b780b50f3a1ff441683c101ee0ffc08185650ace0d0c0e080b30f0a1e243c587dd0e1a1dc43e48ba1132604dc4af41038a4a14c42978f2500ea3f0c5bc40f7823e061c4be40b5823e19b422c8699051e242c4b78b21016607042b385170a6214bc03a86bd09cd028608f896f0b6623bc43f88b70cda1034161825f105a349459080a915b626e435e84e70a2e147c29085670df607047b1409d80da006408f866d0102135c4d340198076258c48b80a101be027400c8843125a129c66f897e8033028434d86010102027466f8e9308ba010405a802701be095401d866d11ae219c44f898112e223fc4bf86070c0a0ffc28c80190fae125c24c80110156040c3ef872b01ee14ec29e826b04d226e40da832c81ef16cc0ac806b1c362afc3cd8c9512fd02ae3ce882d00d635f4350401981be0954050809d0cda020407b8297004e180446b8867113e26044b888ff0c0e181438983ff01a220b4413883316421efc3d2871100d60f0405582cd0dae130400c8343085102ae1ff8d1b13c209ac055410380fe01ec1f88f9c81ef09540088ef710661c445f940b581421a6c04e86f105d90286040809d0cda261c5df845d031d027601d89630c02020401d8bbf0206261c06f808102be027433688d710ce227c4c080a1016a046449640b58b661804089825f105a20bc3958b210f7e1fa428b85210b1e164456d856505ba0d0c7b240a181be26042d98953010200ec04e866d141a245c4968113014220b4417852507be1d8c3ff81c116260d845bb409d977e00ec30080810206261c5df802712e2037c5df815f0c02020433689530392044c46b8867113e260447f86070c0a10f40e587c10f8a1ffc39f878d016a03dc4bf8ae9058e0b1404e40f78cda07ec48b40b58b660fa45bb8916813b034438d87170e5e1c8c04e818504d602d407b41cb887a227c43388d7174216841a18723183225fc5748b79058e0b1424b8716839320b43df88ff01a210f42118d1510a9057e01d8bbf004e302c4b141038cda2dcc2b6817f07e201fc1ee8f970ad214c40e540b39e7e25ba051c5310a5e01d414040a1977e258c013835a807719b40408a47020602cc08f815f0cda0204300803b18020724292853103c615a41a782130152028c050807514c21b141558011130e3a4c6cb892c8427111c5c484f7082d078e2988525088e047c33685611dba2e2420b83bb0082006c1a041c996ba02ce081815f0cda0204300803b00da078c600821300b614942b387c70772072453082db050602ca16dcdf302de2ae4207836a839313ec6ab8ce7039201d414842139512284428285df09f6339a0f1c6f11801040e33680810c02040c5df866d031e1b645b9856d0e7a2a34215873a82bf19b4040845502be040c0c78bbe82bf115414780db00da078c49c83b502be1bc450b41e3823e261c08f828f01be24b448b84a703670d2c4bf418f8db21a4a08cc28f153d044e206898081bf01b417d40ab8e3a221c3a3811908fd01b604086b10cda01b405580df133d02ae34d806d001619b4358808102261a4c37880ab12d20dec077c34b00b502ae03686b10102380c275860101a203bc05583ff098a34f441d8b210f7e0a3418b842881df1ac434d866d0102044c34986f101de061c6384149821227f2089c6b108b22efa077c06d01de11644c140ef80da0204336869904de002c148406d8cda1ac404086030226266403684610d26246c0a486f1094e03bc62b41498cda1ac40408f4d18e103be03686030226266446f886f114e19b435886010a4a202c5958c7103820b5c1a8406d8c060204336898108b21a64148806d0c06260422c81131332))) (q (q (ReplayFast.packedGroup 6 0x238c3368087118603f426b88d681fb011c032804900c6011403080b70e32022404585730c7e048c45140f5816e021c461804700ca0124031804500c21c6407a80fc82471eac5ac40fd858634bc7aa40f580ca018c0308049008a16bc36080c18a4a2da2043c28307c6239c05480c1117602dc0b988e301fa201438887fd0ec61ce40448085010e03d4738828503a903f631b801919d102de07e852d0246239c05b88db030a30d4471416382c619ea0c2c089011619ec40e854d0ffe298a05bc12311ce02dc4758089011619ec40e87ff030a0b9447141858112048c473808501fa19ec40e870d03aa07042a28185030f19c4477412391ae1934471811f11de19b409182d71ce10446088867a816f03f405b8c2111b5058e50e8c5e816f02dc0b188e6824703f42968089010a1e743cf87630ffe075451b8ce8816f19dc0c388e30a6e03f42968089010a022c33d881d0ffe1c343228ce9066a07542d786010d5207042d285a70d5a159c2b483b10ce209f41908de107ae0a0c3798295024602da0c3c0fd104a239c0c386db11de061604480870cf6061441041878a5a18542eb815f8b4e195414f823304b503f6023804900c2018c032804502be228c0448087011603f4473857711c6058c47585c311ae047c0358645100a061638882d7060d058e6f186e711ad03f633d881d0e1a057c19a828302be0cd407e8185119e030445d844111962844289850481fb02a404280870cfe207c53a80fd02c5061621f8163818222ea0afc5730ae215d447388cb13ae19d4467843b11c6239c2968089010a022c340881d0ffe1ecc1b3832714c61542091cc4f024607c209dc00113b9045608a8499092e1c7a08ac6a30d3e0b1c2e6871e81ff17dc2f58e3281e7110450f867c800303cc09d8a7f0576098413a80ff12460adc42c88b7004200040d78a4b1b161a8c1d58145022a35aa09fc327083504ee5258d8b05761a8c1d580ff041e008400081af0f220b446c8885b02761c7c38287eb0f9a072c10785390b1a174208ac0ff0042292c6c582bb0d460eac10781af022a324a000ca7f05762dfc0ec879114960aec09f80f30c6e2ed468c86a31b160eac0d7849900421c7c3b781e3022e11cc3aa87050e6212542e18a7f04c209bc14b87c3030e058c7468cc1116e264c64182750cf60c540af80a9000220740c28ce70f66257c3c78ca683b3292c15d86a31b160eac68c81af14fe03fc0108eec81ff0aec6ce40f394fe098452580ff18520aec35182b9035e362c1d58a0f041e01443f6871b192603cc455811503be1742079ca4b05761a8c53f81d9057206bc1308c291b160eac507820f19261c7c3b787550e0a1cc413a8791176a00040f1847303c21f0c079818716ca19ea0f1c2bb04c20a7476f82290b11078653f81d904c230a40d78dfa83b30b3c52580ff0d3604fc0138d8b133a170c4c7826f052e3a7c29385af0f2236440ec85a70b5618b418e8daa822b06bc52582bb1b161a8c24c8253075606bc3c882bb04c2045414087c281ff03fc52582bb0d46362c1d58637035e1e4453f82610f8630a415c82c91ad235ac2c682cf0535045629085c1042503fe52582bb0d46125408a86e303c213742218a510a1e05bc07f8ce683c3292c15d86a31b160eac0d7879114fe098456c8c290572083c649871b07fe22641404115804e25c409f8985040625fc15d8a4b10ce227c35184991b160eac0d7879114fe09845078275041e1c7c38d876f0e5e0a043e1851703c6067c6d58327067a254c33d881d0f66084c00081e1088200f411c811484271e44619858d04250a06239840503363b7a11cc31506c5084e08a82a0840729fc42c891683bf29fc15d826115b235a4210413f827e047c002879114960aec6c586a30b5e019c24a81df1f79078e1078e45030d077e335811f0dbe38b455686170da20b340bf8d9103b216a47db83d9080e189209fc1c900d500160e4813f000a07240edc06b023e25c20cacf97032900160e481df00d619ac08f844708ba118444f886712c623fc4a983ff04c21f0c53f8a0f033e145c15d886101a2077c22e8447087214dc0d787910ae62ae419c8c1b038223943c58771079216841a281db0009077e53f8a4b057609843518fc504e9072652589c10b5e1e441688d9103b207240ef853700ce14b41ba41df949627040e4863704c21e44168820515a60eac0d7885b027629fc614871f0fd617446c8858d00a21f3c0e5ca4b15a61e44168885b027627041d582610f8611cc24d41c99496270456983ab0f220b4442d813b04c208140d782bb14fe364413a801f0e3e1d5438b80a9092a2e24507819b02c606f40c385c311560d244b441af94fe292c15d8261010e02240d788e703960b445698305092a1e645138bb30391072e477811f11ad07265c488cf1a7a235c35e88d2835f29fc024804500c601940238061035e228c42c88be835f07243b282a314960aec35184950a4a06ba0e4c8d703920ffc4678a7f14960aec1308ad304ea125472d41c984c21f0c28b8b4d092a235c0d7ca7f0576098413a8dab01520c9c19e8ce71196233c33d843b103a1ecc3b441878a720b8a0c2c33d08ae105a081c10315a5057e188831282b304b4157413f804e01aa094cd09000d046603589a482273a6c61d8490822328843224103892a106a007c527001d) (ReplayFast.packedGroup 6 0x24b40598889135610e41ad89df095202044b883ff016a0c9c19e897f036e0d8c28b808886c725c440d8941182e1e8c4c4435b922e19dc43c892d111226ac21c898706a225fc19e811d09590d463c08349836e3eca0f5c67710f224b448b8889135602a405f80b9069209dc4bf40818976277c25481eb01010d1633b8889187a0d1405c43498a560fe21a2c677111202fc054891710f224b44d5843904be0d1413b83f912fd0d1628b852b12fe06dc1a4433f87fe1f0a059c677111226ac21c80b3156a24b2059c25f01662594489833f036e02a45cc835112da15f41a284150692277c25e851718aa272c40d82b312790d46059891312ca06dc1618b9886932ce433d434584be02cc4b2841701520cfe4898277836e1e0413b40b3867a321443a8495023a29c42bf89690cf6205c52580b30aa1040e161827b18a202a429f8327020502ce2f88cdd016625b219cc5790c3a03f410c43358b86095469840a1998a02844b989750a320cd42ec897b12e22454431864d12ee006412a8b0f1af21ff43fd82c50fbe292c34f8e6900f50cd6713897083b718240f140a183b619b4431833912f62454050897705ae156c4958b8b05ca1adc0e086010295028619f833506721ac431b86f1014225ec33688630c02006429385731016159c49581c105ae0b9219fc33506721ac431b86f10142245419c897b10163b1449540a192e211645ed85730a4a245419a86eb12ee095419c897b05ae0a44050897712ea0064709802886730cd43738970866b285c22c8970865b2c8477943238a82242218ec5e112510b7e03a8414846b3cc43c487ff161e245a0fcc4b30d5907960638c1c82f70cf452440d381a6079a0b8c33b1491044e288896c819f04b40894077803201da03ec3a700f7051c1144015819e01f409580150d3612a4015848d05be01ec2f786ac802b04ac1d9812b002a19b403e83230925005600a80cf80fa3d641cc8c111c1607b46824015819e00540958985055605fc2468495130e2d0c053c0670d3d01f6095802700fa029c65581ed0115029e0bf8a2480fb01f45e581e480ef01dc4cb4015814e0054512407b802e01ec0fc8d04821728fc73240a78cda04ac0538a3f16660aaa053c12b055619b4095807d02fe12346248f3703c900560bf812b002a029c20b848d15a205ec0b880cf0696336c5ab831c814f04ac0bd839316660ce40858235014d0c762048cdb08d10056095817f091a2b44205840f063a15d400a804305263caa00ac12b091a103c20584ab1b36312400a431d80fa153c1b8852903c9056677e81ed02b10c660f881e0862f079c0c3431583be061a08ac0d1087a208a088c0d1051900b60168110808b011408a40f7808a00b407b40df808a037a189c02d008a0dfa17ac02d008a0bd2188c0451cd500ee016804500750026016804500110bf6016804505f90c16022802d0c410bee022802d07990316022802d01890b96016804506a10b8e02284a285bb01140168a5e85b7011401688d0857700b4022848284e301140168270857301140168372856f01141b7414f805a01140a742a7808a174a151c045005a0fb2150c045005a20d2105c045005a082a14fc02d1a050a5601680451a3d0a1602289d0850301146fc4269808a00b4409425b805a1012129c02d1add00ce0228032847300b46354229808a324a109c02d0e05080e016870083eb00b437d41f1805a1bfa0f3c02d0ded078e01680451371078601680450e4d077e022802d0e45076601680450e39073e02287048397011438f4051808a01420dfc0450e3506be02286fc830f011438b409f89521ab404f857c830b09f466041639bde339a093c4eb12ee10f41ff84c5101900c62298653069e204473785311e2500be26d84df000d00b644f802d115e1dac09388ab006200bc14688ed05ae224c03188b6824f00b4457867b143a058a016c89f005a273c018802f023e2c5445b402d913e1d7c018802d0c9a049c4554163806200b4093cb131115036e06d82908247154408ec52b0a5202d2088c2690bf903f62bc8ac3046e293a07ac9df0d5902de0fa81ed024e04741c7805e811701ec0bb40898e522a4a043cde10bfd021629685651e5a079c2ff40659f2a1a7a022c045117d018e33880618dc6073c5c78623037d0126090805e808f0ccc2084045808e01940248063008a018405b8719010e230c04288eb0116022446d408b836e38845478c5e8113011c032804900c6011403080b70e3203d4473808511d602244718571188a2ae4193804700ca0124031804500c202dc38c80f511ce0214475808911c6022c19e88ca8117022c07988bb01fe235a044c089011616cc0884085810e230c07a88e7008e01940248063008a018405b87190112021404580fd02c6238c09185250aea232c33d881d0ffe1c343d981d5038206141b2876906860c9c2a885af0c7e180430181871809061607a88e7010e230c07e816311c6011c032804900c6011403080b70e32048c2ba88cb08760d2c46740fd81fa238c0b1c04700ca0124031804500c230c445181b702c503f602380650092018c0228061016e1c6407e812380ca018c0308049008a011c4518ce1151e2d6207ec525030903d602380650092018c0228061016e1c6407a88eb104a238c07e85af0b62030446d40fd816e03d447588250032)) (q (ReplayFast.packedGroup 6 0x95c3ba873280ab2054550881d0ffe0f2c02a8b97197d0a2615a80a112f2218c12a8e230cf6205c40e882114961ffc38882bd04de0a24114414b8a92052a19ec1a512190cee69e8928861b104420a833b0f0e017a185c3cb0c0e078a17cc67102950bb6054841a82db05b420a42998ce622345c7800707aa3d7a0adc8210e2220544e782d502b60c0a0aec30102ba0c22144c2c71dc509be2e483a4819b06241844009819a0022126c0510f9e127211dc515031a1aba002c00519f1042e22c866d093e3ab40858c7f13d604b2039c07312c9084e2d38dbf0cb107be00881a500d507ae12f82d714790776336857b18b211441a786df0f25056600c8b47014d046e08d874303c504fe1c3802c824723046ae40f985121cd407c411d9c4e0172088c7e50e5211d418640b5816a0622051c60b038a2c8a02ec0a300b9006e336801b0a0a2c9c2bd84fc816b07643a7405d803a01746628dc6816719b426d84df0dca001a051c64d130d021e11d88e080bb047c4c3401d8cda2c7200ac66d0982007400a8bfb01421b7c48b898304aa01743fe882d010e258c24b8499098e130c43380b312fe129c2e18b0f043624b4350860106b20b140c38a0d0dae077c0e288ff059a044453c80a2816702d400a80a1010e219c4b184c3098e126424b805d105a1e7448b801d17f61b7c4c18255125a0b0c68c80b2816b0054050808710ce258c26184c70932125c24a805d105a245c00e8bfb0dbe260c12a8a0d11fe02d435082c5030e077c0e282d302221e243868c13014502d648b8015010e258c05088670986131c24c849700ba1e7400e8bfb0dbe260c12a85cb0d3a02ce0c3830105a6077a043c015003a2fec36f898300ba20b405984c10e26021c4c040b39c9a25fa051cc4b12a502161f48b7680bb0174042852713f9021e293866d0ae6189c2748b2b1cbe38a45b5408592c600545fd84c10cda245c00e86df130625fc2e180a30d3e20bc3ff8b0f0c021b5c166825510661c440438d130109021e48b801d002a2fec36f898312fe170c051869f105e1ffc587860116ee0174336869b073e0fa41d18953154e145c04388bc810b00545fd84c10cda245c00e86df130625fc2e180a30d3e20bc3ff8b0f0c021b5c16684a7125a1f7c6b68b210109028e48b8015014200745fd86df130625fc253892d0b861f7c6b68b210cda13044b184970932028c30086d7059a021619a80150142130c26382c5030e077c506822f0109028e00a80a112c6130c2638499092e245c00e8bfb0dbe260c253892d04aa35e4162818703be28340e282d3010b044447f405d803a00545fd86df1306260400e801517f61b7c00c8b21122e02842d9805d12c611b424b8499010a34cc496408590ce283447f8917002a028426184c7130216cc12a801d17f61b7c00c8b0f174e1fec16287e7030e164c0ef80d10cc222ca02ec981122e095400e801517f61b7c00c87131b8220ba00ac0150022009c00e869b0de205cc6604015803a1a6c01386f1002a05cc496806b0cda245c58e825f05860b5c4bf8067018a007c6924015802a130473f86191d16056200ec01d00ba05cc496405d803a028c336826f0d2a0a64148401d803a01742c38019016a00440598a5d00d5007602e8587003202d400880b3004e0284042866d01461a4c21c8027014201742c38019016a0044059854713060b3c1e28aff0fae20b44178479022e0954126873916421fa400e85970b26077428f85e501bf084c3424085856a25fc28c8aff08f21572039c2b5066a244a02ec9810982017413f806a80bb02d43588bfb0166004434d8a5d0c02028c296866d001e0bb4042807300ba0e4417c40b58cda02d44eb8980816b02d4013806b1306180c26082d70d6e20e44fe8a41135902d626080b48167028c2d789830b66170c4c08c6712fd028e0598577130613042b9891712fe129c49680a3016b07bc5fd40a38af627f47da810901461a4420b40b380220ad4059806b05a215dc2b98983122e0cd44bf40b380220ad433684c10aee15cc4c1891712fe09545838d7881130acc6f3408192ce25a461b893c806b10e433b89ab111200d44bf833d0102105c05f85f10245020633b89ab006a25fc4448439130e0cf46428495168a04745ba40358102260c48b8879125a10e40db865d03d600d44c385c315f609dc2a18495015204fa01ac1eb122e21e449681b70cf6205c53f8273006a0acc4a04035816619dc43c892d122e14dc33d881703d610e413b80a90afa25c419f8517036e29fc1398143102a289c40e870d0102260c444865d0072219c07489ab06b200d43138807185a277c06f841b0b8a3c1a01ac0b3087215f44b889891ab618044038034810319dc43c892d122e219c4d58359111210e4040830b066602d4044897f082e02a40db867b04ee205c330826304ca1f74581853f03ce0ea43d440b5810226ac199843910ea245c43c892d0bee2f242f6897f130212244c34081922e19dc43c892d111226ac21c8345010221b44c381eb069217dc5e4897f016a26021a4c0bf19720d444bf41eb90f2097c496408190f224b412f808081130cf408e8a7a81030d1448b8879125a02cc4d5843903d602044c08089130e02d465c897e816b38843f18a2f06910226254897107fe105c193833d12fe06dc28c808881030d1448b867710f2) (ReplayFast.packedGroup 6 0x15cc16f8f9701660642036c015023e193402d806d14ce116415581791aca105203cccc5004a19b400a864d023e01ac041846b141a116402e813706f615ec0ac849501fa14c409f806d032a3e5c03c8007010e0ab209fc02500ba0054326811f00d6331422c8137010628341bd81590932125c551883914961a843f3883b164200641628183132a21cc4b484eb131a06fc6c2813f13f5060e012805d198a0054326811f00d6020c55188391496116409b86a1058a0b5c0ac849501fa065c41f8711107a1ffc3f38019052e05a412a836d109e246c69180450ede087a0b4c641060e0f940c18202810711ac00a811f00d6193422c8a0d198a1314041883d0ffe042409b837b085a0b5c4b389131d1e25a2084c0150c9a331400c80ef12262c3c4b440ef802a19340774083802a047c035864d198a00645584015804a0174662801500d605cc00c89811306245c2d982d7010500560128169198a0064013807500ba28344c088671306245c2d98255002a337c346897f12c62e9c587851907fe0b1c16287fb0ffe1c8424387e704d607b44fd4015941a23fc4c1802700ea254c76487fd0f7e005404ec34b16ba042404e4015802a039c4b1409d888e081420b8341063602720b4c5770c3a1b7c10481690431044608887da840b111c400420388b21432055c64d0156016a100cd5b107220f452587ff13823d1a0d6c1ad03e90486299859d02420aba0cdc98312fe24b44c08c8b122d060600f802104f500b628c81810b2a14f4238838703361aec10f802d0ed907fe008894883db0e1c1c18316808f277c02341e78c0e32020ccc1b7160609dc139814305c5059629a8a1882ab0b4412982ff0e8606bc100826c82670b045cc40eb8d5a039615481ed13bd036613281f0814317041068bcc80eb25c4050897910c604cc4a8807512fa059449580eb12f60b0c06c893f02aa25dc371829912c210ec5cc825f169e2f340728c8c82ab03ac4bd819912e601d4052897c81d701d417240d788822b0203ec255187e06dc5b38b7680eb02844bc82d700ea01f44b9867b033220544bd8329144e00a44ba831f01ae353c49540d7814225e416b807500fa25cc33d8815144e00a44ba819912f6273c19486370266035c56f80c7063e030c2b7844319ce10c41aa81548187116c0464095902a273c56f825f10421c4440b8a7f0fba0c0c13a815b01d602540c483050e9901f6050897900ea0b5c4318165125619ec40a8a69144e082c014897b06522ef44ba407592ee01d425c897a80eb25dc0ff81e7057a205c52582d7102a289c4318a69041624ac35b86010406081434f85af044201f41418def0186017c5f483f500ea0e3c4d983be844315644bb4205858a218c03d839f0aa5080e16b88630406205c410828114961c4410886a083cf02844bc82d710c624fc0f38267056a19ec40b828114961e4410241ff844209740ff80a112f20b5c431867b0503205c0488a4b101e08a2110c0a104410976050822104070284711897883cf02844bc8b1f127d011e023830c80fb02844bc89730cf6205c3ee8a4b11ba25cc431897500ce029c574807d114104ce050897919be25cc22b813312ee066433d897b103a20843ff8711122a079c172413381ae04cc12c80a112f225ec33d8a6910c625f4189820284b30fdc371833883cf095425980d705ae0c1c0c186ad0a1a16bc12c40d781ae079a07ec04705bd03960a283ab041e08a206bc0a112f203f412480d704ba12e44bd828101ca19ea140c0fd00c624fa072c8210e2220544e788170f220b3c07240fd81fa25f4124897701ae0a044b9819912f61b7419b428181fa25f4050897909820a244b0828112a210ec34088150ce22a844e7825d0a4a0a1447e833f156e109a142c25d12ee03f44be845b014225e44318a5712f60a1449f83b713d613ec2cf428192ee0bac4bd819912e603f4431897d04ba0af4140893f102e292c06b8457190a125427d8def0e261b44333897485d703f4172ca5712f90a6e32a85030cad039613382b517262fcc14d81c101c90a2626e81e792fa03f616b84c105ed035e26082cd01ae0bdc4be40d781ae0b94175893f122a25dc1448a5712f5035e17283450d8a035c4a883f701f9035e050897905ca0d1426e896105d60b34260843b0cfe20545508b9d122a02844bc893f102a273c47680d501ae3cc45c988630386079c3a584b912f60ad4048818911010d16260897d059a0bde0508a9912f10b960bf824905ed0976172825d12f90b9605089790c0232da0d1c2c305ca097c0d140b784be342a024c1f303da02dc003838d072a012219fc961014225e447e856f17762f8a16ac2d503c508ae12486f4833302844bc867b03320886161820395a224aa0e6c5c31a1e184c16d87f10fee0b540d7875d050e09bc46c81c68333205c52585c30d4105960508ad081b30b3c15e88210e220364651891482370acc130879d0f361dec3c88275053632741158165012e04e408d40d992ee0acc130829704060b3c15e8817102a20840cc815b14fe273c3888ad904ea2e4c4768869060208840e6809501d6036215ec0a10cf625e2101c0a112f219ec41087111099066649f8817000225ec13082b314fe09d456c88210e2220544e7886312e21ba41bc897508022e4c476884d1e62066406a813d1e22080c3a740d981b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f429687d11aa60c841eb8b5d06ad003e01580270bb60104338800f0c9216042a28c6513fd01060208b5d179214d40904041808200ac01a8bc90b5e3c8c4c38679102e292c6a783e0808300140158984801f19c4007402b8dc600ac527402d808a1fd2015c0630c2e1b8c7408025804e14b413f817f04922a1c11e8d530c560c842d6401d800a261200dc5a70092169200cce411a4100460028d47045613a2006c00515a1002e0138074800b001400680110cda002c0748917004a260c01589630ca22c843ce8d9500ba006c36c800f00321aa42d782348037006c00e8005004a260c0068011122e002c074802b12c61944590879d1b2a017441d812f00d622740868bfb095e1a3c04f402b8036002c07482910cee00ac08c8005001603a402081dd013900ae002800d025e00944c18917198a260474781b2804b006c00580e902e60a4200ec01b1676002a00dc01b000a00340c280108037001448b800d0022006c52286df0db2260c02e82b5003a00944bf401d803619b42b98a468037002c002891701d200344b18151108e260c4a9803d00360704589875f139e194200dc00b000a258c068866d00360d0c00e8573094100760a880051306002c4b180d100360d0c6a9801913020034008897f0b6208d200dc00512c6002c4238953087a006c074800d084a1f143c68650803700140068011003609f40a88cc08037001448b801b0ae625fc662801c804b04bc19a401d930600340088677130200642d88dbd161e01743fc802b144e01d44e283ff0232258c36c8a448037001448b898304aa002c00680110cda1a5434c8cc51302006400d805d056a3a8a00dc98108720034008866d0db200ac035807505a2271474783ff107a25fc0fd8ac4802b1e7441d8d13060e299404780b48017001447f8a0d001a001447f8461025e001448b800b104a13ac00680110cda00544bf8573031e330200ac005125a003400882b31d4e09540db8a82801f38f4441400b800a23fc02e800b0f36283448b8461001a00446ca89830aee1b32005c00511fe00340088001141a24b2002c64d023a047c035800d0022002c00281a5002a18ec19e8c231262003c12a811f00d60034008811d056a0b4403a8d3d107e1c441804015800a0034008811f00d60b44005801b003a00542758959007a13ac21e811f00d61164006801104ce049c0688cef015203e200eca0d023e01ac006801108b223cc2b98ef3164220ec42885270d0e0e2a00ac00d0022047415a811f00d60b4467f879d0f322c845138f31186e34f42b98525002a01d4127854c800b009422c800d0022047408f806b0cda18ec0028913121a07240f54005801a004408e811f00d6002c00d80051252047c035811d001a0044611801d126100960058025069625a2012c459001a004408f806b04ce047415a82d1003619b40128913003a28f448d8a4b1769009622c800d0022047c03586870016047415a867719fe1e6451385730a4a27141c5807680170034008811f023a01ac00582b505a2006c02d8073034a0094506806c8017006c02d800b0105006e016827d001a004408e801b056a01e200dc02d00a60a3c66f801b01070034008811d056a21cc08f806b0c8625a417787851642292c3c8879d10760f14794882b06062e8c69e83ab0282055203cc11f001a00b4321828f19be004408e806b00f201b40394079805a014c00d406d80da23cc48c8ef31976138a036c3351b2a2404196879c805b337c08e811f00d600340088ef90c7607bc012c90d125e0b4419a401d8c9a113402d81010a4e00743438573071500760068011023e01ac08e81a50cda3be44868927017624cc01e825505a20c043ce87990ec6289c58989c5038218045954015941a240a006c00d0b5e03040068015198a019c02e811d104a00b2006c01d001a0094412805d12fe00544968071122d00b600c819a804b331400c800d002a066a006c02d0a4a0054006864d00b6036c423400d805a14940128cc50c9a006408f806b023a116400a800c805b009403a811f00d6331432680190cda116400a802d19be15cc5ed829101ba002c1ef8ab1038220ec5908d87063a2432016c025198a193400c811f00d6047422c801501560036036857b001a01e46628015023e0474326806b004a01d400c802c80f301d403c88f5022a24a203cc07504be01e435a8d5b085a31544b3891312d204445ac407984be20ec41c87df0ef61efc52585e30d3e125403c8baf04e20c9c48d84bf083501e603a842d12ca039c480406d804a01d408f806b198a193400c811d08b200543368699052200b67a5820100150096326866d1c4e047c662849f1d5a042c35f8e9b019e17d426a852f0636043c1214015998a009402e801508b201b40168075029233ba036c5af0182019a016c46b002a047c0358a0d0cda00943268cc50032116402e8083154620ec41e883f16421ffc38880791692125403680ef021200b4292857318fe306c0e0811f00d60b5c14680d109d623cc12a8168805b01e400a864d023e01ac0418aa3107a1ffc084883b0f7e2c8401684eb12b210f4327402d802a047c0358297198a009402e864d0032020c5518839107a1ffc5a482d710761f7c03c85e308d61254036883f0e221f9c0b48b0f06da00b448d406d80da19b400a864d08b2047c6628c7f0a4a) (ReplayFast.packedGroup 6 0xec006816b020212cc35586ad0be206c409286430d02205451389cf03b606d40148eee836305c40988e56807700340b584b30d5600ec356416b8966363c09f8c9f02e100ee33d8815144e00ec0b5896e807719ec40a89cf0076249c47c81b112bd00ee08081b30bf2085c2d786470cf620544e7803b1262240c4cd81b181a213b201dc67b102a273c51388170fba3e4c7c788a10a321adc532802906562c143078c7109e624140d8803a83db2624168894083d723ec69e890a83cf1a0440a8aa10482257c4b7834709862eda0eec9a11a7a25a20edc1db121503de07b841483b72534798896e83ab356c4b1413180ea30ec0b840858d56021435640fb83d227dc045813081ef03ec07b841083a3198c23f41cd93121a0440a8a27177e2ac2040c081098a34f444e8b5f1a86251a0e4c681102a289c0ddc1f702d506d6177894682d7259c192896882cf34f44b140c180d61b7408c84b31b1e016c06080d106fa338c20c84ff199205ca088c5ed109502162f6809e8067268408c895f048e2054550843b13360ffc1698085006618141c284c3068e0f9c1e7408582d6059a019c3ff0232091c40a8aa1139e20743ff881714fe10ec43f81e103c6077c3ac825f090e30cc0fa80d50516108c21281c7185a00cc16080af191900ce0888085006506ce0d98c9f00ea05c41d78e568367105420c84ff075e05ca0d3c2d305a903d62fc80f4829b056418f8bbd029a067666484188337027c3554197824e05ca090c1210a6616920cac1f30c5e169a017c44f005d064e30581da832314b43148190823f16947c4811f00bd00be01781a68323049c2d2418f8a4a2aea0c2c12500e904b60968170830708dc122829a81fb16bc0288c450b5e011403681f90039014600e85af01fa212c028417f856607fa084c10902e20ec41f94153800e2b2c11f815282c3027c44b4153825a0ac2088c5b70b6a061a018c579006103ee0b988b500e903de61d8b8516c205c2069c1590d590286298852f0171021e56b805280d3117c53740618a622062028c09d00f216c40204045813a16cc03c4003805a000c499402d8c3a01142978671005a15c43ab81aa808b24b4001893304b224b400189330dc619c430e802d0ae206ac44a8562805b19c44968061124a003c029867b102e292c0a98067078900960438d528007000c052892e8007014c02880030cf6205c40e87dd14961ffc386890d1e8e2ddc1e380a1036a009407d8853190e24da012c3c7121a0d741b08baf199e00b2001c0530cf220743ff881714960144012800312523d1c300892d09ba14dc31b86711a22034c0bf8936800701440228069000500960298679102e292c4968627004a24dc271892501ee034c49480030089034e26e817901a503de0298679102e292c4968025126e138c492862700a207040348d53125213741aa80d393ca3e7400340518a6e18dc4968f490b860142034c04500d2002c1ff80530cf220743ff881714961f744968671161e01545bb88d90c0208bc0168931175e37141d180d3022224da069c00b12621f9c525805310a62bec271849904d603da016c92d10a6002c3588587004a184c0168936814320743ff8b7704aa1c3440b8a4b0fba14dc49688530a7a150c0eb886506be009410d893680d3014c33c88170fba14dc49685c7036a14f44328a5b00a3009449b404580160ffc029867910421c4440a8aa1103a1ffc29b8637125a19c4429804512623d246b388cd1b8a01540f3819d00a206ec0508207032624dc16686011a8901461ff87510ea6077c17a84230f62034a022c00b07fe014c33c8815154220743ff88170f6e292c49688530d62161c012893715f6296c2e18045092e126402a87f500a206bc3da80690c26078c13c84c7190e108c5ce8161195101a640a89cf103a1ffc40b87dd00d209a2001c00b07fe014c33c8815139e207438687ff102e1f7449688530d6209540e88d0103aa060c2c38025126e000c57d85c30cc2126431e80550399060e00583ff00a619e440e87ff0a6e24b4338893110ca3dac6e280030c02044636e846280070ffc0298679103a1ffc40b8a4b0fba214c49b8afb0b8609bc24c805516ee14ec1af8002804b189c33886dd1caa00946a34003837e1eb410d8331000604420bfcef91d55052e543814a8037059400d417989b6123a009c46b002504c6235813080eb124403a4173891601d20b8c48d00e904b6096807482d312ac03a4125824a01d2095c12b00e90566254807482a3136403a414989aa01d209fc4d300e904de2528074825f127c03a4127872e01d2090c39900e9047e1c88074802f14bc33a801706a61df2051c2e7014504766b68304820b041403640f19d22046201dc0f10075045601082dc8223008415b410788b6041a087c61d05f1043651680aa821712ec0b84109892601d2002c0051399040600286a681fb001424240f9800a34ea077c005184d039e0028eb281bb001474640db800a3a0a067c0051ce50306002878e8177001444840b5800a1bb2059c005123d02ae0028876813f0014379409d800a265a041c005052501e6002899c80e70014377406d800a268a035c00512b50176002846880b700144b54053800a24d2024c005120d0106002898e805700142c24027800a268c4a5899114aa2482007c00f0c2e14b42d38087001e)) (q (ReplayFast.packedGroup 6 0xb6a02ec2d700ba2052011c023003e00846c0885280bf0434429405d944e273c0478d0b0541011e095815102e100e60a880068033149c0ca86710c4e00944f281650031009629386270b4e02f464b8024802700e405280128077098c06c4013807230c400981610073018401d89d9001a00ec0098e170cf6205c3ee8039130500ee01d8047001a004c77a4047801a011c01d81ff00263302023ca95008e01f4009803b006a19f440a8a2700ba003400980350cfa205c01d8815144e1e440ac8aa3098224b44a0817105a23b2a01dc0131312004c00e8b41008e141401d8013006a01d201dc047002600340ac807f00d2017c2228a490076105202fc013006a017c57e406988be01a202fc159098205c40928084808f004c4c4806100be011c00680130ece219c753897f128224b40f682b30cf6205c40a88210f22289c388829d1d760c0c08b847704a608e45fe4047808e004c4c44047808e0186009801c808f01bc02380810892018433d8815144e1ae403b808c80c3112426080608103004c0378de3013e175c05d867d102a289c04086b9059a03aa040c00d002602ec33e8815139e289c0378de3013e18dc2c38081099624b416b80b7054101be009801d00de1d9a030c6751d3210cc1a980611e2501be00680130102011c260867b102a273c28580870cea031c037408791fe02ec4a9867b102a273c513881d0f6624b426584c90982073428580870c6e19d406380b701da10dc1a182a2810f19ec40b8a7f125a25fc6a48815139e289c4c088670a16097c05b8d87019230cc13b80de8103004c4c4805f8026017c00e407f82b2378c049809e80bf004c0ac805f087202ec034c07f0829017e023800d02b2017c2608afc80bf02c40b881730892327c0ce404780262624009801d008e01a400980db0cfa2054513805d8c86059a023c01300ba011c4c4405d82b2024c02f404780260074009806902b203dc02e805f01b619f440a8a270102011c20c4081817e17b40694077859a0392034c0131312004c00e806900ee0562034c05f0126004c00e801300d2262203bc01300ed01fe05f808480d3004c034807781b601d633e8815144e059c0ea86b3154501a60098085024a04c420c8411017e017202fc013013e262406d8de3003a017c0e4815880bf004c0cd4059924e110447a401394ae004a019c67308861772009c4b30066116c02c80130dd20fdc11d401380b200cc259800d00d21c940858a49017e0ccc05c809500be037401984b300d21c9402c8a49066602e405f80a90216116c02f80f70026021a02fc05f03d203ec154813f1b9e0e740b9406981820034034805304be016c03c811901f20164019845b0966027403b8029164620ec5908adf01aa321404e8029107210043f380ab00823a3c2ca82270342037a034c0590066116c25980691012025403a406980b200cc40480950066116c259806901ee2a54040406980b200cc22d84b3075a01a420880f506661ab410b80b9011605dc03f8a3480b30164019845b0966105405f811080b3016401980f90232025403c809d005220f43ff807701fa2c3c0594059896600cc02c87250142206202cc0590183025401940b1999605ca04ac4b30185022610a833a80b300cc22d84b302da00cc22d84b30cf62054513805900eb1ddc07840598066116c25981bb0822011e6648d7b02e500ce259846f0066115c00684b300b203e408c804900f2014c044805b1b1e327c03a804703fe0acc503807c80eb05ec5248327021601d403e8f4301cd0226029825f0092115c2598d850f0a2c8453f883b0052027467180a9008e05fc13a40598066115c00684b300b2363c0548c9f010e011c5218a6b107601f40a64087801a05ec524832702163a4406780751486039c044807d81622a8a03ac0f519861ab202cc033101201f40198457001a12cc33d8815139e01d402c81da80eb003433d881500ea273c513881714fe1f7403e803308ae12cc02c8a430c8606d41528e6303d634f4494893d03722bac1598add0129016620a8047993e0c7c5b88059008d01d64e78a2700fa00cc22b84b3001a338c64f807502e2049c2608151000e3b5455181da80fb00cc22b800d00fa202433d8815144e06ec49c89931216266c4b7851904be10fc607407d89661044671803b993e04c2019c4b308de12cc01980f9023200ec221834b00f900ee006805300f20124259810100b62df4068878516420df453f883b005202745de800d00a612cc18f8de3030a03040ff80a90566021a019c4b3006600ec2218bbd00fb10443568d5d063619d4070403b806612cc5de800d02021a0440a89cf144e205c53f87dd0066161c01d84b3063e1ab409a85af023a040434088151542273c40e870d0ffe205c53f87dd1272264c485895f134225bc7c7807d037216840f382d304d20b6c1f48cbe823b04d416b8f9303d634f40ee8abd0d6e24a4265819303722b7c064811c806700ec091834b0065053649c816b129900ce00681010d02205451389cf037624e44b780331f1d048e01d800d096605346c784430822048c356416b85663232091c2f30245053608081c91272264c4af899b12de146412f82f0807712cc01d8bbd007600340b581010d0220544e78a2709661aac18f818503b62a8c2608171029a05ca0c2c185024a332472b81708077) (ReplayFast.packedGroup 6 0x342c0044023801e001431b803700a201cc013802300ee00e41598a95113a27145d1826114ca046c75d83030496094c150804f00ca10fc33e881714fe10045bf88610359014601b800f000a3be40278051011704047cc8bcc80a3337c002404f81fe311201bc00f006e008c1598261191a02a40978ce6806f003c00285250ae200c409f86750c86013c21c8081025e30240b840318cea113c36380370101003e00e8989125a01344338030800b0044020805301160214007800500a2018c0ff8acf01650216008805300820214059408b8022007203ec4a70165004e009817480f7004c2af4077802639da039c01310f501c600980b480df004c4cc406d802601b2033c013126d0196009890880bb004c4cf404d8026261a01fc013134d00ae009895c804f004c4b640238026252a00ac12f02e5004600980231322005400180271d4a004c007898d1322246433d813b102e20844a18a4b0e221a8460f85af059a3424008402780460054001867b102e292c03e4023802a000c011868b004619ec40b87dd103a1c3400a80130c6e19c4001892113b62d644cc852d0c4e009c68081c11aa6159c015834d0f2e369c008402380460054001867b102e292c53f89c100ce003c41b891c8047004c00a800313b604cc0098003133e003c0d489db124219ec40b87dd0a7e29fc40a8999020a16f42dd887b0016073c0df87310f5a097c5548c330e52026c198825b0386074a00ac0130036008c00a89a70d16264a00ac01512fe006c011868b007d005601f80150046006c097804d0cf6205c5258637034a1a2c4a1804700ba16bc4e0404d802619ec40b8a4b1a321f7431b8e931d56029c2f182cb00f60c441d38cbf175e3c9201fc013130e004c00a812f0046264433d88170fba205431b887b003624844ed8ec316b2011c4cc805d0b5e041461f88e9007e197c33084390226116c22b827713e624244ae8143015a0cbc046806e807f004c4908991020a30fc330832705da09da00ac0150046006c3458023002a00bc00d867b102e292c68c8369102a273c513824110d624640c38e4f01460ba40ef402f8b92125c5a24015802600bc4c880230c6e19ec40a8a27103a1c34534892113b60c8c074825515aa0b5c00a402f8046006c33d8241102e20544108a4b144e1c4401783691a321a2c1b680651d4a057424b8ad5114500be00980230cf62054513881d0e1a205c53f824106b2006c43d89911242276c56a8255011e07840eb81df03c61c5401f83ef0472097c0cc4023805e26240098023005e264c4d089a70036248c026807080bb0644094404f8cfa017c534820a8097004c2328db28073004c43d894b1cee09841598a95138a2274532811b1d7613c4181822505f61dcc12b804b009e21a43bc8154805f004c011801b005e21ac4c8898d0072270441688330ef61c4401dc2d7034500e60098991007201cc03b40398026264403385af025e00e409d8942805f004c011801b0076267c439891d0cf606dc1618071102e388c2e785cd14fe00ba01dc0130046006c01d807300ba1be403bc5af00ce14b430a85a70b4a057c2bc8c791db6084a02ec0130046261c01dc03b00fe04fc221805c804f004c013405d825e02c201dc01b00761be4026c12f0b5e019c2e785cd00723be45218e23191a021c00f82288077004c097801b1242276c4b680270076041432d866103520c9c13b803901522f2420d812502ae14040b8403b802619ec40a8a27139e006c0138817025e16bc01c81a908ca097c551841f15bd00e630a8191024234240b28039025900be01782288047006c01189930026264443580318cf629a418940238026006c01189a7124601c400989a7124619ec40b8a4b143621fc3ee8d1d06d206fc53f81b70586040c6b482730a7e00ec4c4832b08ae257a011c01b00461be40098023020a19ec330851900b9008e00d80310cf6205c53487dd14fe008c18940318026006c43d892113b619ec013881710420a5c3ee8a7f0f6e1c44026803100261194108404d809a0ea41d583a10a7e360432f851d0a3611ec23f8745012e07c2018c0130cf62054513808f10421c4440b87b714fe1f7443d803100ee0b046b48b1704e614fc04c8139027a198c13181d1060611f418782d909920c6203bc013011e21ec1538187052a2a7417e4031802621ec126802f828a051c13d401b802624e44978853126e243433d8817103a292c3ff801b0b862bec04986a1028e23741888b768037004c497867b102a289c40b8a4b0fba24e44298937126600bc10a88dd15461adc5328091098218040188b450d42125477c8171024a022c28b88651792006a018c601139e289c2d780670b72173429681870fde184410e8d0b1486047c0b48076805f004c499892f0cf62054513881714961f7449c8853126e022410a805711ba24b4047867502f229940488031005e249c10e82a103be1464579818681272bec2e1867b102e292c3508147102a289c1208497011a061c56a808f03bd023633d881d0e1a1ffc40b87dd041a09442a1864503ae0d7c1f5408b828e14f4734820d0451021e1658c8f1c450216009811900da02ac07c80c4810304fc219407f827e26fa03ec0131322019c4e04077832e05c4095800680eb08b4625406f853e061a034c1af0396069c0f18755050e07140de40618462))) (q (q (ReplayFast.packedGroup 5 0xbc40f3819f00d1001e00b801f0022337c161800510e626844b489590016097c1ff843b0cfa2d3c5e68817102a056c24b84990b5e292c53f87c3139e2a840128b3d0592067c4ca851f029d000600b801f000e00044ee401f86960042000c01119be0b0c5258001105210344a685af004a2512003c005000d007612a80cc8033097c200852103ea071c7b140139c12207c53a881d0e1a205c525843f003a00f400980cb0d4605040a280d68027205451384cd007a006400981af102a289c40e870d0326078c35b822300e9004e33e881f14ea133c009401d8b960944350820d17dd00662e483e9168a0e9c079401398fa2af2007c967003224f2004c01f00422aa2003c13b128d0016003802d000a0024036810f0382007403181ff00021e145c94009800e002c002800f00461874338810f035607041a18259006200ac01383ff0012019467e80128013003c01180088063001c002825900c63be40458009800a020c0044023801e001c3718032801f001c01680050c3a19c408781ab03820d0c00780350cfa205455089cf0016097c14382cd0dae13045db8962801f0014003852516b9001e01880050ae21494003800f19be30d40418009004604d4502402380ae0404011803f023225bc4af89231216266c33e8b4f0586034412f8a77102e125c6198b9b015a0452004ccdf00860022011c10100be00dc036802300a500de080805f0cfa20545348a27139e0224189804a801300dc0c58008806f15c4292845b1afe0634502400999be010c22d85710a4a2814004817d020d00c6002800f0cea110c01884df086605bc004c5710a4a3114004864a806315c422186cb031e19d45658c450bee17ac3c38162802f19ec40b8a6914fe0b0c0c08312801312d45024007801e0014003806d0156014c08c8009002e013c011c05b05720122004c00700da014c0ff80010f0a04640048049001e008c779805a804701b402981ff00021e1433a844303ca0202004c005009e003a003c005001e0024003812f008d001e09785490ae214940188007186a00dc01181251da900de0718172806315c4292814902e2152c09284b6804715c42fb829b030608cc15440178ae2149433a813f1576005c011812b008e042409b86150baa047a011c5710a4a052c0a94009801e0014004803f127225340008817004625bc704804f1215008e004803f127225340008817000a15c4292800f00fe00c44af88c91215002600780050046214c033892500123be41688cdf009e040433e8bcd102e20840488a4b0e223bec10883ab0451002600285710a4a107403f803111ea016433e8815144e273c4928a4305c2) (ReplayFast.packedGroup 4 0x24cc03388530cf620544108a270e222b544868255003e24a45d184cd03b21d3c66f8927042a004c04881fc80030014000805d00e6004466f802b0cf6205c40e88150ffe289c4e78aa104be001c0138adb0876002401f800b07fe0bc4007806f0802121c00a82bf0582053c2da8cad07d20154687830b16ee07843ac8018802b000400380270022337c002805d005619ec40a8a27139e002401f800b07fe205c007806f090e097c20082f108762b6c4108711154220743ff87b714fe01cc5cc8c8d002a015468781df03c607843a581f50eb202bc430801d003100561ff85b5041e162c0a78145027211fa007c001000e009c0088cdf000a0174015867b102a289c4e78009007e002c1ff843b15b6097c40e87ff0b0e00942d7805500c201ea004c027000a1ac416b8aa300e2012c69e84c1009a0054097845b07a1001e0088001000e029401f40078cea0004002805d002219ec40a8a2705ae00a451f806e8003000400b800b000e0a5c00f801119be0b0c002867b1c4600bc40b8815104212645258a7f15421c444e08d19081a00242d781cf035e003c012874f07fe246c3ad8255183e10ec12f815b0612069c0c480d10791005e0038017003e004466f82c30a6e21fc4af896f048e10ec12f8e23010e2e6440a815b14b62f344e785c90452)) (q (ReplayFast.packedGroup 2 0x67c5bb8309078e0fa409e8068801300040018119000e149440c8cdf00da00142d780250089001e0008053000a01e4036807d0081000e3588005000201e402980ab00da03e4042825f0576082c29b877b164200ec3cd87991496289c4e08ad31a322b5453282e90b92051418a400180020014001801b1272) (q (ReplayFast.packedGroup 1 0x14c12f80030232002c002807900da03bc0558cdf00d6206402d83ff0166095400489c11a4a34cc416882f10661dec590872b0ffe1c4459e8c2d15b6) (ReplayFast.packedGroup 0 0x1a001c29285370002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h48 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1060 6),(R u57 Z2078 57),Z2806⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3938,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R Z2302 u61 61),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨Z559,Z4025,Z559,Z559⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2468,Z3323⟩,⟨⟨Z735,(R Z4142 u48 48),Z735,Z735⟩,Z1857,Z2687,Z3570⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3864,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1116 7),(R Z2191 u59 59),(R u115 Z2839 115)⟩,⟨⟨(R u65 Z396 65),(R Z3964 u48 48),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1453 u61 61),Z2357,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z612,(R Z4046 u84 84),Z612,Z612⟩,(R u65 Z1679 65),(R u57 Z2506 57),Z3380⟩,⟨⟨(R u1 Z804 1),Z4164,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u6 Z1915 6),Z2738,Z3618⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3896,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u71 Z1153 71),Z2243,(R Z2883 u64 64)⟩,⟨⟨(R u106 Z463 106),(R Z3982 u84 84),(R u106 Z463 106),(R u106 Z463 106)⟩,(R u32 Z1493 32),Z2382,Z3245⟩,⟨⟨(R u6 Z648 6),(R Z4082 u48 48),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1742,(R Z2566 u58 58),Z3441⟩,⟨Z898,(R u7 Z1962 7),Z2762,Z3721⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3920,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1223 57),(R u106 Z2265 106),(R u57 Z2927 57)⟩,⟨⟨(R Z521 u91 91),Z4006,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u27 Z1547 27),Z2416,Z3296⟩,⟨⟨(R u7 Z697 7),Z4123,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1817,(R u115 Z2636 115),Z3509⟩,⟨(R Z1027 u5 5),(R u71 Z2004 71),Z2786,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1071 6),(R u106 Z2154 106),Z2814⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3944,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2317,Z3087⟩,⟨⟨Z576,Z4030,Z576,Z576⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2477,Z3331⟩,⟨⟨(R Z761 u48 48),(R Z4146 u48 48),(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1875 u5 5),Z2704,Z3577⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3874,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1124 7),(R Z2196 u59 59),(R u115 Z2844 115)⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R u106 Z2361 106),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z619,Z4053,Z619,Z619⟩,Z1694,(R u121 Z2522 121),Z3386⟩,⟨(R u65 Z837 65),(R u6 Z1924 6),(R Z2750 u125 125),Z3632⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3902,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1163,(R u106 Z2253 106),Z2896⟩,⟨⟨(R u27 Z477 27),Z3988,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1499,Z2396,Z3255⟩,⟨⟨Z656,Z4087,Z656,Z656⟩,(R u115 Z1775 115),Z2579,Z3456⟩,⟨(R u115 Z937 115),(R u7 Z1976 7),Z2767,Z3735⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3924 u48 48),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 (R u27 Z1231 27) 57),Z2274,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z527,Z4010,Z527,Z527⟩,(R u27 Z1553 27),Z2421,Z3304⟩,⟨⟨(R u7 Z704 7),Z4128,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1828,(R u115 Z2643 115),Z3517⟩,⟨Z1035,Z2023,Z2791,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1077 6),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R Z2829 u51 51)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3948,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),(R (R Z2327 u105 105) u125 125),Z3098⟩,⟨⟨Z580,(R Z4036 u84 84),Z580,Z580⟩,(R u1 Z1649 1),Z2485,Z3339⟩,⟨⟨(R Z789 u96 96),Z4151,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1886,Z2713,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),(R Z2218 u105 105),(R u115 Z2849 115)⟩,⟨⟨Z433,Z3974,Z433,Z433⟩,(R (R Z1480 u89 89) u125 125),(R u106 Z2366 106),Z3211⟩,⟨⟨(R Z628 u69 69),Z4058,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1715 u42 42),(R u121 (R u115 Z2529 115) 121),Z3417⟩,⟨Z854,(R u70 Z1940 70),Z2754,Z3654⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3906 u84 84),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1176,Z2257,Z2903⟩,⟨⟨(R u27 Z484 27),Z3996,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u32 Z1538 32),(R Z2404 u48 48),(R Z3259 u125 125)⟩,⟨⟨(R u70 Z670 70),Z4104,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u115 Z1784 115),(R (R Z2592 u82 82) u122 122),Z3488⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z1988 71),Z2776,Z3750⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3930,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1274,Z2281,(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨Z534,Z4014,Z534,Z534⟩,(R (R Z1582 u91 91) u96 96),Z2427,(R Z3314 u96 96)⟩,⟨⟨(R u71 Z720 71),(R Z4132 u48 48),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1841,(R u115 Z2674 115),Z3534⟩,⟨Z1043,Z2043,Z2796,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3860,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1099 70),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2835⟩,⟨⟨(R u1 Z376 1),Z3959,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1440,Z2339,(R Z3102 u122 122)⟩,⟨⟨(R Z601 u5 5),(R Z4041 u84 84),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1661,(R u57 Z2493 57),Z3373⟩,⟨⟨(R u1 Z795 1),Z4160,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1895,(R Z2725 u61 61),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1146 71),Z2223,Z2863⟩,⟨⟨(R u106 Z451 106),Z3978,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1487,Z2371,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4062,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u106 Z1727 106),Z2548,Z3434⟩,⟨Z863,(R u70 Z1947 70),Z2758,Z3690⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3912,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,(R u106 Z2261 106),Z2909⟩,⟨⟨Z496,(R Z4000 u48 48),Z496,Z496⟩,(R u32 Z1543 32),Z2412,Z3291⟩,⟨⟨Z686,Z4109,Z686,Z686⟩,Z1799,(R u115 Z2624 115),Z3501⟩,⟨Z1004,(R u71 Z1999 71),Z2782,Z3774⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3934,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1294 u58 58),Z2291,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z551 u28 28),Z4020,(R Z551 u28 28),(R Z551 u28 28)⟩,(R Z1586 u91 91),Z2434,Z3318⟩,⟨⟨(R u71 Z727 71),Z4137,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1849,(R u115 Z2679 115),Z3564⟩,⟨(R Z1053 u69 69),Z2059,Z2802,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3831,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1063 6),(R u57 Z2080 57),Z2808⟩,⟨⟨Z315,Z3940,Z315,Z315⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2304,Z3083⟩,⟨⟨Z564,Z4027,Z564,Z564⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2469,Z3325⟩,⟨⟨Z739,(R Z4143 u48 48),Z739,Z739⟩,Z1860,Z2690,Z3572⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3866,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1118 7),(R Z2193 u59 59),Z2840⟩,⟨⟨(R u65 Z399 65),Z3965,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1454 u61 61),Z2358,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z613,(R Z4047 u84 84),Z613,Z613⟩,(R u65 Z1685 65),(R Z2511 u51 51),Z3382⟩,⟨⟨(R u1 Z806 1),Z4165,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u6 Z1918 6),Z2739,Z3619⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3897,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1155 71),(R u106 Z2250 106),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u106 Z466 106),Z3983,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u32 Z1494 32),Z2393,Z3246⟩,⟨⟨(R u6 Z650 6),Z4083,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1746,(R (R Z2567 u52 52) u58 58),Z3443⟩,⟨(R u27 Z900 27),(R u7 Z1965 7),Z2764,Z3722⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3921,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1225 57),Z2266,(R u57 Z2928 57)⟩,⟨⟨(R Z524 u91 91),Z4007,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1549,Z2418,Z3298⟩,⟨⟨(R u7 Z700 7),(R Z4124 u48 48),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1823 u52 52),(R u115 Z2639 115),Z3510⟩,⟨(R Z1030 u5 5),Z2005,Z2787,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1073 6),(R u106 Z2156 106),Z2815⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3945 u84 84),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2323 u105 105) u125 125),Z3095⟩,⟨⟨Z577,Z4031,Z577,Z577⟩,Z1640,Z2482,Z3333⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1880,Z2706,Z3578⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,(R u7 Z1126 7),Z2201,(R u115 Z2845 115)⟩,⟨⟨Z422,Z3971,Z422,Z422⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R u106 Z2362 106),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z622,Z4054,Z622,Z622⟩,Z1696,(R u121 Z2523 121),Z3388⟩,⟨(R (R Z840 u82 82) u89 89),(R u6 Z1925 6),(R Z2751 u125 125),Z3633⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3903,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1168 32),Z2254,Z2899⟩,⟨⟨Z478,Z3991,Z478,Z478⟩,Z1500,Z2398,Z3256⟩,⟨⟨(R u70 Z661 70),Z4088,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1777,(R Z2588 u122 122),Z3469⟩,⟨(R (R Z945 u84 84) u91 91),(R u7 Z1977 7),Z2768,Z3739⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3925,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 (R u27 Z1232 27) 57),Z2276,(R u121 Z3026 121)⟩,⟨⟨Z528,Z4011,Z528,Z528⟩,Z1575,Z2422,Z3307⟩,⟨⟨(R u7 Z706 7),Z4129,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1836,(R u115 Z2644 115),Z3519⟩,⟨Z1037,(R Z2033 u48 48),Z2792,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1079,(R u106 (R Z2165 u105 105) 106),(R Z2832 u51 51)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3951,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R (R Z2328 u105 105) u125 125),(R Z3099 u122 122)⟩,⟨⟨Z587,(R Z4038 u84 84),Z587,Z587⟩,(R u1 Z1650 1),Z2486,Z3341⟩,⟨⟨(R Z790 u96 96),Z4152,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1889,(R Z2721 u61 61),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),(R Z2219 u105 105),(R u115 Z2850 115)⟩,⟨⟨(R Z443 u42 42),Z3975,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u32 Z1482 32),(R u106 Z2367 106),Z3231⟩,⟨⟨(R Z631 u69 69),Z4059,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u106 Z1721 106),(R u121 Z2531 121),Z3427⟩,⟨Z856,(R u70 Z1941 70),Z2755,Z3656⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3907,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1178 32),Z2258,Z2906⟩,⟨⟨Z487,Z3997,Z487,Z487⟩,(R u32 (R u27 Z1539 27) 32),Z2409,(R Z3260 u125 125)⟩,⟨⟨(R u70 Z674 70),(R Z4105 u48 48),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u115 Z1786 115),(R (R Z2593 u82 82) u122 122),Z3491⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z1991 71),Z2777,Z3756⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3931,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1291 u28 28) u58 58),Z2283,(R u121 Z3037 121)⟩,⟨⟨Z540,(R Z4015 u84 84),Z540,Z540⟩,(R (R Z1583 u91 91) u96 96),Z2430,(R Z3315 u96 96)⟩,⟨⟨(R u71 Z721 71),Z4133,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1846,(R u115 Z2675 115),Z3545⟩,⟨Z1045,Z2049,Z2797,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3861,Z35,Z35⟩,(R (R Z1105 u82 82) u94 94),(R (R u106 Z2169 106) u122 122),Z2836⟩,⟨⟨(R u1 Z377 1),Z3960,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1450 u61 61),(R (R Z2351 u42 42) u48 48),Z3158⟩,⟨⟨(R Z602 u5 5),(R Z4043 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u65 Z1670 65),(R u57 Z2496 57),Z3375⟩,⟨⟨(R u1 Z798 1),Z4161,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1900 u69 69),Z2729,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1148 71),Z2231,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u106 Z454 106),Z3979,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1488,(R u106 Z2372 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z642 6),Z4078,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u106 Z1730 106),(R (R Z2562 u52 52) u58 58),Z3436⟩,⟨Z866,(R u70 Z1949 70),Z2759,Z3696⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3915,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1210 u84 84) u96 96),(R u106 Z2262 106),Z2910⟩,⟨⟨Z504,Z4001,Z504,Z504⟩,(R u32 Z1544 32),Z2413,Z3292⟩,⟨⟨(R u7 Z691 7),Z4110,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1800,(R u115 Z2625 115),Z3505⟩,⟨Z1019,(R u71 Z2000 71),Z2783,Z3775⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3935,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1295 u28 28) u58 58),(R Z2297 u61 61),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z552 u28 28),Z4022,(R Z552 u28 28),(R Z552 u28 28)⟩,(R u32 Z1589 32),Z2464,Z3319⟩,⟨⟨(R u71 Z729 71),Z4138,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1850,(R u115 Z2681 115),Z3566⟩,⟨(R Z1054 u69 69),Z2060,Z2803,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1067 6),(R u57 Z2081 57),Z2809⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3941,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u27 Z1339 27),Z2306,Z3084⟩,⟨⟨Z574,Z4028,Z574,Z574⟩,(R (R u32 Z1611 32) u64 64),Z2473,Z3327⟩,⟨⟨(R u32 Z745 32),(R Z4144 u48 48),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1866,(R Z2699 u84 84),Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1120 7),(R Z2194 u59 59),Z2841⟩,⟨⟨(R u65 Z405 65),Z3966,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1468,Z2359,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z616,Z4049,Z616,Z616⟩,(R Z1687 u105 105),(R u121 (R u115 Z2516 115) 121),Z3384⟩,⟨⟨(R u1 Z811 1),Z4166,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u6 Z1920 6),(R Z2747 u125 125),Z3620⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3900,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1156 71),(R u106 Z2251 106),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z468,Z3984,Z468,Z468⟩,(R u32 Z1496 32),Z2394,Z3247⟩,⟨⟨(R u6 Z651 6),Z4085,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1748,Z2570,Z3445⟩,⟨(R u27 Z903 27),(R u7 Z1967 7),Z2765,Z3724⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3922,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1226 57),Z2268,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z525 u91 91),Z4008,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1550,Z2419,Z3301⟩,⟨⟨(R u7 Z701 7),Z4125,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1824 u52 52),(R u115 Z2641 115),Z3512⟩,⟨Z1032,Z2011,Z2788,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),(R u106 Z2158 106),Z2820⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3946 u84 84),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2325 u105 105) u125 125),Z3096⟩,⟨⟨Z578,(R Z4032 u84 84),Z578,Z578⟩,(R u1 Z1644 1),Z2483,Z3335⟩,⟨⟨Z778,Z4149,Z778,Z778⟩,Z1881,Z2707,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),Z2214,Z2846⟩,⟨⟨Z424,Z3972,Z424,Z424⟩,(R (R Z1478 u94 94) u125 125),Z2363,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z625,(R Z4055 u48 48),Z625,Z625⟩,Z1699,(R u121 (R u115 Z2525 115) 121),Z3390⟩,⟨Z847,(R u70 Z1935 70),(R Z2752 u125 125),Z3635⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3904,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 Z1172 32),Z2255,Z2900⟩,⟨⟨(R u27 Z480 27),Z3992,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1534,Z2399,Z3257⟩,⟨⟨(R u70 Z664 70),Z4089,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u115 Z1778 115),(R (R Z2589 u82 82) u122 122),Z3470⟩,⟨Z952,(R u7 Z1978 7),Z2770,Z3746⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3926,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1235 57),Z2278,(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨Z529,Z4012,Z529,Z529⟩,Z1576,Z2424,(R Z3312 u96 96)⟩,⟨⟨(R u71 Z714 71),Z4130,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1837,(R u115 Z2645 115),Z3521⟩,⟨Z1039,(R Z2035 u48 48),Z2793,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u115 Z2833 115)⟩,⟨⟨(R u1 Z370 1),Z3952,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2329,(R Z3100 u122 122)⟩,⟨⟨Z590,(R Z4039 u84 84),Z590,Z590⟩,(R u1 Z1656 1),Z2487,Z3353⟩,⟨⟨(R Z791 u96 96),Z4158,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1890,(R Z2722 u61 61),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R Z2220 u105 105),Z2856⟩,⟨⟨(R Z446 u42 42),Z3976,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u32 Z1485 32),(R u106 Z2368 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z633,Z4060,Z633,Z633⟩,(R u106 Z1724 106),(R u121 Z2532 121),Z3432⟩,⟨Z858,(R u70 Z1944 70),Z2756,Z3670⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3908,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1181 32),Z2259,Z2907⟩,⟨⟨(R u27 Z490 27),Z3998,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 (R u27 Z1540 27) 32),Z2410,(R Z3261 u125 125)⟩,⟨⟨(R u70 Z677 70),Z4106,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u115 Z1789 115),(R u115 Z2621 115),Z3495⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z1993 71),Z2780,Z3757⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3932,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1292 u28 28) u58 58),Z2287,(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨(R Z548 u28 28),Z4016,(R Z548 u28 28),(R Z548 u28 28)⟩,(R Z1584 u96 96),Z2432,(R Z3316 u96 96)⟩,⟨⟨(R u71 Z723 71),Z4135,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1847,(R u115 Z2676 115),Z3548⟩,⟨Z1048,Z2051,Z2800,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3862,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,Z2170,(R u115 Z2837 115)⟩,⟨⟨(R u1 Z379 1),Z3962,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1451 u61 61),(R (R Z2355 u42 42) u48 48),Z3178⟩,⟨⟨Z609,(R Z4044 u84 84),Z609,Z609⟩,(R u65 Z1673 65),(R u57 Z2497 57),Z3376⟩,⟨⟨(R u1 Z800 1),Z4162,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1901 u69 69),Z2733,Z3616⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,(R u71 Z1150 71),Z2232,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u106 Z457 106),Z3980,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1490,(R u106 Z2374 106),Z3243⟩,⟨⟨(R u6 Z644 6),Z4080,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u106 Z1733 106),(R (R Z2563 u52 52) u58 58),Z3437⟩,⟨Z868,(R u70 Z1950 70),Z2760,Z3716⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3916,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1214 u84 84) u96 96),(R u106 Z2263 106),Z2911⟩,⟨⟨Z507,Z4002,Z507,Z507⟩,(R u27 Z1545 27),Z2414,Z3293⟩,⟨⟨(R u7 Z694 7),Z4111,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1810,(R u115 Z2629 115),Z3506⟩,⟨Z1022,(R u71 Z2002 71),Z2784,Z3776⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3936,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R Z2299 u61 61),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z553 u28 28),Z4023,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u32 Z1590 32),Z2466,Z3320⟩,⟨⟨(R u71 Z730 71),Z4139,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1851,Z2684,Z3568⟩,⟨(R Z1055 u69 69),Z2061,Z2804,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1069 6),(R u57 Z2083 57),Z2810⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3942,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2311,Z3085⟩,⟨⟨Z575,Z4029,Z575,Z575⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2475,Z3328⟩,⟨⟨(R u32 Z751 32),(R Z4145 u48 48),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1869,Z2700,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3873,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1122 7),(R Z2195 u59 59),(R u115 Z2843 115)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3969,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1475 u89 89) u94 94),(R u106 Z2360 106),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,Z1693,(R u121 Z2519 121),Z3385⟩,⟨⟨(R u65 Z830 65),Z4167,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u6 Z1923 6),(R Z2748 u125 125),Z3625⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3901,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1158,(R u106 Z2252 106),Z2890⟩,⟨⟨Z474,Z3987,Z474,Z474⟩,(R u32 Z1497 32),Z2395,Z3254⟩,⟨⟨(R u6 Z653 6),Z4086,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1751,Z2573,Z3446⟩,⟨(R Z921 u51 51),(R u7 Z1968 7),Z2766,Z3733⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3923 u48 48),(R u7 Z293 7),(R u7 Z293 7)⟩,(R u57 (R u27 Z1229 27) 57),Z2269,(R u121 Z2936 121)⟩,⟨⟨(R Z526 u91 91),Z4009,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u27 Z1552 27),Z2420,Z3302⟩,⟨⟨(R u7 Z703 7),Z4127,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1825 u52 52),(R u115 Z2642 115),Z3515⟩,⟨Z1034,Z2017,Z2790,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1076 6),(R u106 Z2161 106),Z2821⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3947,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1417,(R Z2326 u125 125),Z3097⟩,⟨⟨Z579,(R Z4034 u84 84),Z579,Z579⟩,(R u1 Z1647 1),Z2484,Z3337⟩,⟨⟨(R Z786 u96 96),Z4150,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1884,Z2712,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),(R Z2217 u105 105),Z2847⟩,⟨⟨Z427,Z3973,Z427,Z427⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2365,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z627 u69 69),Z4056,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1705,(R u121 (R u115 Z2528 115) 121),Z3415⟩,⟨Z849,(R u70 Z1938 70),Z2753,Z3652⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3905 u84 84),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1174 32),Z2256,Z2902⟩,⟨⟨Z481,Z3995,Z481,Z481⟩,(R u32 (R u27 Z1535 27) 32),Z2401,(R Z3258 u125 125)⟩,⟨⟨(R u70 Z668 70),Z4103,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u115 Z1780 115),(R (R Z2591 u82 82) u122 122),Z3472⟩,⟨Z957,Z1979,Z2771,Z3749⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3929,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1269,Z2280,(R u121 Z3028 121)⟩,⟨⟨Z532,Z4013,Z532,Z532⟩,(R (R Z1581 u91 91) u96 96),Z2425,(R Z3313 u96 96)⟩,⟨⟨(R u71 Z717 71),Z4131,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1839,(R u115 Z2646 115),Z3524⟩,⟨Z1041,Z2042,Z2794,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2834⟩,⟨⟨(R u1 Z373 1),Z3956,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1428,Z2337,(R Z3101 u122 122)⟩,⟨⟨Z599,(R (R Z4040 u48 48) u84 84),Z599,Z599⟩,(R u1 Z1659 1),Z2488,Z3372⟩,⟨⟨Z792,Z4159,Z792,Z792⟩,Z1892,(R Z2724 u61 61),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),(R Z2222 u105 105),Z2859⟩,⟨⟨Z450,Z3977,Z450,Z450⟩,Z1486,Z2369,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4061,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1725,Z2541,Z3433⟩,⟨Z860,(R u70 Z1946 70),Z2757,Z3680⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3911,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1186,(R u106 Z2260 106),Z2908⟩,⟨⟨(R u27 Z493 27),(R Z3999 u48 48),(R u27 Z493 27),(R u27 Z493 27)⟩,(R u32 (R u27 Z1541 27) 32),Z2411,(R Z3263 u125 125)⟩,⟨⟨(R Z682 u94 94),Z4108,(R Z682 u94 94),(R Z682 u94 94)⟩,Z1794,(R u115 Z2623 115),Z3498⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1997 71),Z2781,Z3763⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3933,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1293 u28 28) u58 58),Z2289,Z3052⟩,⟨⟨(R Z550 u28 28),Z4018,(R Z550 u28 28),(R Z550 u28 28)⟩,(R (R Z1585 u91 91) u96 96),Z2433,Z3317⟩,⟨⟨(R u71 Z726 71),Z4136,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1848,(R u115 Z2678 115),Z3563⟩,⟨(R Z1051 u69 69),Z2054,Z2801,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3863,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),Z2183,(R u115 Z2838 115)⟩,⟨⟨(R u1 Z382 1),(R Z3963 u48 48),(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1452 u61 61),(R u106 Z2356 106),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z610,(R Z4045 u84 84),Z610,Z610⟩,(R u65 Z1676 65),(R u57 Z2505 57),Z3378⟩,⟨⟨(R u1 Z802 1),Z4163,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1905,Z2736,Z3617⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,(R u71 Z1152 71),Z2233,(R Z2882 u52 52)⟩,⟨⟨(R u106 Z460 106),(R Z3981 u84 84),(R u106 Z460 106),(R u106 Z460 106)⟩,(R u32 Z1492 32),Z2379,Z3244⟩,⟨⟨(R u6 Z647 6),Z4081,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u106 Z1736 106),(R (R Z2565 u52 52) u58 58),Z3439⟩,⟨Z870,Z1952,Z2761,Z3719⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3919,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 (R u27 Z1220 27) 57),(R u106 Z2264 106),(R u57 Z2926 57)⟩,⟨⟨Z513,Z4005,Z513,Z513⟩,(R u27 Z1546 27),Z2415,Z3295⟩,⟨⟨(R u7 Z695 7),Z4112,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1812,(R u115 Z2630 115),Z3508⟩,⟨(R Z1025 u5 5),(R u71 Z2003 71),Z2785,Z3778⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3937,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R Z2301 u61 61),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨Z554,(R Z4024 u48 48),Z554,Z554⟩,(R u32 Z1601 32),Z2467,Z3321⟩,⟨⟨(R u71 Z732 71),(R Z4140 u48 48),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1852,Z2685,Z3569⟩,⟨Z1057,(R u57 Z2076 57),Z2805,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
