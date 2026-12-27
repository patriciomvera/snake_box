import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2470314 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1007667) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 3424633) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860085) (lf 15101304989)) (node (node (lf 1695889) (lf 17249050873) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 12080021511) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12685025441) (lf 15369789603)) (node (node (lf 1253401) (lf 3227941) (lf 1253401) (lf 1253401)) (node (lf 11215841098488869093392) (lf 98967321215016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13893214411) (lf 66528037642313)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (node (lf 855785096552530086) (lf 131956697071716) (lf 855785096552530086) (lf 855785096552530086)) (lf 1008921229322190992) (lf 1957999))) (node (node (node (lf 1089541) (lf 8523849851) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 3408255) (lf 56628003266595) (lf 56628003266595)) (lf 12685058221) (lf 123710025195727)) (node (node (lf 1204243) (lf 3326211) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 16107233392) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570617411) (lf 128108474425509)) (node (node (lf 828750302635262088) (lf 3309867) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557187603) (lf 123157382692916) (lf 3557187603) (lf 3557187603)) (lf 7315497029) (lf 1080992019110461608)) (node (node (lf 8191210140627843104918) (lf 3440987) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11511308765289750364184) (lf 1622166) (lf 132507192058063))) (node (node (node (lf 1368199) (lf 140754468831420) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 12080021509) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11732412989545260630046) (lf 6510338141)) (node (node (lf 801725406134829203) (lf 3162383) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 12483436602) (lf 11879686309) (lf 11879686309)) (lf 13758931139) (lf 56631493189671)) (node (node (lf 120409073901723) (lf 3522871) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286629) (lf 139650191573046) (lf 33538930286629) (lf 33538930286629)) (lf 5436465223) (lf 1071986468854513834)) (node (node (lf 2617548835) (lf 3309923) (lf 2617548835) (lf 2617548835)) (lf 101716973658265) (lf 104576584825608357357961242) (lf 62129722695761))) (node (node (node (lf 1417373) (lf 140754603065566) (lf 1417373) (lf 1417373)) (node (lf 89464347790445215167578120) (lf 16107044869) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551833775) (lf 1153045214564942032)) (node (node (lf 12147990677) (lf 3490073) (lf 12147990677) (lf 12147990677)) (node (lf 7449468967) (lf 16912621692) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 62129454243941)) (node (node (lf 85837127663781805736280084) (lf 3350935) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 828761849185206420) (lf 16912449608) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972615) (lf 16980517101)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 68725718605901) (lf 132507191877809)))) (node (node (node (node (lf 548871) (lf 1666398938913718322) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 3539321) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810909) (lf 16980353181)) (node (node (lf 1433759) (lf 141303956250849) (lf 1433759) (lf 1433759)) (node (lf 1342097980676988962) (lf 12482723847) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 855787295642878112) (lf 1859779)) (node (node (lf 1677893641) (lf 3227943) (lf 1677893641) (lf 1677893641)) (node (lf 11879702697) (lf 119858042454056) (lf 11879702697) (lf 11879702697)) (lf 13893198019) (lf 132506789404901)) (node (node (lf 6375596055) (lf 3457359) (lf 6375596055) (lf 6375596055)) (node (lf 855784546461073558) (lf 131956831289446) (lf 855784546461073558) (lf 855784546461073558)) (lf 6107586579) (lf 69826572574799))) (node (node (node (lf 565253) (lf 8523833403) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 3539327) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16980091037) (lf 15101321375)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 16912539772) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 130307766132901)) (node (node (lf 50031738724379) (lf 3309873) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 136351522422836) (lf 12550840499) (lf 12550840499)) (lf 13758980293) (lf 16040960227)) (node (node (lf 53328528777241) (lf 3277149) (lf 53328528777241) (lf 53328528777241)) (lf 101717107974313) (lf 6510157849) (lf 17114718439))) (node (node (node (lf 684626317392527492) (lf 1153060608667254972) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 12482723845) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819325087) (lf 6510338081)) (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 14630920282) (lf 15906218149) (lf 15906218149)) (lf 1026932878448541828) (lf 13208364209916567142438)) (node (node (lf 981886983952629915) (lf 3359035) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782356) (lf 125356808634426) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731147) (lf 1941613)) (node (node (lf 6644097059) (lf 3424613) (lf 6644097059) (lf 6644097059)) (lf 16711622825) (lf 122610379350219) (lf 111225344864161882050265136))) (node (node (node (lf 253969) (lf 140203706269886) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 16912449541) (lf 97318121824421) (lf 97318121824421)) (lf 12819341489) (lf 1153045214564843680)) (node (node (lf 30238650343447) (lf 3277083) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 98966247473176) (lf 12819243183) (lf 12819243183)) (lf 44535120453641) (lf 66528037642343)) (node (node (lf 14832345243) (lf 3227973) (lf 14832345243) (lf 14832345243)) (node (lf 34638441930791) (lf 126458467762266) (lf 34638441930791) (lf 34638441930791)) (lf 53331750412365) (lf 15906676941)) (node (node (lf 29140078370853) (lf 3408241) (lf 29140078370853) (lf 29140078370853)) (lf 105015911276715) (lf 12839366271999406604316) (lf 132507057660081)))) (node (node (node (node (lf 9518817198302440767492) (lf 8121032761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 3391869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12685107373) (lf 69825498701915)) (node (node (lf 139273) (lf 9482770506747171700960) (lf 139273) (lf 139273)) (node (lf 11745468587) (lf 14630469639) (lf 11745468587) (lf 11745468587)) (lf 1153025970560958624) (lf 59930162520101)) (node (node (lf 84122774184073) (lf 3408169) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833321) (lf 131952670539816) (lf 132503030833321) (lf 132503030833321)) (lf 1679437) (lf 132506789404841)) (node (node (lf 12819112095) (lf 3162451) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136309) (lf 136355548954736) (lf 66524279136309) (lf 66524279136309)) (lf 1802388) (lf 13503521126143398363182))) (node (node (node (lf 1613957) (lf 1711436586065690716) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 139269) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 17114587355)) (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 10201735192) (lf 7315267629) (lf 7315267629)) (lf 1017924579749298371) (lf 1062977070778040484)) (node (node (lf 10404368998033204142098) (lf 3424565) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282388643) (lf 12214403126) (lf 12282388643) (lf 12282388643)) (lf 14832771277) (lf 15906660523)) (node (node (lf 10805829785) (lf 3342687) (lf 10805829785) (lf 10805829785)) (lf 12416639129) (lf 189124053827608) (lf 17114718383))) (node (node (node (lf 630801) (lf 1720444884832075870) (lf 630801) (lf 630801)) (node (lf 57727112241189) (lf 14630469637) (lf 57727112241189) (lf 57727112241189)) (lf 17114325175) (lf 123710025212113)) (node (node (lf 99516071190675) (lf 3490067) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 15302008932) (lf 3288719403) (lf 3288719403)) (lf 56630151028807) (lf 128108608413863)) (node (node (lf 4093878299) (lf 3522875) (lf 4093878299) (lf 4093878299)) (node (lf 101716973740197) (lf 138550948364346) (lf 101716973740197) (lf 101716973740197)) (lf 100949364644900102929465414) (lf 68727060930637)) (node (node (lf 11476967587) (lf 3408231) (lf 11476967587) (lf 11476967587)) (lf 1531963) (lf 122060556427466) (lf 132507192107241))) (node (node (node (lf 385031) (lf 141304358969585) (lf 385031) (lf 385031)) (node (lf 97318121808009) (lf 139271) (lf 97318121808009) (lf 97318121808009)) (lf 12819308705) (lf 6778806339)) (node (node (lf 10268893331) (lf 3277089) (lf 10268893331) (lf 10268893331)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 4899512329) (lf 66527500754985)) (node (node (lf 12684861589) (lf 3342663) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579666835947542) (lf 139652607492186) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 88253503491431971867082756) (lf 3359091) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844221098) (lf 123709890977949) (lf 9445818464107210014928)))) (node (node (node (node (lf 1335443) (lf 140754200363192) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 3506557) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665309) (lf 69825364451407)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 15301927012) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 13134550210374361710628)) (node (node (lf 720660063086346376) (lf 3162411) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 136904835899561)) (node (node (lf 14966579355) (lf 3277145) (lf 14966579355) (lf 14966579355)) (node (lf 31339638497305) (lf 139654620758136) (lf 31339638497305) (lf 31339638497305)) (lf 14966907031) (lf 17114734831))) (node (node (node (lf 319495) (lf 1711436585126035516) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 10200743941) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 17114587343)) (node (node (lf 12013707411) (lf 3244301) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 12080783412) (lf 11879686315) (lf 11879686315)) (lf 55530505150531) (lf 1892455)) (node (node (lf 120407060603027) (lf 3359031) (lf 120407060603027) (lf 120407060603027)) (node (lf 6863008549520194945170) (lf 126456051843126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15906611405) (lf 16040681643)) (node (node (lf 15100813469) (lf 3490145) (lf 15100813469) (lf 15100813469)) (lf 136901614297241) (lf 52233044189211) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 141304358887647) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 15301640197) (lf 57727649128485) (lf 57727649128485)) (lf 105015911309471) (lf 141302345490593)) (node (node (lf 12147925139) (lf 3162391) (lf 12147925139) (lf 12147925139)) (node (lf 3154468903) (lf 16107315312) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 8781695141208057757862)) (node (node (lf 6241394717) (lf 3162431) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447573) (lf 15301640264) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 13429734148748914294828)) (node (node (lf 12013854883) (lf 3309933) (lf 12013854883) (lf 12013854883)) (lf 94905178124558541550665770) (lf 1810525) (lf 141303419363561))) (node (node (node (lf 647215) (lf 17249067249) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 10200743943) (lf 128105521225897) (lf 128105521225897)) (lf 17248542881) (lf 13060754226330580041762)) (node (node (lf 10671546515) (lf 3424547) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 131951596797976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 50032947060803) (lf 62129454227497)) (node (node (lf 1302559) (lf 3457353) (lf 1302559) (lf 1302559)) (node (lf 101717107957911) (lf 136354475212896) (lf 101717107957911) (lf 101717107957911)) (lf 123709085573325) (lf 139104396091565)) (node (node (lf 99517145063587) (lf 3539315) (lf 99517145063587) (lf 99517145063587)) (lf 855786745484361882) (lf 139103053766861) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 286725) (lf 811091) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 139103322218701)) (node (node (lf 1302663) (lf 141304224686305) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 12080701492) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248526513) (lf 1892579)) (node (node (lf 1677910025) (lf 3309861) (lf 1677910025) (lf 1677910025)) (node (lf 11216124826914795126800) (lf 100066832859176) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 13758980291) (lf 66528037642281)) (node (node (lf 4228112411) (lf 3457357) (lf 4228112411) (lf 4228112411)) (node (lf 855785096552530070) (lf 136354743648356) (lf 855785096552530070) (lf 855785096552530070)) (lf 1080978823360118928) (lf 69826572574823))) (node (node (node (lf 73733) (lf 8389615707) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 3441023) (lf 56628540137507) (lf 56628540137507)) (lf 12685058205) (lf 123710025195679)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 16643981319) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 130307497681093)) (node (node (lf 1269787) (lf 3178801) (lf 1269787) (lf 1269787)) (node (lf 3959873587) (lf 125356405981236) (lf 3959873587) (lf 3959873587)) (lf 7315628109) (lf 1117020816129425576)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (lf 11511308765289750265880) (lf 14899789974) (lf 132507192058031))) (node (node (node (lf 1630343) (lf 140754468700348) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 12080685108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11732696719070832476190) (lf 53332690051153)) (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 589841) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 13208364209916567371846)) (node (node (lf 120409073868947) (lf 3178809) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538930286613) (lf 12482838586) (lf 33538930286613) (lf 33538930286613)) (lf 6376005711) (lf 130857723052202)) (node (node (lf 2885984291) (lf 3342691) (lf 2885984291) (lf 2885984291)) (lf 136901614280873) (lf 104576584825608357357895706) (lf 62129722499121))) (node (node (node (lf 1679517) (lf 140754603065534) (lf 1679517) (lf 1679517)) (node (lf 89464347826474012186542088) (lf 16107217008) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833759) (lf 1013431976714698912)) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 17046683665) (lf 7449600047) (lf 7449600047)) (lf 4899528773) (lf 66527500755045)) (node (node (lf 10805813403) (lf 3547567) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 17046683720) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 16175177933)) (node (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (lf 103916399648939) (lf 68725718605853) (lf 141303419347177)))) (node (node (node (node (lf 286739) (lf 1859763) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 3187075) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11658617006051033448476) (lf 9298167940976811278492)) (node (node (lf 1695903) (lf 17249018097) (lf 1695903) (lf 1695903)) (node (lf 1342104577880981547) (lf 12483354682) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1153025970829459632) (lf 1859747)) (node (node (lf 3825410069) (lf 3309863) (lf 3825410069) (lf 3825410069)) (node (lf 132503030849705) (lf 123156577386536) (lf 132503030849705) (lf 132503030849705)) (lf 14698537163) (lf 136904835916005)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (lf 1522266157645053970) (lf 69826572574767))) (node (node (node (lf 1122437) (lf 8255135803) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 57349) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100905971885) (lf 140202833862863)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 17046683655) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 3326257) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170915) (lf 138550545711156) (lf 12148170915) (lf 12148170915)) (lf 14832738507) (lf 16040960203)) (node (node (lf 10625473221738958618640) (lf 3342685) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101717107974297) (lf 8120967193) (lf 16040911055))) (node (node (node (lf 756683911430455428) (lf 2089087) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (lf 17114325179) (lf 6510321745)) (node (node (lf 10182728842672787832836) (lf 3326223) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15906349229) (lf 15033171985) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 128108608643271)) (node (node (lf 1286173) (lf 3391803) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 126456320278586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989319) (lf 68727060930661)) (node (node (lf 6644129827) (lf 3457381) (lf 6644129827) (lf 6644129827)) (lf 16711622809) (lf 122610379350171) (lf 13577312605488510795824))) (node (node (node (lf 385041) (lf 141304359002361) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 16912523388) (lf 128104447402149) (lf 128104447402149)) (lf 12819341473) (lf 1153045214430625952)) (node (node (lf 10256524826167014998022) (lf 3522845) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040468655) (lf 100065759117336) (lf 16040468655) (lf 16040468655)) (lf 4899528713) (lf 62129454243913)) (node (node (lf 10805813397) (lf 3342661) (lf 10805813397) (lf 10805813397)) (node (lf 34638441930775) (lf 131956025983066) (lf 34638441930775) (lf 34638441930775)) (lf 62127843434569) (lf 15906676909)) (node (node (lf 55528357437477) (lf 3441009) (lf 55528357437477) (lf 55528357437477)) (lf 105015911276699) (lf 12839492372788972978204) (lf 141303419314385)))) (node (node (node (node (lf 1204359) (lf 206716307046456) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 3416479) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685107357) (lf 53332690034719)) (node (node (lf 270353) (lf 3162371) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 15033171975) (lf 102815948431523) (lf 102815948431523)) (lf 1153024871049330848) (lf 59930162274341)) (node (node (lf 101715094462613) (lf 3424553) (lf 101715094462613) (lf 101715094462613)) (node (lf 16174686381) (lf 136350717116456) (lf 16174686381) (lf 16174686381)) (lf 5436448843) (lf 136904835915945)) (node (node (lf 14966595743) (lf 3227987) (lf 14966595743) (lf 14966595743)) (node (lf 31339772715033) (lf 138554572243056) (lf 31339772715033) (lf 31339772715033)) (lf 1605780) (lf 13503584177088541343790))) (node (node (node (lf 1105927) (lf 1711436586065690684) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 1187845) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 14967070879)) (node (node (lf 82814444134824463330082835) (lf 3293449) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 11274616849) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 1044961022799544484)) (node (node (lf 102815008792731) (lf 3473717) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (lf 15906513101) (lf 15906463915)) (node (node (lf 123705863954585) (lf 3375457) (lf 123705863954585) (lf 123705863954585)) (lf 16711622839) (lf 189124053631000) (lf 140203773452495))) (node (node (node (lf 368669) (lf 1720444884832075838) (lf 368669) (lf 368669)) (node (lf 31339370061863) (lf 14630821978) (lf 31339370061863) (lf 31339370061863)) (lf 17114325167) (lf 141302345490653)) (node (node (lf 10268876947) (lf 3195157) (lf 10268876947) (lf 10268876947)) (node (lf 3288719399) (lf 15435874321) (lf 3288719399) (lf 3288719399)) (lf 56630151012419) (lf 131407143297191)) (node (node (lf 6241361947) (lf 3195197) (lf 6241361947) (lf 6241361947)) (node (lf 101716973740181) (lf 139650460008506) (lf 101716973740181) (lf 101716973740181)) (lf 14027448523) (lf 68727060930605)) (node (node (lf 12013838499) (lf 3424615) (lf 12013838499) (lf 12013838499)) (lf 34638710399003) (lf 122060556427418) (lf 141303419363565))) (node (node (node (lf 647175) (lf 141304358969569) (lf 647175) (lf 647175)) (node (lf 128104984289445) (lf 1187847) (lf 128104984289445) (lf 128104984289445)) (lf 17248542905) (lf 6778806307)) (node (node (lf 100615985504407) (lf 3293473) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 123155503644696) (lf 12819226791) (lf 12819226791)) (lf 7047028745) (lf 57731273269289)) (node (node (lf 14832345237) (lf 3375433) (lf 14832345237) (lf 14832345237)) (node (lf 11437233557518980268054) (lf 125359358771296) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 88255274378863047984037892) (lf 3391859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844221082) (lf 14832853197) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597587) (lf 17181909176) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 3539325) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021045) (lf 69825364451359)) (node (node (lf 1319057) (lf 3227907) (lf 1319057) (lf 1319057)) (node (lf 11745452195) (lf 15435874311) (lf 11745452195) (lf 11745452195)) (lf 5570601027) (lf 13134568226422339960868)) (node (node (lf 828750302635278484) (lf 3195179) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 12819095703) (lf 3342681) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119913) (lf 139654889193596) (lf 66524279119913) (lf 66524279119913)) (lf 1818822) (lf 16175194319))) (node (node (node (lf 581639) (lf 141304224653533) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 10201636888) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 17114587295)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 12214255633) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 61029942616163)) (node (node (lf 120409073885339) (lf 3408183) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 15235375275)) (node (node (lf 15100813465) (lf 3514795) (lf 15100813465) (lf 15100813465)) (lf 12416622761) (lf 51133398278171) (lf 62129856946281))) (node (node (node (lf 1286289) (lf 141304358887615) (lf 1286289) (lf 1286289)) (node (lf 57728185999397) (lf 15301910628) (lf 57728185999397) (lf 57728185999397)) (lf 140200551866551) (lf 141302345474257)) (node (node (lf 99516339658901) (lf 3211543) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 16643981329) (lf 4228243499) (lf 4228243499)) (lf 15503777987) (lf 1044962122311188646)) (node (node (lf 4093878293) (lf 3211583) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 15435874376) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 13429788193594314162220)) (node (node (lf 15235080355) (lf 3342701) (lf 15235080355) (lf 15235080355)) (lf 94905178124558541550665754) (lf 53332555817037) (lf 132507192074449))) (node (node (node (lf 9961593105864873607174) (lf 17249067233) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 10201653272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12685090993) (lf 15504023779)) (node (node (lf 12282159251) (lf 3522851) (lf 12282159251) (lf 12282159251)) (node (lf 1450033) (lf 136349643374616) (lf 1450033) (lf 1450033)) (lf 50033081278531) (lf 66527500738633)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (node (lf 101717107859607) (lf 138553498501216) (lf 101717107859607) (lf 101717107859607)) (lf 132505178595533) (lf 139104127590605)) (node (node (lf 125905424130211) (lf 3252619) (lf 125905424130211) (lf 125905424130211)) (lf 1548349) (lf 139103053766813) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 155655) (lf 811059) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860061) (lf 139103322218653)) (node (node (lf 1433735) (lf 17249050865) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 12214255623) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248526497) (lf 15504007363)) (node (node (lf 3825410071) (lf 3162407) (lf 3825410071) (lf 3825410071)) (node (lf 11216124826914660876304) (lf 102265856147496) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14698520779) (lf 62129453998121)) (node (node (lf 6375596059) (lf 3490125) (lf 6375596059) (lf 6375596059)) (node (lf 828762948696850582) (lf 138553766936676) (lf 828762948696850582) (lf 828762948696850582)) (lf 1080987069898653840) (lf 62129856897103))) (node (node (node (lf 172037) (lf 8389615675) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 3473791) (lf 56628540203047) (lf 56628540203047)) (lf 16980091061) (lf 15101321423)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 16644104312) (lf 3288703019) (lf 3288703019)) (lf 97322144410151951708749891) (lf 125909316706469)) (node (node (lf 50029859676187) (lf 3211569) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691405347) (lf 126455917625396) (lf 3691405347) (lf 3691405347)) (lf 100344827939109294114947140) (lf 1117024664621465768)) (node (node (lf 53328528793629) (lf 3178845) (lf 53328528793629) (lf 53328528793629)) (lf 11511308765289616048152) (lf 14899789974) (lf 140203907735759))) (node (node (node (lf 40134926082057) (lf 1153060608667254972) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 12214255621) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12819325111) (lf 53332690051105)) (node (node (lf 29138736029715) (lf 3244303) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 1187912) (lf 15906250925) (lf 15906250925)) (lf 15369543875) (lf 13208364209916567371814)) (node (node (lf 837756402579759250) (lf 3211577) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638464533) (lf 119859250413626) (lf 31339638464533) (lf 31339638464533)) (lf 7449747535) (lf 129757540335786)) (node (node (lf 6644080675) (lf 3375461) (lf 6644080675) (lf 6644080675)) (lf 136901614280857) (lf 104576584816600607743361050) (lf 13577312605488510992464))) (node (node (node (lf 1679533) (lf 140754602934462) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582280) (lf 16643981317) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371806279240076607646) (lf 1153045214564941984)) (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 17046839422) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 10537361557) (lf 3424579) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 123159932829786) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 16175177901)) (node (node (lf 55528088969251) (lf 3342703) (lf 55528088969251) (lf 55528088969251)) (lf 103916399648923) (lf 68725987057741) (lf 132507057856689)))) (node (node (node (node (lf 548883) (lf 1851570) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 3219847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11658900734477227884572) (lf 1826911)) (node (node (lf 1695919) (lf 17249018081) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 589831) (lf 96218878664867) (lf 96218878664867)) (lf 1153025970829459616) (lf 1876069)) (node (node (lf 84626873552489231146975240) (lf 3326247) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16174686383) (lf 125355600674856) (lf 16174686383) (lf 16174686383)) (lf 14698504387) (lf 128108608659625)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813353) (lf 138553901154406) (lf 31339772813353) (lf 31339772813353)) (lf 14832672917) (lf 69826438291535))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 1105925) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 140202833862815)) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 17046757502) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 130307497435301)) (node (node (lf 50031738707987) (lf 3375413) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170899) (lf 139650057355316) (lf 12148170899) (lf 12148170899)) (lf 15906480331) (lf 16040960171)) (node (node (lf 10805829789) (lf 3162463) (lf 10805829789) (lf 10805829789)) (lf 136901614297269) (lf 8120770585) (lf 16040911023))) (node (node (node (lf 237585) (lf 69827243532351) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 589829) (lf 26940786663461) (lf 26940786663461)) (lf 12819292335) (lf 6510321697)) (node (node (lf 10182836931263069331460) (lf 3391763) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8707709976289488486564) (lf 15033573472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 43435608825923) (lf 131407277777095)) (node (node (lf 2214830107) (lf 3440955) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 131953878499386) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731143) (lf 62129722662989)) (node (node (lf 87650737709102135901454371) (lf 3539301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136901614182553) (lf 121510733373595) (lf 13577312605488242360368))) (node (node (node (lf 647185) (lf 141304359002337) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 17046683653) (lf 128104984289447) (lf 128104984289447)) (lf 17248542909) (lf 1859683)) (node (node (lf 10256632912558071889926) (lf 3178785) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11745452199) (lf 102264782405656) (lf 11745452199) (lf 11745452199)) (lf 5436416069) (lf 62129454243881)) (node (node (lf 12684894365) (lf 3211591) (lf 12684894365) (lf 12684894365)) (node (lf 34638307581975) (lf 136354072559706) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192783) (lf 16980484301)) (node (node (lf 55528894308389) (lf 3457393) (lf 55528894308389) (lf 55528894308389)) (lf 105015911211163) (lf 15101305051) (lf 141303419314353)))) (node (node (node (node (lf 1335431) (lf 141303956185273) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (lf 16980091067) (lf 69825498701903)) (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (node (lf 11611234467) (lf 15033491552) (lf 11611234467) (lf 11611234467)) (lf 1597507) (lf 13134568226422340206660)) (node (node (lf 88520954912905) (lf 3457321) (lf 88520954912905) (lf 88520954912905)) (node (lf 16174686377) (lf 138549740404776) (lf 16174686377) (lf 16174686377)) (lf 5167996997) (lf 136905372803301)) (node (node (lf 10671579287) (lf 3277139) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136297) (lf 139654083887216) (lf 66524279136297) (lf 66524279136297)) (lf 14765555860) (lf 13503584176538181550126))) (node (node (node (lf 73735) (lf 1711436586065559612) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 1089553) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148511) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 11275477032) (lf 7315234853) (lf 7315234853)) (lf 42336097181763) (lf 1062975421309026468)) (node (node (lf 120407194837147) (lf 3506485) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 123157516910646) (lf 12550824099) (lf 12550824099)) (lf 14832738501) (lf 16040878283)) (node (node (lf 15100813471) (lf 3408225) (lf 15100813471) (lf 15100813471)) (lf 101717107875993) (lf 1794139) (lf 140203773452463))) (node (node (node (lf 630813) (lf 1720444884831944766) (lf 630813) (lf 630813)) (node (lf 31339370061861) (lf 15033171973) (lf 31339370061861) (lf 31339370061861)) (lf 17114325151) (lf 123710025212065)) (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 15436226662) (lf 4228259887) (lf 4228259887)) (lf 12027628456416746422278) (lf 1071984270166999238)) (node (node (lf 2214830101) (lf 3277117) (lf 2214830101) (lf 2214830101)) (node (lf 103915996995749) (lf 14630469704) (lf 103915996995749) (lf 103915996995749)) (lf 14027448519) (lf 68726792429645)) (node (node (lf 15235063971) (lf 3457383) (lf 15235063971) (lf 15235063971)) (lf 33539064487963) (lf 120960977551514) (lf 132507192107217))) (node (node (node (lf 385055) (lf 17249067257) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 1105937) (lf 128105521160357) (lf 128105521160357)) (lf 12819243169) (lf 6913024067)) (node (node (lf 10671562903) (lf 3359011) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 125354526933016) (lf 16040452263) (lf 16040452263)) (lf 99135754491495030974873608) (lf 66528037642341)) (node (node (lf 14832607389) (lf 3408201) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579666835849238) (lf 126458870415456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 88255274414894044026257412) (lf 3424627) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 855787295844155546) (lf 16980353243) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597603) (lf 16712007864) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 3359103) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021037) (lf 12913153249393756454942)) (node (node (lf 1450129) (lf 3260675) (lf 1450129) (lf 1450129)) (node (lf 12550791339) (lf 15436144742) (lf 12550791339) (lf 12550791339)) (lf 6644342851) (lf 130307766132963)) (node (node (lf 828746454143238280) (lf 3244331) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959857203) (lf 12080185396) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 1117024664621465828)) (node (node (lf 14966579351) (lf 3359067) (lf 14966579351) (lf 14966579351)) (lf 66524279119897) (lf 14899789974) (lf 16175194287))) (node (node (node (lf 1122439) (lf 141304224522429) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 11274616837) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 9371954918371161129118)) (node (node (lf 12013723795) (lf 3293453) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 12215001142) (lf 12684992683) (lf 12684992683)) (lf 11953832472922519257092) (lf 61029942616103)) (node (node (lf 102815008776339) (lf 3424567) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 136351656640566) (lf 33538661834789) (lf 33538661834789)) (lf 1695823) (lf 130857723248842)) (node (node (lf 8264866511433774596240) (lf 3195235) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12416622745) (lf 52232909905947) (lf 62129856946257))) (node (node (node (lf 1417361) (lf 141304358756543) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 15435874309) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866543) (lf 123709890896033)) (node (node (lf 10537345173) (lf 3227927) (lf 10537345173) (lf 10537345173)) (node (lf 7449468971) (lf 16644186232) (lf 7449468971) (lf 7449468971)) (lf 15503843527) (lf 1071983720075411622)) (node (node (lf 6241361941) (lf 3277119) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571364) (lf 16107044936) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972619) (lf 13429788191944442740780)) (node (node (lf 12013887651) (lf 3162479) (lf 12013887651) (lf 12013887651)) (lf 94905178115550791936065562) (lf 68725987057755) (lf 132507192074417))) (node (node (node (lf 1302673) (lf 141304224751857) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 11274616839) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12685090977) (lf 1876195)) (node (node (lf 12282224791) (lf 3178789) (lf 12282224791) (lf 12282224791)) (node (lf 62125695688745) (lf 138548666662936) (lf 62125695688745) (lf 62125695688745)) (lf 1486230763086635074) (lf 66527500738601)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (node (lf 100617327796375) (lf 139653010145376) (lf 100617327796375) (lf 100617327796375)) (lf 132506252353743) (lf 139104127590573)) (node (node (lf 99517413499043) (lf 3375481) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504365) (lf 15101305037) (lf 1007715))))) (node (node (node (node (node (lf 286727) (lf 679987) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810925) (lf 16980353229)) (node (node (lf 1695879) (lf 17249050849) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 12214919222) (lf 1400875) (lf 1400875)) (lf 17248428193) (lf 15504007331)) (node (node (lf 2214797333) (lf 3211559) (lf 2214797333) (lf 2214797333)) (node (lf 11879702701) (lf 11274879016) (lf 11879702701) (lf 11879702701)) (lf 120410416439491) (lf 66527500509225)) (node (node (lf 4228112407) (lf 3359055) (lf 4228112407) (lf 4228112407)) (node (lf 855785096552431766) (lf 139653278580836) (lf 855785096552431766) (lf 855785096552431766)) (lf 6107586627) (lf 62129856897071))) (node (node (node (lf 303109) (lf 8523833435) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 3506559) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16980091053) (lf 17114603743)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 16912449543) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 130307766132933)) (node (node (lf 50029725442067) (lf 3244337) (lf 50029725442067) (lf 50029725442067)) (node (lf 12282405043) (lf 131953475846196) (lf 12282405043) (lf 12282405043)) (lf 14027432139) (lf 1117024664621449384)) (node (node (lf 53328528793625) (lf 3195229) (lf 53328528793625) (lf 53328528793625)) (lf 12416639157) (lf 8120967241) (lf 140203907735727))) (node (node (node (lf 79791760533807327459983364) (lf 139104060407996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447494) (lf 12214902838) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819325103) (lf 6510338129)) (node (node (lf 29139004465171) (lf 3260687) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992677) (lf 14630469649) (lf 12684992677) (lf 12684992677)) (lf 15369609413) (lf 13208337187768711561254)) (node (node (lf 981871590655615122) (lf 3277113) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782372) (lf 123157785346106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5302214727) (lf 130857051963562)) (node (node (lf 2886000675) (lf 3391845) (lf 2886000675) (lf 2886000675)) (lf 12416524441) (lf 104576584825607806998102042) (lf 13577312605488510992432))) (node (node (node (lf 918828892453732484) (lf 1153061708313116862) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678565896) (lf 16644087928) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12819341497) (lf 9445746397716005126304)) (node (node (lf 30238247673875) (lf 3244315) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 92369177608216) (lf 11879702695) (lf 11879702695)) (lf 5436416071) (lf 57731273498665)) (node (node (lf 12684861595) (lf 3195205) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (lf 1712209) (lf 16980484325)) (node (node (lf 55528894275619) (lf 3375473) (lf 55528894275619) (lf 55528894275619)) (lf 103916399583387) (lf 68725987057693) (lf 141303419347153)))) (node (node (node (node (lf 548899) (lf 2039929) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 3375485) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685107381) (lf 53332690034767)) (node (node (lf 927837191354318982) (lf 17248952545) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 1105992) (lf 102816082665643) (lf 102816082665643)) (lf 1153025970829394080) (lf 59930430972003)) (node (node (lf 88520954929301) (lf 3375401) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879686313) (lf 126455112319016) (lf 11879686313) (lf 11879686313)) (lf 981897982156300482) (lf 136905372803303)) (node (node (lf 10805829783) (lf 3342673) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813337) (lf 139653412798566) (lf 31339772813337) (lf 31339772813337)) (lf 1802436) (lf 69826438291503))) (node (node (node (lf 1351813) (lf 68726792364093) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 1089543) (lf 100616656707747) (lf 100616656707747)) (lf 9298010295745849426076) (lf 14967070927)) (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 10200743953) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 1062977070778040516)) (node (node (lf 10404224882845128286226) (lf 3391797) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550856883) (lf 102266795671606) (lf 12550856883) (lf 12550856883)) (lf 14027432133) (lf 15906660555)) (node (node (lf 123705863954589) (lf 3318163) (lf 123705863954589) (lf 123705863954589)) (lf 12416639145) (lf 189124053827656) (lf 17114718415))) (node (node (node (lf 368657) (lf 69826438225983) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 1089608) (lf 22542605918217) (lf 22542605918217)) (lf 12819292319) (lf 12986944728738600452128)) (node (node (lf 86321931657363) (lf 3473683) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 15301640209) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 131407277777063)) (node (node (lf 1946378261) (lf 3506491) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 136351925076026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449862223) (lf 62129722662957)) (node (node (lf 11208532131) (lf 3359079) (lf 11208532131) (lf 11208532131)) (lf 9150418326558640242840) (lf 122610245001371) (lf 13577312604388730732592))) (node (node (node (lf 253959) (lf 17249067261) (lf 253959) (lf 253959)) (node (lf 128104447402121) (lf 17046741118) (lf 128104447402121) (lf 128104447402121)) (lf 12819308721) (lf 6913040483)) (node (node (lf 10256632915856673923078) (lf 3211553) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819226795) (lf 10201137176) (lf 12819226795) (lf 12819226795)) (lf 44535120437257) (lf 66527500755017)) (node (node (lf 14832378013) (lf 3227975) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947558) (lf 138553095848026) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62127843418185) (lf 16980484269)) (node (node (lf 55528894341157) (lf 3482023) (lf 55528894341157) (lf 55528894341157)) (lf 102816351084699) (lf 123709890977997) (lf 132506789224625)))) (node (node (node (node (lf 1597575) (lf 17181909224) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 3473789) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665325) (lf 69825498701855)) (node (node (lf 663569) (lf 3195139) (lf 663569) (lf 663569)) (node (lf 12550774955) (lf 15301640199) (lf 12550774955) (lf 12550774955)) (lf 4765294659) (lf 13134568226422340206628)) (node (node (lf 6789122479188201341064) (lf 3522857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 139649252048936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241755211) (lf 132506789388457)) (node (node (lf 12819095707) (lf 3178841) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136281) (lf 138555109113976) (lf 66524279136281) (lf 66524279136281)) (lf 14765555860) (lf 16175194343))) (node (node (node (lf 188423) (lf 14020088513050138345532) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 1187973) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705591) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 12080021521) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 1062977070777794724)) (node (node (lf 102814874558611) (lf 3522869) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 125356540198966) (lf 12550824083) (lf 12550824083)) (lf 15906480325) (lf 16040878251)) (node (node (lf 10805813401) (lf 3473761) (lf 10805813401) (lf 10805813401)) (lf 136901614297257) (lf 52233044189267) (lf 9372026984762097385646))) (node (node (node (lf 630829) (lf 14093884496544365527102) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 15033475168) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309487) (lf 123710025113761)) (node (node (lf 10537312403) (lf 3277077) (lf 10537312403) (lf 10537312403)) (node (lf 7449485359) (lf 16107044881) (lf 7449485359) (lf 7449485359)) (lf 13893165251) (lf 1071984270166999206)) (node (node (lf 4093911069) (lf 3309885) (lf 4093911069) (lf 4093911069)) (node (lf 99517816152213) (lf 15033172040) (lf 99517816152213) (lf 99517816152213)) (lf 14966989007) (lf 68726792429613)) (node (node (lf 11476983971) (lf 3539303) (lf 11476983971) (lf 11476983971)) (lf 34638576115739) (lf 122060489179290) (lf 132507192107185))) (node (node (node (lf 647199) (lf 141304358904033) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 1187975) (lf 128104447385737) (lf 128104447385737)) (lf 17248542897) (lf 6913024035)) (node (node (lf 12282175639) (lf 3391779) (lf 12282175639) (lf 12282175639)) (node (lf 16040583343) (lf 126454038577176) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 62129454227529)) (node (node (lf 8117414157133615939732) (lf 3424585) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579116744491030) (lf 131956428636256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 95119098552483) (lf 3473779) (lf 95119098552483) (lf 95119098552483)) (lf 846779546229620890) (lf 14832853149) (lf 9445818464107209818288)))) (node (node (node (node (lf 873787397950718084) (lf 140754200363192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 3383707) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021021) (lf 15101321435)) (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (node (lf 12550758563) (lf 16107044871) (lf 12550758563) (lf 12550758563)) (lf 5033746499) (lf 128108474425541)) (node (node (lf 828750302635278472) (lf 3260715) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557187619) (lf 119858847760436) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 9150666052579048063144)) (node (node (lf 14966841503) (lf 3391835) (lf 14966841503) (lf 14966841503)) (lf 66524279021593) (lf 1818774) (lf 140203907735783))) (node (node (node (lf 1237127) (lf 140754468831452) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 11275378728) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 1843297)) (node (node (lf 12013756563) (lf 3326221) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 12482723857) (lf 15906218155) (lf 15906218155)) (lf 11953940561512599404548) (lf 61029808365607)) (node (node (lf 120407194820755) (lf 3473719) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834773) (lf 138550679928886) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 130857723248810)) (node (node (lf 1335331) (lf 3260771) (lf 1335331) (lf 1335331)) (lf 16711622837) (lf 104576584825608357357961290) (lf 62129856946225))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 15436128358) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866527) (lf 141302345474209)) (node (node (lf 12147957909) (lf 3277079) (lf 12147957909) (lf 12147957909)) (node (lf 4228243495) (lf 16912449553) (lf 4228243495) (lf 4228243495)) (lf 1035941177349128326) (lf 1908841)) (node (node (lf 6241624093) (lf 3309887) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571348) (lf 16643981384) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714443) (lf 16175177957)) (node (node (lf 8338730055520019054755) (lf 3211631) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 94905178124557991190806554) (lf 53332555816989) (lf 141303419363537))) (node (node (node (lf 1433745) (lf 141304224751841) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 11275395112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248526521) (lf 15369789635)) (node (node (lf 6715326495144419672198) (lf 3195173) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 139648178307096) (lf 62125695672361) (lf 62125695672361)) (lf 113813212455107) (lf 57731139051561)) (node (node (lf 6375612447) (lf 3244363) (lf 6375612447) (lf 6375612447)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353741) (lf 9298240007367613317292)) (node (node (lf 125905692565667) (lf 3408249) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504349) (lf 16980386013) (lf 1007699))))))
set_option maxRecDepth 524288 in
private def p2470314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c36b4c4187b225264568948987f28cc516845908ae023a61ec31d1877009c012834a98730ecc40d4c378996168261ac3bf06962902619c70b102d30c63b3884092df27ec4b7489980f6230c44c891b0511303e607892e923f1094249489f91d2227c48f8288985f0c9c1d68384985b222440b4c2b93c2247a614c31d08020d1a613ca1f139d3096337869698471d443a98058983314ac60c4c218d661ac429b877500cd306e2b18c1a983f0a7c3a34c1d8f2e1d1a60dc2f7011d3066296883e982f0f942e94c158d022032609c9c7181f284c4ff49d593de27525f4c34717cb078435a4be397d22df45f28be30e721cec14e829f159a2a5452b8c03011e156c284855d0b4a007c05e880c9807117c31d886897d3300c5bd8be317ca0a7414f8297159a2a5452b882717d22d94286850b0a0a007c047806702860cdc2fd8c0a98072f8c5f2829d053e0a5c5668a9514ae20844118b7d16ca14342858505003e023c0338c0302860cdc22f817507e5302e1f9819f0ba5300e5f18be5053a0a7c5668a9514ae20844118b7d16ca1434601801f1813050c2e94c0788920fca5f8c8a913952f9e10f836e97c72f9414e8297159a2a5452b8be717c62df4410882716f62d940a081430276023c5ec8bc900ce1cf42fc85650ba12f8e5f38be5053a0a5c5668a9514ae2fc45bd882316ca05040a1813b18062f8c5ec80670ba22ff629c873c97e32f945f383ef17e2301c5f28be707de2ff439b880c97fb2f945668a5702d20fb45e4829d152a1cf45ec8869027a2ff25f3cc0f17ca2fc45f385d716ca209c5be882316f63024605883b10c1302e5f88be70bae2d944138b7d1046302c5bd4c118c0e019a607cbe517e22f9c2eb8b65104e2df44118b7b0e5a302e437884098133024423872d10d130261f48c07908e1cc44064be797e22f9414e829717ce2d94413882316fa2dec6048c0b180e303c42e8842981f2f9414b829d17ce2d944118b7b17e2209c5be8c0b181b21bc4314c0b8e5a21644204c0990161cc4420885d07e5301e39e883b10c630161f4880c97cf2b3454a8a570baa300c5be882116f62f9c2fd806697e32f9414e8acd152a0f9c5f88b7d082a2dec4118b650bae300e31b8635011d3006341880c97ff1e644314bfd8c72023a5fdc6b50d5e1c641054bf38dbe205a5f8cbe507ce0a5c5668a571042209c5bd8b65083e2fea5f3c5f90ba92f965668a5717ca2f9c40583f717e22fcc5be8821104e2dec5b2841f083a2fee2ea8bf58bf2019a5f9cbf117ca2f9c40583f707f22b3454a8a5708be11745f1808f0e862fe45bd882316ca18d42eb4bf197ca2f9c40583f707f22b3454a8a5717d22df422f845d011e14042858bf097cf2f945668a9514ae2f9c5be8bfb17c61d1c5fa83f707ea0cd419b8bf3003d2fd654a8acd17ce2df45fd8be30e8e1cfc5f28a5717f22fd45bd882316ca142c047845d17da0fe25fdcbe716fa2f945668a9514ae117c1fa83f9066a0cdc00f8bf50e8a2fe45bd882316ca18dc2eb4bf9883e2f225facacd14ae14342818bf196ca208c5bd841f083a019a5f3cbe5159a2a5452b8821104e2dec5b28be70a1a2fa41fb8bed866a0cdc00f4be990422dec20f8be897cf1d145e485fb0ba92f965668a9514ae2f940b38bed0282050c5ec8bef17c62df44108be916f62f245f34bef8e7e1d1c165852d00cd2fb65f68be5959a2a5452b8be5028602ec19b8137027a2d941f8882710462df45bd845d1792023c5f3855b0aba16925f5c4b30b252f965668a9514ae2f645f5814102762f9400f833507e22fbc39f87471792142c5bd808f10422fc25f5ca57152a2d944138b7d17d6007c19a844b07e12fae5fa814702d205945b2882316f62fac5bc8a57152a2f645fc83f117de2fcc3a34bf98ffa0cbc1948847166a2c843a487610ece0e445bb8b730dea2eb44ff88a5138e1a54259859497eb2d944118b7b104e2df452b8a95159a04cc22f8199032a2f241f88be7066a007c25685a497d7295c54a8bd917f20cd41f5801f17ca2d945fa8827104606645be8beb16f52f965668a9514ae050409d8bdb0a1a2f243a38b7b10422f925fcca57152a2f6456683f1032e2fbc39f87470a5a2fcc00f8bf50276142c033808f05922fde17981de97eb2d940a38827104605a45be8b7b10d6210a5f9cacd152a14342848b65011e209c5f8c45d16f92fbe0cb8acd152a295c17b808f0f5e157c5be8be71042209c5bd8b6502762f225f6cb65104610545bd4beb90d621925f4cacd14ae20844138b7b16ca1074282806697cf2b3454a8a570e8a1d0c344868b003e050c09e8b65104e2f965be8be38f621ebc0474be191862f7e02c8bdd913222da449c89300212f6e344850d0e892f66344868b003d2f5e00880591126282c45a4bd59416224a5e9c36f17a327f45e7ca1f12712f2e5e588c0979b25ec5e5ca0b13152f263b7876d00cd2f1e28586350ba12f16194840f07e52f0e21b88529783088c1128bbf802201ec44b8a0d11852ef644c8bbb918601ea5dcc831176f229c50a4bb5895612a439e4bb381ee16825d8c6e910252ebe11b86da975b1bd44094bab81b2164a5d4c4c50b252e9e0fc8360974b037c2c94ba3964a1ba45934ba1973e2e0c5c586e117212e7e5cf8b7f0dd22e025cfc6e30dea2e225cec02d016e05940a2807d00cd) (q (ReplayFast.packedGroup 6 0x320e64183709abb0ecc55e4d5b878620626accc130d2d355e11e86dc9aab027404c86df0dfa0a1455a4d5386460dc25dbcbb7139135462b987c49a9f15cc3e74d4d886210dc24784151581352e2ec85949a9312ec34a4d47843e1b1a6a2c32b065a007a44bca0d112d2f865f0807a9a870c6c1b84d3d813a026c1c88d3c9a8303241a44d3f8c1a174a5dec8b500b12ee65dc8a00916f112c2474895977a22da449c895112534f655e8d3b88a2124269cc07b0f2223244d789e29a6f282c4bd4d35839e0dec1b04c91910a34d46368777192134d642188410c123332699c821106a283c4568a1d178534c61fd849299ef15fc67b4d2f817a03fa636c42918d934b63d1823b0dad34ae1d783809a4f349c301877b107d349e64d8d269a5306e430286649a4f20fc420860518d9349660c850e9a47218443284551835347e3828b5e994f13746534d1d9a3a1dec3be8d1e9a431b7c0178031149e1bcc37f8a5f14b619ec3594d1f97ea019c21488429a3b20fc420842717e9063e0c7819b091d2fd62fd8bf49a37114443249cb884a0d7a497c9cb125d345e3128660922b1e5c36a48a9922a22a4689ca05102531de0dd8c76926f037c08d48ab926e22ac4094cd1861e0a124bcc9ef12f1329e3d086d49903085436e4c4b858e019a519c66d042a1b5a000ca65186a28e40008c2e86db0f1440d400194ca312c532836d000225d61c5881a80030db45328001071603940148027004a008c1d086df111a220443a888b14aa29a45368a61146629146588a49063a10041a6892f114a25d45268573186e13d2519c38d190228f246cc0ed10610e861c5881c81db3174507400194ca0db41c58a41103a30d40008a2b146603b41d088d91416250a519c88b14c221d4536838b186a28e40728a33145a00846408d1286db29941b68c35187f28e4617c3cb1035272e509891086db29941b6888d14a90db60728a650b3e18346538c2f1482207436f8027004a008c4e5831b069624b44978875111622b44528a6d14c2320450e8911147a21541b6826293970394532859f186a16842b084cb0dbe00a401180011456291407688d9112a265c2d98c3f125e24cc45288a912ea272c27a8d1719a130fe0138025069630f418c8a49187e0e0a68aca1f1389329e61a83cb147130be61a8a39078a207440d80e5146628b40108d15148a329c6178479023e09bc0254d15986a28e41e2881b1116298443a8a6d103a320461a8a39078a03945198a2d0042344e06f8d1499031b7c38c87131a26296452e836d0cde1e0c6408c4e9a33309c4e24d178dbe1c3c38a8d119a22297268ac04b0239344e36f87190e26296452e8c4f0f06272c42988a9144934466278a589a1f01ec220895d918e27844ae4d0d840e1c5c3584953941a254a685c67d101934263af86b099af150c66b4d07877632ca682c3bb18ed22ae4558a08935b282c4d64d0386121222680c329081e0d72465c3bb062a1222451c07b1146232a67fc40107b533f6405873e999f129c26f4c6386360d2a20dc41b108d30d661a80e518c530d661a8cce998f1dcc0334cb9884a210a48bc8ab122d32be3af87f4986b04146638cd5148230e4522831b19720db46578911114a24bc61a4cb981ca04146638cd514820c6c65c4cc7998e293267dc78d10a1244e501891299f333cc41a4c63949a16a46318a54989f00a40138c4e99ef1dcc3fd4ccd8eee333267ac45118f933ce5db893099e31e0c677c66f0d8533b633786c699d719bc3c186e10d8932c62228cb099d308dc36b4ce7938e2442672c6390f662182671c85118ba26ca670c53f09f9337e179808e99bb1c5440b4cdb8e1e205a66cc3ad1035335e2a28850995f009c0118a4d0b522954644881b0dbe0f246574cd5877e206a669ca13125d33462b98a609983187c2cf4c35804e009461a881a997332e46608a6c997332e4667ca650b5a293265cc027004a167c306881b077e32e452049c79426271a666c77900cd332e5e7890e99930f2440e48e193762382630cbb10f063182663c5a90b5a29544468a64998329342d48cc0998b2ec4661c8a71401238e50588e2998331ec52a4cbf90aa153c4294cbd86520fca461c07b0262230c472ca0d11c932ee3a586e1184932e61a58cb5996a24b265bc85105c6110265ac8ad143a2152659c315092132c61978382995f098c51e4cad8f5e2182655ca0513aa1b12654c4c700cd329e19383ad070532964548914994720244968a1f13e13286317850b0bad327e30f85d2993b13042c74c9b8efa019a64cc3c91031325e4728a0d11b53256306885099271e7c4314c918c0e20fa647c835191b27fc645ca13142132264468816990f18a42cf4c858c1a2152641cbcf125932064e386c5114a274263fc61110a931f619383a7070531ee313859e989b313448a4c798c66169263bc315092531d63c086d698e714342eb4c718bda174a637c8ab126d31b6213806698d727fc509892f069531a6440881a989721d44408c4a98cf0f0c40e4c6597e224ca631c59f0c4e187c536882714a131864298c5f93fa317650f8a1c98b7309c4fe4c598f9a315e5008a0313d5315631885a4913f227c0984c538bba20d2628c4d10d85313e3378698989b27bc5024c4b94da20845344c49945a0084623c3330662007a484c9fb121131161d988189887) (ReplayFast.packedGroup 6 0x182c5648ae11046229404f809b0cd2027403f8a37010217644258deb15ba36fc56a8def1bda2ae46b5881313fe28045098a031422288c41888350e920fec4478ad90f6e1e0c42984310cfa1cf4244850f003612a425685930b3a044c0714ded8bb222946f64def8dde2b126f6cdbf15ba166c6f784a70b262b1406f8dec9bdf29dc04084de9b7f2b7404f809b0cd22b842cd859f09b62b146df8def157136fe2cd84db013e026c3348df1142a280c5008d6b1b7e37ce4478ad89ad736446b58abc9be328dc53b8c1f15822fb46854def95ba28dc53b8def1be203ec193801f047a08041c0846d06b937c604d80991b9e04846f64def877a37b62d68ab09bd7027c04d888d0cd137a61978d0a9bcf317c4094de3958a2fec6f185ff1599379626d859a9bc7169c56e4dd78b4e2b325fdcdd717f5377e51287cd1bb327bc4f64bfb80fe017451b808100be1d9c33e873f0e7a143c00e84a9054237045fd4dd7914a01fc02e8a3714ee020402f8dd70cfa377456e87671bbe1edc38586af0d623764262850f101a1d146f0cbed0541377e43588411036119c4324ddd8bfe368a6edc32d10193766040805f003a074428787449baf229404f809b1bae2b746d188830cd1375e3b8809f013a21f438a87fa9bab19ec103870d0d65247e04e809b077e247a462c8c500f525ee38486ae916b016445a8a0b12f613f26e9c7a910c137463c087f6937326ec4dc4dcf80fa29dc06f80d901fd373633e8dc1865220326dfcdc1102536c64ff8bb09b4f0a7c1fc4d9d813602641e28d309b2f1d243584cc59562037c1de8120983f20942008834915b027c04e88ac97ab087c1b94a1d8e921e643fb48ad8f321fe2453c01117aa23b2452cc1f114e229440d8adc914b307c6628abd1b2e369c5708ae50c1a17646c888a4914f307c6628abd1b2e369c5708ae50c1a17641c58d9d15ba229641088a515b22ee44538ad0914b208404f809d1b621b7c40989fd13fe22b44528a1d1422214441887810e921fda6d8c821013e02746df4bb9975a1d2c5dc48a79042027c04e809b14ee28dc6e688ad143a214442a8781086210dc560848f07f6103c41a8ab91422285418d88a5114e27fc498881306921b7c06187f90b262b642628bed1b613736410809f013a27f4507881310621b7c3a487fb15b237063808ac49b3b2af441088170dbe36742d084cb1b822b4438a870b0e322b6456a8ab50f06087c6e4c8511af21b226e0c82113a637041df8ab893a71b7c50e8a23115a229c50789d310621d2c56c871b0e1e2ad456a8d478cde351a6cec81707162af441080e51b920f2c6ce4dcb984e283a6e4c6df0e2a1c2c38c8ad915aa2ad43c1821f10a2288c453893d13a60dcc40286c49b8f01f453b8113016a03fa6e0c31b0716208404e809b10aa10c424783c907f62ad441a81ed143631bc1a34c1f998a365c6d3860d0bb2020403e86530c7a17242e58dc1183e2b726e2c7c51b6728746b3ca1f13cd307e55e8ae515c220844458ad91b6620541e483bf08e611fc55c8c1f143a22b45078835106210043a4874b15822b441f9867d1ace1ac260fcabd00fe29dc42888550f021e0c21b8ad515821a0c36b8c1f048136ce56c8ae515c2208440e8dc51062283c4568a1d10aa36cc2188437178a2b026e2cad9010201fc3a4874b15a21c2c33e8dc38f6e1cf26e0c6531b4536ee21883fb0911364604d809907160e441cb8ab9156234c606f8120998b365c5728da715c218342ec8cc5071636ec6984d8981da20d2662cd89198a2b646cb8da715c2364456e8ae5104218342ec809f013a204c36f8dbb1b7f1fec3fc87490f0236f641880ed10a136ee6c88add0ca62b346ba8da09b13331456c8d971b4e2b8457288210c1a176404f809d0136020403e89fd13fe22b44528a1d1422214442a883510621e0421883fb0e921fdc329863d0912172c1d38ab9080236245604db79772204a662cd971b4e2b846c88add15ca208430685d914ee28dc6db86531a620e2c6dd8327065e0cc4199837915722b0400f85a10802136c41a8ad5198a28526ddc38b10420ebc55a8703102627f44568a1d1b622142698c821013a026c6988a0f115a287442a8431092136e638088129a63027404d8d31106936de6c88add1b47368c5664d919b562ac41d9881b0ca636445664db5888a2b026d9cae11042027404d805d00b6214442a87810f0610c456a84890d061d1c21783e3101936c63c18c0115a936be64589b49b5b0ecc40e4dab813602646d4c0f70772047a6d3c08100fa17d42ff863c9b2f016c02f86270c62182c5668d971b4b2b746d1c5a7158934ee04e809b10de34ea6d0c5ab1561367e3458c1e9b3b01f453b805f146e03fc00d80b50992164a61bc0e5186d366e19783f09b3310c44314d5f8996357a6cbc86b1036189c5668ac50796363a6cac0c317d5364e42087490d3536462d48ac49b1f16a45584d8d81b20d8a68ac1ed184924e668a89389b171cdc1fc4d89865e0fca6c3c24d0f8d36163418ad49b071d2434a4d81843e1b126bfc36f1afb288c6bdca03127935e65118d779406274a6bac09b013235ce07b83b1023d35ae04d809907160e746b54d718f021cf26b7c6830e7935b63b088409ad72ac46b4c0f7023d359e02e8a3703a6082a6b2c3271ac719ec4064d6187f620d26afc7810d85))) (q (q (ReplayFast.packedGroup 6 0x34a64438d289a7b0e2c69e40eb806e03aa181c095060530763418c1c860b025418241ab812606aa065c02501952f0e4148bc28603025418041f5804e07d20f8c02703e107ce01381f281df00dc0774229807208a2113c039044d08ae01c822a89ab00ec26a44bd805212f225fc029097d15d604b8574808f008c02340cd804a03322bbc0970aed3a9e41088529c9f0aec7274ea5877e340271dc3bb1c752f663848bd8999f010c6674d2f807e34ba26fc04309bd012e01e804a8b0b027c2c24581813e16022c1c09f0b05038e01680e2862f027418b4049807a01220dec09b0379306e0218c1a81ff00fc07f42478082091a120c0410481084e0178212848b0104122424980820922121c0410485132601884c8842300bc108420d805e0832107c02f041d082e017820a9c6b026c71a4ea3865e388a750c50b0e893a7e4458e329d3b137436e4e9b9b66214a74cc1b709253a5e2b285570ff13a563f985590ff5138627087c49d27142c34187ab0e793a46389881c9d1f08141424e8d8e5a1ac2745c7330ba924c650189309d1308143584e8782c61232742c6df10393a0e0cc83f29d0315fc3334e7f8ec61d940334e7597922102611c29707e1225641087890f16308c73888951ce92306460807a984720847388e79184539f6280873c9cf7189c4324e798bce39de20488349ceb20cc4188409080e179402c4e7385c60b841b74e71887e39be30b8854984722546114e6d819210241a44e6b840a0a5c1664e6982ba0d2245ec059135e22f2733ccc3102527b63f985330ff126de4f689ef136d38b671687c49ccb03941b94e638e322072730c4a10d85397e0dc848e9cbb20844194897912e004272dc6c901ca396626585a297bb0c0402c8bdd124933f667e83f092d327ec4b44e5785aa0b4c1b74e55853a0fc2729c0c30691259e50689669ca31ea44314e4f83a208422a2c5450f9d39360ec81d707e1392e3a48e498cfa1ac2723c4cb0da9391641185dd1061390e15d83f09c831ea44344e3f844619dc362495d8f0a1e1c03d895d08852f2e2bb8bcb00f538f614f83f09c77081c6804e3987222eb271bc63110d138d60c68163037938ce38d88189acf1d2c41949cf9ace273a718c509096138be3e38e2d906638ae64589e89c530fe41f8816717dd389e3a4873e998f1dd46634e258d2e1a6c33884bc9c4708dc1c04e21864610dc1ed4e1f847a0e2270ec5f51086174c2e882cb02ce30640334e1b8336067c2cf4dc59b8a2f0a70ccc0f068d30463048c109c2f180c30280669c2b11fc23683809c271b8c4098c5b0d8d384622780f307052ffe4388bfe93e727cc4044e0f83f61ac266fc04119bd38363d3845d10c5382e01680310b25382618e831b165d381e2318e038c7621926fec1ed1bfa34526ffcaa5011d339e67382629183282c4604dfd98ca0d1a68cc6c31a321a526f1c02d006216526f0c44b10d1277650589dc9b0b0c741a34d45904220c2657c6e10d29323651b8a771a892f6604f809d0f2e32ba4e9c3ef101927265db86969283280c4e443e58b3a17d41f2493d9bfe28921f2cc8d157a2b847018add114a017402d85d90b3e03944e98ab912820f94560842f183e2854501893d17b22b946c2843110ea21926c2c31b06e20e2c5f6c87510352f665608c1f142a280c49e8abd0636027404d807f00fa212c21b846506e20e2c24443e58b3a22942cf859b013a026c51b8a7717da12b425385d70b260f941f58dc7091125062ec859d1c062b745708c8d114a167c4e98a3714ee25040788bd89423222c66d4941957a2ae418d859f01ca01fc03e805d146e29dc55880ff071e02ec6f18ae5104236141b8893b1282284c4b18a111452307c418883510a62b043a483fb0f0237f46f04de38b3e02ec6f149d38b3a380c56e88a50b3e323403e8a770bb236746e780ff1a5e164c05d89d315ca378e40685d70e6a21d443049d38b3e02ec55e89d31b0b10c421b8d851581274e2cd8abd13a636ae4458cd49b0b0fe4406873b0bad274e57088210996361442983bf104220741b089d30d562b426c2cad90f06361456a84db1bc532367018add114a016c51b8a770b3e166c6d580fb191a038c2c984a7188e2f62702c8210e9633c46e5883092ef280c4bb4c8d946e29dc6464e038b3a17b46d14e0192c625026f0c80d0e7a1cfc28681dd1bc137fe4ea86c29bfb175c39d83f69bf71cec1fc4d858f0636126fcc0bf0289311e51b8a77188d37de193880c9beb0cbc4064df38f021cfa6f1ca3714ee35144064ddd878e1222646c32717b32f64406459d8b3a2b746ee8c8c9abb07b41a5491f98be21422cecc8d0bfe2b342ce88a51bc6247c57288610f3221843d4881710362b1439083cd1b1d247e64685ff159a378c452891e9a9b027404d84311a9a3574248491f95921844413891f1572206c1c583b3157a0c6c6a688551446280c49e83711be303942cf4d4d813a026c6a64def9b562ac26f1c881191b229404f809b00b6017c30586691bc632346c88abd1aea2ac42d68ac49bdb027c04e87491bd71e5c3fa4c8d914a027c04d805b00be182c3348c8d1bc7223456e4dbf84621b5a646c8a500b6017c305859d15a22b842ec809f013619a45648823177237ca2cec8a5013e026c02d805f1bc6182c334859d10f62b92500cc8d102516766f1805b00be) (ReplayFast.packedGroup 6 0x13142af8d248a27261c2df85c10cea144c29f812911693db640d838b102e16442c780c30d4e0d241fd88489eab3d544284f6b9dbe311458c4f699dbe10dc1c6821f1ecf35f478d4f658e2a1ac27b1c43717cd3d863858b5a9ebf0f2c40f4f5d871a2f9a7adc43706e13d6651088509eaf293c5628f389eab297c3c18ad914c63ce27a9c0dd0b2d3d4626284b09e9f19ec3574f4d8aaa160252dca5b1e972b4479c4f49887610e45f04f4790160e0a7a2ca6715ba3ce27a1c3b910353d060968bd69e7f235445c4f3d94de2b9479c4a47886e291a79dc0ab0b8d291e5238abd1e71297e52f8ad51e733cc430486071e6f2f2463688409e6b0c744c94f239e4604ba799c82910562dc2798c83f108610a45e44f2f91ba2312796c33104853cae76f899314413ca60d588a111e13c9e33789929e4b23bc0d54f218ce23c82791c8e517753c863398bbe9e3f3c7c1ca839b16313c7e580839116053c76414882716893c6e191836e9e330a443a14f178b26129c2d04f1596f217745b64f138c7218ec00b4f119dce12bc2d04f0f853e38a2786c5710ada2f82785c0e108460d7a784cf0916060e7c5754f09872e0e545734f079616169c5834f05873e01141334f0396623b7c5a14f0196fa17745b84eff970e1bf458b4efd832606f277dccc700ce3be626386b49def0bc417a81de9deb08ec36e4ef3967a2d3c76f8b989de30a7c73f873e9ddf39fc39e4eed811a1574775c74714060a82774c5610aba12c2773c043007e1682772caed1dbe2baa771c19902893b865078c5d1db23b7476f8b3515d616a45984edf886e215276ecb471db72d0c2d48aec9db32bfc5be8ed78b522d8a6a3cb87162e2e3c6a38b409dab159431e8089033a1edc36685a09da71a2c768c32b10193b3e3ec87e30e793b36412882116a53b2e344880c9d8f3b1c764cec90b4e16b45794ec996ae16ac5774ec796f22bec2d48b5e9d8b1a1436a4ec38df21c0c5c14ec186be0d94195820c9d7f02640254ebd8b26164429a860b02de3aee02581209d7319f4262850d0b2a1cf450185d50ed22e7275bcb13169e2ca454e8b829bfb2a846fe874b1d6b2dcc2ee8b669d672cdc53a8b189d6300740ee850f0e8d349e344868b003d27e667889f91a4e20c2757ceab0c16163a756c031098a2a62755c59302e6163a51ac8a50be628d2727c0fb070537f65508d279066100459085dd163d33c6411882516892ab618b82c515530ae439f4aa5895213045454aa1904a307c418874b16452a7620088250e9629d4679883295330ce401f8041070d2a562ea8a8b00c60512547c04300821b72545c73d14061dfa543cb3d1382075c1c04a838e7e29fe35a89fb83a227ea53dc703102529de33e873f0d6207744fd4a7583da30a2525c77f147714dc29c8596946f164c2c88535146b17242fb8a0300cd28b61b0835f058e083250fc50d0a0a1724509c4c90b1d27e64fc8b45104620c2506cb3106620ccc4de4a0b8a1a12c2501c73d057e1d1a4fdc2bb041527e65a385dd168927de0f58c24936f193c4db87ce93eb1b9c6fe49f3910e349a4f8c6e119e1007e531801e93df291c4f949e194d627c24e1ca5713dd270653389e0937f29bc4e149bd949e27024ddca43137d26be51d89bc934f297c4dd49a394b626ba4cfca3f134d267652589a292c328dc4cf403d946a2672015c02b007900ce5178032804300844b0408f805e393a025c02b009501260158048808f024401a8046802f005c0474015802a023a009c013011d007e550801e93e72a1c00f49f19552007a4f7ca95003d2786552801e93872ab400f49c1951e007a4dfca83003d26f653d801e93772a7400f49af9532007a4d3ca7f003d268e545801e933f29dc00f499d94ea007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e92c328b400f4087810e007a01fc03f003d01664b0805880232584008492b92c224aa486c961121901ee4d7807a91e726bc47948b3935e22ca47dc9e111f522ee4f088ba91432784450489d93c2227247ac9fb11e9226e4fd889a920327ec48048dd93f6237246ac9fb11a922c64fd88b08cf3283433c4995941a269a4beca0d12f9246e506891a91ff283447f48d3941a234a47bca0b11ed256650589589233282c48c4905941624124c3ca03130d129650184a4919f280c4674993942627ca0e6ca13039902ce50980b29323284c4cf494b9426252a4c2ca1f130923ae50f88ea9193287c4644963943e2672466c963119905864b1816092a3258c4a848d193762342463c9bb118d26264dd89a28aa327bc2a8452593de1492404c9f91011261e4fa8808930b27c4404498393ee202233cc9bd0cf125964e1867891f726fc33c48f9938219e22c5c9950b1523de4c8858a91eb264c2c5455193121542475c9870aa114964c1852491a3261429244a592ca12920e6c8f70399233e47c81cc919b23ec0e648c991ea07320b0c8eb02c102ce46680b2918f234405948bf919e02ca03dc8c900f522ee463807a80b322fc02c48b991720162450c8bb00b100464508010913b2274008489b91360042702c6e11c0925763c1895c9a3319bc68c4bc180722f02691c0431a45384e3378e129a6b0cc469a4c998e32326270fc3311c3d38461d88e109a2b1b9c68a4d2d8d0e34b2754c7031a3d)) (q (ReplayFast.packedGroup 6 0x3c9630a889891672cf475f8ec7076203dc08e45698b4e2a342008a15126236140f1831d06923dc461d8a191372283c62e8949087210ec2b485e5116515a62d58439087615a45ef88ef177606ac30a8cd70c9d15a62d5843908760c742008ec9194615a43278fb31e493b2621c843b063a100430a8ca39f662eea12ec31d0802307c2ec8c491e6e0972624cadb12cb169c56148b39fea22ca12ec25d121b040476348f9929a307c2f28e79087210ec18e84011b0a3dc47fa81e3116722f47f883dc84bb09747648afa8d1f078c5eb425d983e176421b843108020f44347825d15462a147d383b101ee2a5c1c1833106663ab42c7468f94ca29147d383b101ee29641c18c4909e713142c7425d9446253460f85e5080220cc73c8439087616d418e84f30c82214412e83dd05562f7c45e8bbb124227643c482890eb2072c6518a7484bb214421c843708760c742008ff5126624b465289850d1e07a43ab82b11fee04c4005800d1ff233ec47c896511662434115825c9ff301ec46288f911621afc12e4ff791ce23a44588909117633ec12e81c904551a3e5ef88bd1142241c4928bbb13b223a467d878902620c0c3ac800b03da1a3c115825e9feb0c747b8834911420294474813089e7288c4a68c1f0bca10044198e7908720c7432084f307ba0aac45e88a112420a2447ac00b001e162a279c439086e10ec058813111ce23a4458890911ea22ec450800f19f607a47b882b1045624cc652825d84be097427980469b2f0c74200878b0f1e0b745bb8b7507b21a0c387894d12a224c450d8d8514ea20cc0f08d9716e53fce1cc8f9c9fe324841444c419ee20aac620892c9fdf30bc7f6cc3915d5297e14483dc86f70f441bd8a5f157230645954feb964e1e0c5924fe9908621043be8bf49fcf0aac1ee4fe58ce619c444b4a5f86f60f4452f8b7b159a30627ecc67d1fb126c645189b10c393f8e41487150e162e4c5c68f678f06087c7b388529fc3075c1504fdf925a334c62e88550c1a167c7ed8fdd81ee2cfa7edc93b14420dc452d88549fb31d9c3584fd7930a271434b4fd586620ccc4df4fd39fa208f42d2862f1f713f4611e84dd1f713f3e048809504cd3f36143873e9f970b5c170825e9e5f0dc47398f2f01d53f2625986b49f8f0fec4214def9bde2af27e2c099013604845584fc38d061cfa7e0c3cb07662baa7dfc67d0d6909663e282590f953ef63e387c505fa3c327a2c68b052a1cfa52fc37b07a2297c4148ae518322e6a52fc37b14be3d147bf4fbb8326123a7dcc017002601027dbc349029e0f6a7dac04504c93dde35986af039e3dda7d9c8e512360a241ee8fb1814a04c27d7c21504bd3e7e33d875f1f3d3eb633e876b0d693eae6638fa98cf63e7e38486b09e9706ac3274f459f3e3d2c1cd8f449e973e7c2fa884307f620fc7a28fa70ece17d46f18f4a9f4f07b437e88ab1b093e960b885909f4707b434d4fa19e6e288a7cfc5f51bc62ad479c4f3792623b8e1a48cb58186164252fc37b196a297a70ecb930f062e322f5c059135617aa6a6c5a916c132d61e88cb515ca306269fc2dd118517e679885f90bf63cda65ac31d07a217d4421883f0596306402f8591196a2e7469f4c198bea210c41f82cb1bc638746a6817100ce30642ea80b71dc535362fa8590996b0b2c1fd8de30b22163c40d80c302e214dc1c580670692353465a4f9d985e2bca7cdc70b0e2a3e665ba878316ed3e5e3b386b49f270e6c7b8c31d1ee13e46199880c9f1f1e0c5e14f3d98ca0d2a6f8c5a10b3e136c26b863d0112090a6c9c817103630e41e58af515d61c2c7b48af6914f229c0d54bfb81ee046a1bdc37b16f62b3452b8f3894b718346f8437b86f6290c55c8f3916550f4e2c4889a86f73cf45fd8f331f220dec52d8f9303da0e6c18e86fd102627fc669834713fa317442a83d31b262dbc669834b018626442c88f830bb2200c2e04d9383da0e6c669834707f61bf4669834b0186271c2c984b31b253e363ad805913b50dee1bd8a5b94b62e121bdcf9306f61b7c37c8f8f102e3e327c9c61114a62b2479c8b6e86f73ccc7c9837b172e297e6178b61148f16a457e437b9e8a3ccc52f81ed063a205c66d881b06f6288442a8c39148d0dee1c58cd31f060d2c33680c30b22164c30384c9003a129c78b859b033a3b5431e86dd011a0dec1204f939ed23e4c5cb8f9598722cfa7c9cf450cde07b418e881b07163e0c51088550766291a7c8cb15156a28fc79c4f8f902e2e5a7c6ce0b15ba32445c84f8b95a62a6c5f04f8983da3e0a7c3c70716b13e162d48afe9e7b3cf45cd4f83938e334c34c8d9506953e0607b859e9edf161c4c94f57843a08645df4bfb97f62dec52b8f6e923f247c4094bfb97f63d5c7bfcf7b172d3df6409870716c13dee2d38b609ef31acc3578f778592082a7abcf570b4e3d127bac3b11ee703dc1c14f7187fa07a41a34f6d84ce09940e0822a97f73ccc40b881b0e162fec5b78b7b16562c545cd8b8d0c223da41d98b3e97f7382c5fd8f6d15ca22d27b6cf6d0c223dbe56688b49edb2b2445ac767116a304441f4bfb9c162fec55c8f389eab16242c3812b177d2fee7058bfb15ca3dbc40b858f0d4e20fa5fdc31d102e1c2c38a8e0b1e663d5451189311eda2fec7b7c8b5182134961d98b30916b1df433e8841058e0af435a873f0e8a) (ReplayFast.packedGroup 6 0xf6c42a85b9183d40166cb88fb063a10041e88ecd069229d40618b73204e283c62e88531f36205a47dcb65063a10041e88ecd16f223ec60f902b125a2524802503793fe27f44a5900598ba0f6c2dc88549b2f0f447668437166a30e44d2cb79134a2de447d84011ee22de47d38b65087210ec5658a5515260f444fc8c1f0a46178c5ef88bd1776276430c87590e061e2448f4c839296365a083c02307a20dec76681071f6e40bc5288a91158e3c945b68c83125a31bc62e8a1b200a2152641d02f158e2a445288fb7063a10041e88d851ee2078c6178af1200e21545108c8b129627e460f83db07b2148c6414f258b4e2d52083c437206e041c6378a1b183e177481c4107a06e10e421b843b063a100461d8d851ee20d240f1903b0bba184460f8a15141e28644b18c5d137240f480480c50b52041c546864f012e335c7868bbb1e4a225c2c38512a07b29d46c9503b886e40e661c8b32a06f10dc218831d080220b41e885690bba184460f8a15141e24c462e834914ea030c781890d167a40d657d83b10b22164c29a860b1d7e05bc0904f038b4e2f2e5ac8593098a3b1c7818a0d1ee915a621c843b063a10045488ac716da40d450a8a0f143224c4661894918ba26e46c28f710692204c0f185690e0601542f38155029e2f2c1ee5035886e2ccc5298431183e17642d58af120670ec445950318dbe1ac2817c5dd0c22307c0768854a05b13f44c0805914e200420c0c181015604c2815c401063a40a61a480c3204f307c812c5d90b21008e0118ed796fa40745cc8c2f1dae2bfa811c66f0dce1a62810c1831fe940762d38b629f3b0c747714d97814a0f7469fc2db0511008e2da83d106f63b340118b0b1a7e3e74461cacb14aa2a4c18e8401203a2de46208a15141e24c44a48c5d06920f6c4298855197e053c0528d97030a230a80fc3491262253280ecacb14aa0c74200889f1882283c4a48c5d07b6061442a4c41863a100460f88330bb2148c6208f371356253480bc15307b534fe69f8f9d87360e647ce8b789a7f10dc59a843b113e30e45bc49ab8bd222844d4492f83d23dc4158892f04cd227e44f88fb942a330c47d489f88023e9c5658a55063a307c41985d91e6e253444f815d069226966378a0911f7204c3838b56913f148c18e84010bd226944d589a911c601647b882ab125a31bc1ee8a090262204c005800d01621bc447d8984804716d41bd83d11d9a008c44f8d3f0716405c42a8a211916307c2ec901320370e2c51f8ab51e3e0e745738f81116618cc317844d002e004c80cc015133d405e1c5900d2027206c589500d9e3e0e7433c8ae69a7f28f4559831d08023edc69f8855144628844988c8b129636141a48c1f07b60f6415381c3014a179445e88a1124223a480681309a7f3edc53e8ab3063a100430b8615201628545078931129231741a483db07b2214c0528d3e913f0f44766889f07160e341cd8399202621545108c8b183e176440d8dff967a2bec56e8a671f0222cc319862f089a37fa80ac0151381404e40d900f967a19e457d489f8b6a0c742008fb7113e3e8618e8401183e17648058fa110a9320e45e900e8003000461d8c831489404630b84011066310460f85e51f6e0c7480288a1000a00dc54288e906e204c449d894b07b53ede18e84011f6d403e7fa8921201931262da831d0802312444fca15141e24c44a48c5d1b0a3dc41a483db07b2214c42a81e3014a0b7430b889e989316d418e8401183e20cc2f28c411892402c42a8a23144224c44a58c3b1b0a0f6c1ec8bbd03c63fd448c900d80ea0a22805c641183d3ede73c8a15141e24c44a48fb6a01339e46798e6ca00f185430b831d0802401450a8a0f1262252462e834907b60f6442980c51a7d401630a8617063a100460f88330bca31045ef88bd17762764802885314462884498894b1fea0f6a802c31d08020b743c583d90eb225344988a7498830c746204f3f9e7e032a011c4370046400e5818f0718722c4a7f8c1c3054e0a22011c3d106f63b34011838b10363fc2800c0c306993ffe28284c89ffb2edc4194ffb8e2a31127f8c37b07a23b34011839907360e2c21b8431167a2bec33c8ff1141e31744288ff99ff22cf453388b2994722ec65188d70016032a7fcc78114ce3e047fbc0f70706202c51a4ff1886e2cf457d8a670862307c7f7c5d9116530fe65a834c926b07a41a648b381ee0e0c2d0838706620ccc2c784a7008119e63068f80804710dc12e802318722aea011c25d087210ec2da831d0802008c4988d851ee20d240f180c30cf239b42d481070b22176460f8a0f1432252462e89b9151a3b243278cd7194519e621b8fee804716d44a68a15144622cc60f8933125a24d42ec86410c9a32944708c3f004619e401b8035196a0432011c025004630d4086467990a210dc33c4c3f987e10dc35d88510cf316d433c8cfb0f123c9661c8b3b19b62ce247cc1e305111afe28285808cf310e421d88bb177623a433c46bb985e29e233ccc1f0bca10044198e7908760c745ef81e905561d5c15883dd026202c4005800d130a19e435d86bf04bd22ce50a831d187623e212ecc4908020c7412e8a1512620d240618d8503c63dc450c89b9141e31744a48cc3087210dc21d85b51166204c2d385690e0601542f38155029e0f745468bcb8b4e3c943278cd71795)))) (q (q (ReplayFast.packedGroup 6 0x41d475f8b5f0ae641cc59e843706de0dc4072859f0b42132c2b084db0c7a064c08c80c301a60d2c4e081e103da0934127868717061f3c27a87491f9141ce1d880f720e6365a83aca6716260e2c1c68b3d01ee365c75f907388f2047a478c5df11e141465ef8bbd1776224c3c484fb0aa135760618d5c946f3dec51b8f069efb1c045834a3786f6288c6618a3700453bce1bd8a2319863bcc58a8b9707363df2779c37b144625dc6bd8931063a008c2fa8ef3162622145c89051167a10dc1c6837106de03945af85730e0a16842c8858f0996030c25984f5049e0d2a828c02306f63bcc486905115f517ae29185ea9de73bcc78350518bea1644069858f1bc603dc2d084a720d2010a779ca23198628de1cd88130b4e1c0c828437b863a0dec5bd8b0b16f20e6c51b860d121a2bcc7c08b352086167c5ab80e50e0e0dc45e8cbd1102530562e990590b21295e1988c14946f2b3452b882900460f4476f885510a22cd4218888516ee1e0c5ba890d20e62bca478c1290b81145e2e085170b8d0dee414802307a20dec42a8851086223c45cb8a6715ba3bcc4428b910f062e2c51b8afb20e70ec4837cc791b2d416e18e8cd313220d34065800d025a40ce27e85c6946f0f444148ef310a2008c4428b910f062e2c3418add14ce1e040808a37101a0ccc198905b151d28de3418a37101a0ccc1989033151d28de34185f5101a0ccc1988a8f0a1a175482c8a3691e320a41bd8edf004623c44488b3f0b562bf41d88f8115fa20a476f8b3f14d6215421883d11b2e2bf44148edf167e2b8453588510f02215421880f720d722cc1c185f70b92202c77748f190520dec428885508623b7c01183d111e22c0c4428b110f062c3c2d58ae7076228fc6cb8a3f156a31e2830c1990ba9416e26d85a506fa1b72819ceed09b618f45e5c19d0b4123c6414837b10aa10c44288edf07a20e6c2d5906b0e061e2440989ff140e334c4dc8c3d1f26416c83885a71c162f2c1ff88f1155e41bc55d48f1887210ec2189005117623c48308f4b16662bc42ec903297970e6c414885508623b7c18e83d11f4e0d240618bca9e973c347a55071945e29e48378a84a0b70e6c381881313fe334c18e85f51bc6169c2c7859101860d241a583fb03da211c5ac853720b541ae8358022a0df0ec46cb506d835622ec478506b8b4e4142834c33120cf1a2c4065065847e1b72831caaf1f022aea830cf0d17be06ac2ed864ea0bf29e47c08a84a0bb08e41c0505b958a31b47e6505982ca02dc071437b8c1a18441bd8b9716da299c56e85f50ba2174c282850d18da211c7e68bc9099205942ca50578c222db4306900f071a412c82accd31fb5413e306861116da17d42e98437201e2cf4080859f209e16427f3c31d07fa0bfc7b88933125a37644a48fe70f8d414e0f68b8486f716ac1bd5051910a2d72827c0fb02ca038a1bdc5a706f62d82826c437173b1bc410f881317a23c6a1bdc5a70c22008c783860d10520e6c82688130e060dec5aa831d07a217d48258de30ba617442c78591125a048c294816512920f6c5ce83fb00ba211c6668b5ca09b183418e83d113fe334c5aa904b8bea378c2c885d30186059405b8145069201f41fd8bc9108d0dee21b888506f53dae18e8f6a91f323e41ee437b86f6411e7c08b3aa08710dc7e9cf8116693f363b388469ed70ffc7344d41863a0ffc6a04f5b940a27543644c7981ee0e0c1c38e1f066608fc54c8fd309b631e235fcfcd07b90dee57e888515f1008e1e8837b1d9a008c5968b0116421afc58f85dd20823dac5118a211af63d6a7b5cb21163e18447b546bf80460dec1e88ecd165a2adc5208b21160216d482186bf144628846bd8c8b12963d6c2f285e718722c641918437208a2ef44718919208e0e4c1b88f1b0302085c10d904985120f7a823cc2f15d14116201883305560f62802c43b08722eea7adcc8b102e206c1c583b3163210dc78d821f164a336c3858aa1164d1afe011837b07a23b34596904316421afc3208f6a8d7f1afc50a8d7b1eb63dae76f904493ef1d5c4fb4f5b8c1a167c40d80e507160ecc58c8df186463d6a35fcab71502290441a88310806101435f8edf10aa21447b58b19087610e48028df115422f7c5938bbb0e1e33ec59246bf8d7e2f0c822cc391631410e0119041965240fe59085a7163940f6378821f17a72f4c4094f21942a283c4b185c10b7e04b41eb85491e42261a35fc8351062100c20286bea07719e442a50138a4e1602802cc450e2a1c2c7f550039f022c641918fda9ff72ae40098017002a26ea35fcb210c2a185c3a48ab7150229043c086bf17762f7c3aa875116462c9c38a867d1daf29dc40646bf8f021e3c3c58b25164e1a0c38786be9be31d543a88b231ff62c9a35fc73d0fe2329c35f402380463b5a083c4f90b7d008e01183d106f63b34083838b1be22c2c584902f086210dc5819013147e0e2c1ce8d9715cd37c6083802306f60e341cd83991be2400c80250399916307a801c3d11d9a40bc8018b6ca00b2cd45bc8f4315e537c6083838b103637c2801cb331e862bc26f8c10707160e341cd8399004610c41e88a67167a2bec6cbc0f7070e0e0c19883331be22a62083c02306f60f44766810716162c2481784372005041e011831d06f610041e88ecd020e2d946cb9005125a31bc4a48c5d1436) (q (ReplayFast.packedGroup 6 0x12fc2b9870509e90956414840110661d4c3a48c1f0bca176473c831d1bc63e841ec859101860d3412d82551f861e0c3254fc38bb21644061834d03c6009c781864b8c961f32781c2870f021e2c1448921117a3f0c5694de3905210044198753183e17646f18e79063a10c421d843708723bcc2c88f0d01860d241a6825b04aa1f343c487831e053c3604b8f0c9fbb20a41c58fc1086e3e82770c31d14c22b5c2c880c311f60d3463cc8bd03da29ce4ec8758945f222c41483d110aa3b7c42884311f823b845178a7314f22a7c542878318f22a6a770c8291dbe3f0442a8439087610c4428888b101e0f4477087890f0637bc7058f03142a283c50c8931129226e47ee8aaf157631e45694fdd887210ec218840110524014460891b132e3f742f38f611fbf014c18e8155029a23e41a64fdd9182265c8368f4b1ec3193c2b985b29e97382c2ec85e50b223bcc06188fb17bd3c0e40e8e0b0802307c73c88330bb217943a9874b1de63e2c3858af511662cda779ca45116628e2770c82910a21e0442a84311dbe298c59d8af91f023fdc4594eb990061a6253bc37b08020c741cc8a771bff288c51089311abb322c8144d1f8186409253bc25d06f6008c445882910a21e0476f8399020210041e88a37153a1e0c68f8b37167219f4385880d14ee1d2477088329a3f20a44288a370f060e6454e83b315293126385881c952b16a440e8f6116b128de2d48b5c86f70dec011825d11022c524d2c3b9103923c62b987830f891d761c683708bd725b426a437b86f623c45b7861114d6097401183d111162e4c6a68afd07961d745118a27126235ec4dc8ebf16c215cc839881d167e10dc1c68fe320a62bf45348adf063a3dc41a585eb01860dc47ee811c8ebb09741bd88f116de353457e83cb0c2229ac41483d11dbe21543ae8b3e926b0e646a08f7117bd17ae072831d0696361406180a307fe046406581a311ae193c2ed88a086f7097418e802306f623c449a8a231442289451389311af637644dc888b1a9a2bf41e585eb167e0e341b880e5103a3afc7f1811d1aba2e122f5cb93129629a456f85b510520c747428679146e312475f8b610ae626943e285eb07fe405a51bc679103a2e4c53587810f062e34341870b101a3afc5b083330662269454785d9154a163a4d2c5730c9e068c6b4493594d22b7c5538829063a21544298cbf0c1a185c6a68afd1f022cfc1c68fdb1fbe252c7b8888b07962e4c742881d0f163f8c5dd8b85123607b47c1834b0ce63f9414480a507bd23c612e888100450dee12e8023086210ec21b843911e2288c5128a27126237644dc837b07160e644408b3f15fa222c5c98e85146e19e44d2831d126a0ffc1a6815d1d71269612a8a94926b31245348adf154e0c7449a89a498930bfc54acdff0f9926961cc8afd14d22b7c553838b1e1a1f3432782fb04aa068c24483fb069a030c75f8120926b16d42ec8a950b22030c47dc31d07fa24d21bdc02304ba23c451389b9144a3764510894b144624c421b8881167e222c1bd8b931d0a312430688fb1349312656f8aa7063a10e421d84310b6a20a46a68a371892347c1ff83491d7305543278dff8ae62d8268fcf71063a30ec7868f4b0f9a193c47782fb034612241fd83491b0a078c7d94c499ee20c7461d8f6b152b17ac7de4a3795fa10dc59f8ae114d610c41e8878318f22e32478c43710520f4447d88f10c1a220459f89a59f022bf247dc8811a9923c6428878111e217cc1f285f70bea29ac59f806711162e4c3c18b8d0d0620345018333066214344f048f190a21e04445888117262cfc3c18b8d0d062034199833113c2229e75c850d0ad32a54289d0610ba10dee1d98881167d09762898b1306f609741c68b3d07322bec1c58a6716f220a41e88569114e2db244fc75f0d5d15a62898b1306f609741c68399071615a45108c8b183e17646ff45698a262c4c1bd825d071a0e648078b3d15f60e2c414885510a210c47fc425d96f22c4c200882d10520c7412e8b6d1e2a40bc60f8437142a2cf449883490186243481a451386f6144c585839b0ad220a44d288fa8ad30e6c41485b5118610ec44f45138a260e741cd8ae7147e3c7c1c5802306f620b4448882907a215a458488a7a05e1d762188d968ad30e6c2b48a211916307c2ec901a8ad30e6c806839d15ce28fc55a8f1f071620a442a885108621e0407b906b1f01144e783837b0a2628846458c1f0bba15a2289cf0706f6144c30885699e4a0976414825d1f6e20a412e8c488a2710047d38829063a0f4476f8855086209742b485dd183e2854498834901863c0a1bdc02306f6288c661851316f62c2c5bc839b10261c0c4428b768adb15b427e451386f6288c4988829063a0f44289860d0c2228dc5898b9716da413c82b83992095144e1bd8a251bb220a418e80231de628dc5898b9716da243468f8b8b1ed22cf44428b910a261bb43c182ff0f9a15cc5af451395f62b6c5518a65172e28946ec8a211322252c5118d7710522e443768783114e264c47885130cde19dc33a85d90bb62e0c5de88bd1f9a224c4ec875d07f604b47de843b07b5229e40186c309962eca289ca27137228844c88a231052264c47885c10a2619dc33a812d0256229c3274d1f804622144868afb14ce2c4c5128dd9144625dc6bd8931063a008c1e88b911a3e) (ReplayFast.packedGroup 6 0x133251bc1e11f91250e0618594899b09542668b9891f307b465a834a8cf30b5413244cd84aa097680e8b7c84ab008c12e888b04aa008c12e888116f62c2c5bb84cd0cf1230e0e582888cf319e430688c307320e347e98af2918719e42008829063a2a744618b73112a307c5078c8b18ba3f6c4298b351f3636b244ac31d0bb216e42c883db0186407a33cc401159629545498829063a21545118a211262322c4a58c1f106641141ed83d90e921d443a58153135622e445e805916e62ef409685bb11aa24844c0867d130e072c144889300f219d45ba870b0d620784614839920b5192e45e892108020c7447c44cd8046097412a888116ee2dec58584cd0c1a192c60f8a15142e24c44bb8dd90cf2213c2008acb14aa2a4c18e83991cda0d247b880c316ae1c1402288951e9215bc453c7510f8922562a5854317d613d2325c60d0c9619e68218af28c97213c5658a55152620a41cc8b570e0a192c30c85b90bc617848028fe717bd192e2ec860d16ca040460a44cd84ba008c12a8881086e2cd41d9843116ee2dec2008b0b15962954549882907a2192c5118a21144a24c46458c1f106617643a887530e962dcc5ab84cd15e619f42c8858f101a034c1988eac899b10e421d8401063a0e6449a8e6d18520d2480289ab1172078c062856b11361334828464b88022c2c414831d10a22d5c382881d1f362dcc0f6874b106628544a089310c963e8a1bdccbf10a6078c0c282dd1131095612a837b04ba008c33c889511162c4244ac829205e29f451e8ab3063a229c42a8cbf10a6183430b878b0f06166c2cf88c5161e136c07289090d06203405e899f037e0cc41148b0306ee2254645893a914f28f45598401063a288c51089311916252c60f8e7910660f6c1ec90450bb217943a588b9114222f448088e91242229c098800b014a07cc1a648a780ea0a242c881c3200119e612e825514fa2acc1bd8401101e20a4011843b086e10e458183b311162c4451b8ae70cf2207445386df183e285450b8a0f1262376462e88510f121e0c4608b0f1246250c38583a3160e2c3461485730e9607bc18087ce946f09542d48b06914f2c4421b8b03087210ec2188a7d147a2acc416882907a217642f285e70bba2c244538a21144a322c6ec88330ea61d2c7a48f0d117a2c343c489290cfa0c0440687cd06660cc475686df1ef1229e5888a3f10a21e043c18b0f0d0620341998331114e2a62517ccf3183d24f6679834891f7134436448f99852408447c464b9b2a0d3212dc78d09a224f467d425584ba0dec200882d10520c74011888b04aa1834308825b15922dac3258a2f15e23e0475e8b33018610dc1c690550691192e3088ac71522294430a861710520c741cc9009200e10dc4278a63200a2ccc50a8a17076624c46ec8e85126a3dc43a88fbc84b7185c308888b080220a418e825b0c9628dc47d838d20163edc50a8a0f126235ec4a4834906e20f6c05280eb192e060247dc6150c2e1844306840110520c74831905f0c82307c50a8a0f1262252462e83db07b2214c3c5807b1176248447488fb0262014c0a7828903c60d3247dc00b014a23ec1444a378c221834414831d14c22b5c57c875d1f020e348088c8b1fb5192e30a86170c1a1004407831d07a210dc4278fc10eba418c82f864b183e285450b89311bb23a145298a77146e052c54a874b0b36167c40e8c2b15d62cdc07a80f10e16051465085d70a1a137a615c81d0b3e166c07b80fd01f62bd40a280e30e1632846678592952b3a1430687c50ae62bbc7c08b3094ef0bfc3a987c694a70094013834c946f10e4451899b1e1a3d243a885b30e0a1f12325c4370862382c2ec8ef30c86179c2f2860d20c6213c30a90051e92192c7a5475da08e2be212dc6170c22222c2008829063a0e648048a3704b6402c50a8a0f126225241a48c291ee20f6c1ec80c503c604c44748c2b18ba214c3c5828884b70e64414831d2012100412d8641183e285450b8a0f126237644a48c3b069230a47b881e30eba26662d48a8c8ebb213c21c86170c2220a47868ec9012a3a143e6464b85fe1d4c4998dd90f95096e21b8829063a0e6480481010c22183420083b31c162a1455d8abd182a17642f985f7183e019c50a8a0f054624c44a483491852078c764425586f6100412e8829063a008c1e8825504b6192c5178999144628846bd8c8b1296307c73c89f90bca17743a98a51158e2bc45de88e314ee0f6c0c08a530eba2cca529c5dd14a63afc8394a778bba2bc452983d1086210dc53b4999804609741bd825504b620a41e888551dbe10c4838864b105221443c48855087210ec76f825d06f60954011825b145e10044078a63142a283c50c8931129226e454a8d97117640144cc891b1ec23f7c8364d97812e024c3274a9588620f442ee8a5315e229de6cb8b3294c720a41e88c1f1cf227e42f285dd0ea629445638f48945f20a47e083cb086e40bc578464b804609741bd825504b6222c41483d114c62be45b583cb205e10c421b8d971675096e4458401063a0e6451b825b1bfe0e6454e882910a21e0c54a44bf8bba307a12dc401063a37fc4148edf0b52349212ac25d0046222c1bd8401105229dc5178a231442289449889771916252c6ec8c1f1cf220cc2ec85e51dc21d4c3a58fdd04aa00ec5158a71001200d445c8969151a))) (q (q (ReplayFast.packedGroup 6 0x3c0a52fcf6b063a10045298829109e3e5c5de864b123216e452f475d97220e6c56b8a61080220a418e863f0eba30ac4968c6f1292286c1ed8c1f0b723102615cb910736100418e8e668ebb10dc306875d17f716b45ae4a738a461afe45e8a72896b06ec5fd404b849e1004414831d004618fc73a84b510aa288c51089131262330c645894b183e20cc6d683d907b61d243a8804b02a60c742008a5310520f44614834914f607840f18adb1d6e2f7c5de88a10cfa263448c88d70d620a2436f807500f20bf461582d91fea15d413280451fa512d625a804b87362b740258e84896b100418e86bf0692030c25a88d1144112d618e84010d7e0d24061882910a212d456d8a7b13fe23466459026896b1e2418e84010692030c61481e3187610dc4148ff915462cf48028ebf16be377c57d80c5126a225c3a8856f096a3f04419859116da28642ec84f911a13fe63c487831ee20c7461d8439086e1004414870314f627fc5028c8b194a307c4198f6b0ea21efc45c8f491edb242401a8f6c9fef17842f18f489fdf283c4b185be9fcf254450d46bf880220a418e83d1125a31bc4a48c5d1436282442a8851183e20cc6d68a7b0f021e243a4875114ca2a8c56d8eb70cfa3d240a986be9fc71c0c53d8c4d04c93f4e0968129019539d673a8b9097f70ec45fd4e758736100418e8e751ccf0d2406185910bb2307c5ae8a150e0e399a73ac39b18de28244098a3f8e0e2d72127c023049e39d451f8b149ecf06ec3324a3f90fe28fa73ac24f004639d444689f317263d9c5c281ed1fa53f7e44681bb1fbb199433485310aaa160a7e9c88d0c1a20a418e8c3910362cfc1c584371fa641541a54fd38186166c7e4c5910b2617f47e1c4a709913f062f685909ecf20a461c8c33167e2e3421b838d1ecd3bce332866b0aae160a73ac24f004627cc73a8b8503da2234414831d18722cfc21b838d1dbe288c4988d7b06960dc406180e50b22164c78b85fd099139d64468c39167e10dc1c68fe3102d27ce44689f2805f00bc3b383e5107d093e1278b150046221c51fca3f156a389e79886051ce937f631486251f71093e75f8e27063a008c7798b97049e2d846fe839b13fa18345e785ad15fa06ec6ef86650cd22cfc298843706e2160c07285550b453ede5f889829f4300d401c8a9703da098a7cbc097012a1f327b0c8290872326e3c588528ef71dec64d4f4b9f9e07b45674f0d83760ec42464ef393e6008a742c399071a2bec6ef8b3c93e72294742402f93e619f40174e859dc23ce2452c8a51d093b8601680310bfe165a452c09b013e22943354ec98bfe164275ec5ad15f13ab64f487c49ceb3cc473a84271c2d00be01780311f2d3a1604d809f0cd139962ff88429863099c13182d3060527ce618842913e5389e0118ebf10520c744438aa715be2e5c1278b61073627fc4fe8cd312962f3c62e8f711bfa16b457e81bb1ae62cfc21b83711e362f0c10b8cbf03120b8403d8f2f124202ac8244dff8bda1744331850b0a0a160a6fec24f13fa31745b08b971d7e20a476f8b3f1bc716b457e8ddf837635ca1bdc3db06f60f6264bc1c7051115a63e683fb099b0bec244424f972e2e4c1cd8a7a8047008c266888b192e093c5968829156e2a045208b2116022c9c2b4860d0c2e185458e87050ae6377c61588c11b5e285450b8a0f191635ec6ec8c5d10a61e043c18b250d0616a4574903b20062c642cd859f0646136c26e80e501ea03c41bb8ffb1376094c14d8e270f9d30ae3c582fd1855377e306843716323e046ef4daf9b5a35a45de85e50ea220c26b4c5e7080a20d2521c33120b915a60118c97049e2c9c2668b2d10522c845808b1d0e0a15cc75f8a4310aa288c5128d7b1aee37642b487c50e962c8c2d48ae9079620743858b251ad21b2436284cb100a168407280f706ee2c626b4c3cb042a087c58c80f71ad211e41c3456990522c9c42a8a2119162c8458e882d07a21e043c18b250d0616a457483cb103a1c2c5508dfd0bb216442c780d3154a3ffc2b44a43849e2cb459084cd164e2c7475f85731052290c218843716320ecc6d78851144e26e42d48ae91ad2068c7f7864e9b5f093c5968437163210c459084cd164e2c7455c8a4307a21e0c5928daf1bbf16a45744daf876641ba6d6c4031b2f1d4c4194d8799d61d2c6c38c249b2b0ad44194cf386060ac42018832996b099413182ad060527964f28790992f093c0118b2b11021332615cddf10a5305610f8f1a97d719dc10c86c49593163c54ac4a914df14a4264497792ce2f7c0f58e24899b4104127c02304aa133458b825d1732093c75f8b7d11162e541cc8aff071a2d041c58b630ae629bc7c08d690c1a068c23c88b30bb2307c128cdaf0c9d093e58b825d1732093c5c38a9d11162e52127cb1704ba2e6420083d11d9a2b945be8a6f063a093c4968c6f179e286c60f88330bb23c043a48b630b2216a42c78aff098a131c06980dd137e019c34081ff0d621c2c5c78295101a1d147ea850b1682137c10f8e650b41093e200831d0692030c6148b1716fa2d8c54a860d0c8e19042d48593183e2bfc2598a151f02167c6bd89770b362d0407284cb06e6094412784f4952b3afc12e8b9908020c741a480c316c62df44458b950ae616a48128aff183e0f2c0908a190346298e4dc864e899b09540118b9b1102) (ReplayFast.packedGroup 6 0x2bf2422c9ff10251f0e21b84310096008c1e887c3108a29ac59f888f0f762bf40dd83b109220b0c2178601116521164418ee1114a32423e1c43708621f0c1278b3f15fa223c78647c3849e1eee2d68b608a4b0c4c3fb424f910639920e5c48f0fd219aa083c7611089012e011824f00022c4402581068213303c1a4410794fa28f4559840110520c7431f81071626072c0848a211ec2214c65f87810f062c3c2928a15141e24c44a483d907b6061403d89211fe230a43acc38b111a206a292c683080220a441987490e962c343858ed6839728f4559840110520c7442a8a23144224c4645894b183e20cc6d683d907b6054c3a8874b1356228445e85bb11ae240c4c381cb03e630a41a6810b1fa5041e53e8a3d15661004414831d0c7e041c42a8f6110a632fc306810913fe1d6450a8a0f126225241ec83db030a231448087bb0a4a3c7a3ddcbad068e070c15381f28eb3100441488330f76204c325cf1f073a0dec573410788020c745118a211262322c4a58c1f106636b41ec83db0ea21d2c0a988a1117a26ac46b89030b76261c0e581f3068e0d341ce8fd2809710dc581875d1626012c306843716062c440838525873a3e0457342598dea2c32083c25914fa28f45598401105218fc60f88331b5a1d444d48f6b18de2824083449d8c3e3e020e2c1c503e5012e5898b1100960e74573843716060dee75f8dde8097012c12cca151986041e7be8812809729f451e8ab3080220a418e8c1f106636b43a4874b161a19f40258851144624c4661834710260784818404b8ea21e243dd8f491026303c7b54001849e008c025810706f609640008399071a1492084c40110520c74645894b183e20cc6d68a2907b61d440a989aa8003000424e81088003203c18e800106ce30aa24eca9d10522b3c24e8ad30b5f2234619449d8dda1e0c74d8f9682131004414831d0c7e12740848a15141e24c46bd894918ba30a47b883d907b63d840f181850512248403d803706e2276224ec8290c3232fc0768c4084b3096421b83990a4909660838439086e10ec1bd880f080220a418e863f18562764251864b142a285c4988dd918520d240f180c31f8209643e08619200a23044cb8525126a1d4424e45258f7e1d6224ec0c5112e13e42c389870b5e12742b785248f831d7459942599ee230a44278f6b13521d4428d82588c9710dc25189d91856183420088290c7e307c4198dad0bb21d444d4814b0c951efe4468c2e8eb322347f6464b8b22167c2cd80b51fbe038a1bdc10714be226456b8a9f080220a418e863f0c9628545078931129231746148f7106f5192e56b8a61021310044148c1f112a3102083c40110520c743ac810710aa288c5108a251262322c4a58dd914a6307c4198dad07b20f6c3a8874b02a61efc084864a8f7f20a4034806b00da128c567888d1ed230cc7c5464b92620c7420083491852078c0a98a53122618fc45088bd17be235c490898d051201d403c878b05fa0b647fa8fd319121b7c3e68265008a15d227dc74b0f9d041e3ac84fb1052283c62e88510f121e0c50b8dd9020e0e6421c84370876100408486f90e961efc3258097012a1f3a325ca1512821be40f686970ce2200c7d18931063a0d345298a0f12c6252450b8dd91776192c469897d1e423f4c28f90328f7f223435d464b92821be40f686970ce219cc7d18931063a0d345298913177623144b38fe51212031c1158ca300ae0bfc25e87cf09de09822a8c675130d13ee414840110661d2c0838109873220a44468d92820f10e421b843b080220a418e89d91856128c0848a15141e24c44a4896318ba30a41a48f7110a2078c3c48bbb12360a241ee814f014a2f7c7d988970bc23d5408344a38eba2aea084c829080220cc3a88c1f1b5a10dc61589d908720c743df8f49114222e445e878911ae242449088511446288451289131262252c61483490c96078c641889b0196161c27d8987094619d42a8822b0f821f0c084826498571d7452249d98eba2a123dfc439086e10ec414831d1ed6054c499892d194a252462e83dd10a21e0c3c487bf0f7627641448921123a3db403d49d983c6071c12f4759880220a418e8a6115ae297c42a8a231442322c4a58c1f106641141ed875911330e3444c475982a6148c45e89d9126229d43ac4a5f886e226659d875d911a30e2025c24f0046012c3ae8a5f0c1a22641cc838d15f63e0459e489998561d7452f8adb154629942008829063a399c30c861b145228545078931129231746148f7107b23d840f188989453186c30c840110520c7460f8dad0b7217842f183db17be25445dd8a291ec1399e3ae8a5f08020c745b68e67142a24c473ac34901863f02733c75d14be2b6c53288290c7e3102615c75d14be183421b8b3d18560e647c08afa9bff1d2c3e24c2b8eba297c56d8aa314ca20a46158c6f1436307c6d68dff16da18647fb4dff8bb218342c885d320b206ec6ff4c2b94be10dc59e884f15b62a8c30684010c7e30ac50b8dd91cce18648028adb14ca3e047548afb126a1d445af856f0f89399e18e834901863f045b64c2b9ee22b6c5518a65080220a460f88331ed61d444d4c8a11e9226a430c85e894bf1004414831d07361c0c53d89ff140a27f46458cd31296376462e8c1f106636b452983471ec23dac3a4875103c6297c1ec88530f06)) (q (ReplayFast.packedGroup 6 0xd8a803c8a112aa102a6d7c8251b5d32ae10f8395195629ea801c40f07e1400617583169cdf20a421d8e6e9fff395c3e64ff98f1218544284ff587c60a827f6c2351fbf0c2417c4fb7846611341c34fb3887a39cc4294fab853a1cfa7d3c1bb09213e7637e81ed1ab335644094f95833e06641fa41178336045a7bec6710ce6224a7b8c3cd1035320e3138c829edb20843c18e2e9ed31b5436d87ad04813c864468cd49e1b26145074f038aba1752775c7b110c53b863b5876900cd3b5e06f835e885b10ac21680669897210441f86b102ea312a60ccc190bea210c41f841d083e14dc0334ebb8276175275bc3f3057a0fe2754c31b0dc219bc68a821f138a309c5e786c506e63a6e1b7818712b93a163e28c571025399e10386b092ef15d44bb898c9c0b25044988d938d2e361e40283469a47116c1f84d218a2a12f268ccfb70d29313e103876b0ed20d741b0817100cd273e56680150026270a48ac673063e261a2f5c6831229138620387571065125e410874b0cde1b843c18c4f10a2125c3618d191c0a27446bb80290a3e271c64589eb184a20cc7cb87c502be0acc02c8cd70c86263c2768574892f1e0c4108c4f10a21b84337874b09c2152c4e789eb13d2250464586951062125c2f5851f12ce12f268bc3ad070133ce01d8cf2939f20843c18c4f10a2152c270803b10a6273c0c586e10cde1d2c7cb87c51182228c4c589711a2e1a545f88a171062146c32185749a2f152c24b84d4989f1e0c370866f10421d2c5118a21144a25046bb8c8b1bb2309434a8c4f19d6361c41888331f2e1f1c159851f05a6057c5ee4ca9924a0c02270c7830dc219bc410874b195221445118a2512823764270869499531e0c4108ca90f061b843a58d1709ce1f1268bc03b0f061b8433788210e9627ac4f489e71282322c62e8c250d2a313c418883310a60acc25d815f139e33ce5ef8a0899531b84337874b1f2e27ac4f489411947322c34a88310966325e2ec858e939f1e0c370874b05be0b5467589cf0f8d320e691859a98df0ef46804c0f8c721ecc4344a6790ea30ba52fc87b1cf5293e0ca80fe9413152c4ecc18b177524be0628321069113e62c8859302ea32a2252c80b1dd5093e37e88128063005400b803e805b012c01183d1049e20b4016888f080210dc21888a5094a13e444c8031167913e6252804b00460f44127882d005a223c4528401086e10c459b803180622764497403180621296025802307a2093c416802d111e229421b8431094a13e459e89d915f513e61cd84a50096008c127802d080210dc18e8ebf09f228544988cc3069228040618b31126a2bba27cc829080220cc3a4839b07a220b421b84f918de28245008b3115de297c1d881bb1f5204841638171085d13e660f84010bb20e6c7ce44a58096008c127802d111e22941cc840110520c745278a6514ce2a8c56d8b5f181e2854507893118ba35046148f71069207840f180c3018a3f045b685910b2618042598cc71f522e2c62090051e92225c2c384f9099e19d42524c418c3233ea607c1011052303a527c3990202012c011824f005a223c452840110520c742d68a4f181e28544988cc31e6e30a452f860103c23eaa607c401105a0f4460f88330bb21d242c8858f02e2038c21780b5058e167c2d08fa9141b1894667492f95f62bd444cc39b1f4d00b60258023111e093c2008437086200b40188899125e3e9c50640318096093c21c87b900620e642008829063a24cc4968c6f194a252450d8a09183e20cc2918c0f14ca2b6c5af8b83008a07b437f875704c6099c6798923124a24645ef8153192e0f72607c4011f4e28045ac4031873229d45c185ad16b100b60258023111e093c21b8431005a00c44978a0d140227fc6458cd32055283659e8f0d15f528063838812925f0e2c1cd848d03762bea0e5c31d08023b8a018cb311e1a2bba016c24f0732072c016803114ce165c2ec8d210e83280460f41cb8046012c4478101049e072c6378a1b183e1764414840110661d24504892d07321a3421b87b9063a1d044c2866d141a01142c8858f20b213142638c9f181e1b7c409892f14ca2b6c5b685e314e5303e022866d105210046378a1b10661d2460f83990d1a1ee435889fb0b5a299456d8b6d0bc629cc4978c0f0de62e2a607cca7181d283652f87090d5e13145064741849e31bc50d8c1f0bb220a42008833141224b462e83990202012c01185910b1e416426284c70e821b7c384881314be2e2c5328aa315b601144978c9f16da16dc67d8ff68e83040482c824f105210046378a1b10661d2460f85d9125a317421b804b004639244fd86a5141a16b43a08c2b8afa345a3a0c7490bb220a464f850f16da16dc42887810e812836506880c981f143c3cb874094d716842b08cce94bf2d7c5ad8a538de2204a0e5c0230096223c4528399049e1004218831d18520d240f080c303963ea42c885930c0217f40338313091e195432e87f71453166c2b18cce8397223c4528cc70c02072a127c04b00461f0c1278889086e3e52127c24f0bfe3b845144a3d8966163a514c889114a31b42bf866b08fa206a4bdc4c712f527660dd83b109220b0c21781711d7526a62bf866a926b06ec1d8812091332cdc7868af48397223c66381b903951f0e02587c314ce2b746488b96912b02d407147bb8f76) (ReplayFast.packedGroup 6 0x22de56083fb116d37b61e1881a997321bc65c4dc786360dca6ddc8f9158936d61938c009b4319cc0e086969ae7114469548f98b3a16a4566405f80be2b742ce8acd11f236826aac78f1d4e0b7c88c4cc5863236d418d8f75157923e66aa89fd179e27fc669808100fe01f46628ffb00be2b7404d809907ca35cc6b58abd063622941e388f91569229604e809b0132047c09080e5114a36ec1b84d55810201fc03e8cc51ff6017c56e859d159a16ac5588d551ad6204a6aaccc500be2b74346805d0dbe1bf455a83c721fa3552662c05f15ba1674566809b013216ac6624a1388ca122202fcac507ca1a3402d805f21b6284c2c891211102222c88f8ae115b237b437b808100fe01f47fd805f0d1a0f94509809b0132016c2c8858f0186038c25981011ae637bc6e3831b156a07b47d1838d1e79447e562859d159a36746c74ccb86e6332c13150db8d1a2b5486d911ea24330bc66a80e29427006c509511f87ca016c02f85910b1e30bc66a84c9223b006c07150db9102222c86d511b9b12214a6d1c59d1b4543f687e8210a23319bc3625117864e345a6f6c74b15b21c3c6f6511583c20d72888c74f177943f604e8099050a073c14150f9895a137a6e7c78b0f99371e1f2809d013201fc02e805f0b1e1644264801d094e16846e38dcf103a08443898d91849209ea2cec59d15892ae63a48be4914b030c1a480df15711676452859d21fa2b84874809f0136026443d888d111e2b9456e8ad910421c042d6866321f22ac43068ddf157a364440989fd18ba214476f87811582444440651138bc617845ef51118b3a43f4874808100be3ac419b858f12c22a962628aa4a21f1edc39f459d8bda1672796c3831e5a0e1a886c7970ff1442e3c5843d1d4d44261d78e22a20f1e3c75351058e921cf2881c1e104c544064108850a1ff150c2a787c4a1fb221c45250fb8a1a17425d7c70d175d43e604f809b0c3e198a87bd0e9101943d625784de90db21b442150f387ca163a878c14307ed375e6eb8adca1df26342bb50eb8e9643ac34a50ed8286175250ec09f013a2872875cbf1142e20c2874c67d07ca017c2c790e78956132245bc09d013622da872c4ab2141438e248844b085d36d618d831d1b6a2af2870ce4d04812f665ec8ad8a1bf037c2c850dd8d3220141a550db95c2125c56c50d98ed2130c39e85630961435e22290d702ca2f1286bc3a706bd435618a87f2a14b1c3485250d388522f22537cbb514dd41761c2905d0705434614f8744a1930d841ae81712191433e194835d219b105c20c8066a1970cac340836106ba1ac435981710a6e4326165806697ef1a2c39582c917ee38a2863c7b110d1431616a8c9aa1871c4c63350c1906220d43a88405177942fe34086b4a17b19f43418b37092e2ce285dc7ad0f622ce424b8b40a17314e40ba806687a7161c1e950b7883a2102791c5c70b7e060c0a98f22a16b1c44859c2350dad42c63aa8d48a15f115443250ad957a0054009801713dd42ae44283150ff542a6195832d1dcd429e196868306562a3c1938329094a14b425484ad0daa1b741208dd5214b1c443bf4f038052009c34d4c81886e2f0c1b787811901382e78185d29833382c60c442d9c1610b26fece0b1bf900c670580308ef7382c3bd4ee19c163b8279cce0b1e71313e7058c4e9897382c62544f99c1613e27f4ce0b1fd122ce70588b28bf3382c2fc4fd19c163f427dcce0b1f713bee7058efa9e63382c79848b59c1622d2778ce0b1de13c3e7058f0e810b382c0424eef9c163bba51ace0b1469020e7058082807f382c01f4a999c162a62043ce0b010d010670580408087382c0214a8f9c162a3a788ce0b1e2130467058c10998f382c6634e179c16385a714ce0b1c5139fe7058e7e999b382c6664c919c16324268ece0b1a3931b67058c6c97eb382c5fa4c219c163082033ce0b00cd2fbe7058bee9793382c5e44bf99c162fe27e3cfc70691428e0ba816907e93aa61c68ea8a14314dc264509f8a52143a7fac2bd1fe9427615e8744a1370aec15050939c16424a84cc42502de210a84bc16b091d42561c8831b1c33386440949d98a862762849c7810f062a3c4d34ee79c163b9a848c6830db92f5e7058bd69c4f08747e586c497af221c71341eb83d607945eb4ea3875e1114751508f83ce0c7c1a5508d875e0e1a719c3b71c65422e38d8c2c945f28bc61450898d061eb47d5508790661ff434b50858faa199a841c71119d14206319859ea0ff137c2d2507d8c36215283dc0fd071141e620480c9069d41de24b801ea0eb114452f47ed891a12243f68890a0e712dc3388698a0e315f43f8506f8ba241ae2b2873c82ff05f40bf8854a087090c17a9042a0c70ec4830c0f7196141761798242a0b70bd41215057876206ec2445055842a0e22829c1b50cc541464848926a09f222466d46d98d061b62825c5730f99412648081f2a08f152c361504385da1cfa820c909045140ee14e845d07f11a3e0f4868ea06b215465f89b0a0670a741fc5031927a20ca815c5d9106940a62a485c6831310fc1b8818910a9409e3aa8fa30a3e20c2810c0a5025d407e2f685949b2f101c6cb501b887e03a41b84d6d910a35b280bc611104e21542e0843102460fca808c8871cc9403620688a112a9402e4148437064631745e78edf14b60dc2804c36108ce))))) (q (q (q (ReplayFast.packedGroup 6 0x17528a7d14d1736208c5b8514d9042209c5b7514b972620845ca4d598dea35628a4c05b0026005c77351478e8a1cf417882a0a28b016c00a8013002e26728a1c73d0e861a2c17782a08bf3016c44085f8a2570f247488b2517da2cb474f8b271036398c440912aa283087c37986c69d3f0f2474f513f8ab612b4287513d80b6141403385f1026a174a89dc0fb071144e60fd8ef6a26f0cdc19a89baa26b1ed4434502f832a40ba3f3c6650fce198a899c2f705de1cfa898c7090dad44be09d83f6a25b149c299873ca2572c8c24b8b2aa2530e5c58c5127911e4352892c21f044607c2891c1bb0cd140862e285bf030a408288fc215223143e62ae873ca1ef0c4c24950f380b61fcc3f883130afe385c636884881f303e404150138aa6404a874ca211785439621b832306ed438e0da86649b7b20846de50d980462c6a868c497164d42d602d8657037239fc3fb4d2b846634aa057c0af025d426e11f86d6a123264c510885697ef016c28685050276050c0338bf70109421e62e896310aa21442df82e30a9234e2836c23b03bd411658d832316313c367868830a06f2d240f68b049d673acc5815031969a1d2c5a4502f817605127fac05b10ca3d5c4304fe180b6004c0184caf8cde32ba7e3c5630e793ee607a859e9f6f08cc1c04f9d88c23baa656c63919593e2e02d8015002e004c4f04f578336306a7a8c2f501393c1607e859e813b016c04e4ef580b618ec7898015002642b4020803f071132061918c808f870cec3e1402d867600b2000c24b0001012e425804a84ab0cec12a44ff8d1213fa727c3331c9d3bb602d816500cd25de04b89768f87212c3e1402d849600b2000c84b00013b7e414903683d7009c0f54cab8de232aa025c33b00953ac641290449c732094817425590960952710c0391ead13fe27f90d89bdf0e6c7ce4dd7812641b2552c4ab1549373e4058eb09b7729747c54d69904a35a24bdc77312f536b64128dac9b4b15947764da38e0e3c1256ac82515a927de37389f69b3b1e8c85a49d9812e2762620c8271881282601d8a089b1f1a1c77a4d2390523b7a690c8291c41337e34590d0991b1ea48484c47875e3eda56cc4991a41230e1978d2285570aac4614ad18cfe3d42562c2ed1fc12ac62ad90f88d471a8c8724a4f83ba3fd2509c1d12135258605d8a4e91f3016c00a8013002e269a1f2c05b0026005c00a8a8e813f016c66f409d802a3ee204dc41510850266191837281030e9c228838080b7016c562407f886e3c6a02fc6df0d5d017619a880c80b702646eb805f15a2027c04e805b0e2a222c3fd405b95b223e4874807f00ba020402d87b721ee1cfc0ee8961066e0a8202dcad911f2017c5688dd721d21c2c35890f707ca016c03ec881107d016e04e809b00fe01f402e805b191a311c0e9820b12c20f2419b842f142523e66eb8a6711f22ac26b5c87519a934f6062834a9a7743146e74cc5864e03dc1d583849973006407140998e92026263ac01b028931964fd873e95bb20942009030959b0f1440e459d898a165204cc59d159a368c56e8ac50132363c02f8ad117b31c6455a4bd58c2a33ea572c0df15c30f041b04ad980be2b4426290f295ab10044194ab5879a207204ccab501322b6456a805f15a22b143828bd895b31bcc5624ac185660abc12f40998b3a2b3404c8da4957b085463a40998b3a2b345628ab51b1e017c568809915b2287638a88ad91163d7a04cc08100fe01f46ce8ffb0202017c5688ac50b3a2b3404d80990ae6299c1e58ae5023e039440e870b15aa1e0c3e289eb1bde35ec662838d17a9017e69e805e907312b4252405f80be2b9441c8dbb156222b44358c2e916f0e340f68fa318ca3612456c83900be2b9443a88391b762ac402f8ae507962872452c1d1041920e602f8ae5115a21bc45b8dbb156201fc03e808115c232e43a58d3d1ff620e41c583c707622ad455e81ed063638e44ff83e5138e334c7d18d3b069520e6040807f00fa34f47fd8cb915c21d2c56e805f15ca027404d8ac1089612241fd8e3913fe27f46458cd3179e20cc41c88010bb236ec55888b3157a35ac4524e39810201fc03e8d3d1ff632e456e8d6b17592b06040807f00fa34f47fd8cb915c21d2c56e805f15ca027404d805d00b62b042178825080212244198451142a2af46618e389a7b36ec69e8ab09f8b03dc67a4cb999722b626bac29f0e7d32e602f8ae510f222b245bcadd0df62b12456cadd116e1b7c37a88ac916f2b746dd8ab1197222dc69ec3e521bd34ee25989429a272fc468948b780be2b94040807f00fa3fec69e8ae11b762ac450e83c7156a22dc4224a1d813a026c02e805b21c6124a45bccd31916271c50e805f15ca07b453a88b7210d32e656e808100fe01f465c8ffb1a762ad40f683e51b762ac442183fb212a35d455e4d3b80be2b94040807f00fa32e47fd8d3d07ca36ec5588d3b076a2af418d881313fe334c2c8805f15ca020403f807d1ff634f41f280c31f8d34ee02f8ae5010201fc03e8cb91ff634f41f28fc5223e017c69d8ae4a24308bc1c0511f8186020403f807d1ff62af418d881313fe334c7e34fc59b763f1265cc05f15ca0f9465c4dd78b3a375a6c9c9c719a6364a456c8ad15b1287602f8ae50e96287456c4ea98e963aa287ec79921b721e479ec44b10c522b602f88ad15c9) (q (ReplayFast.packedGroup 6 0x497619389caa4b722143fb525982ce40ba91fc0b7247d33fe67f89511011495e24b8b90a4ab07f416652518fee14bc2645243a486494c9288014a4a7067c0cb85d2a4a31a2c89942998532077a927cecd10522d42926c0011651492e78f8812a4932c5c5cc8b2d07362c5c5c78b99207a2d02923c94b19fd491644787f6a4871a2c285873d23b21742920c02316a148fe0b28144a0d71574835523d863a33fa45bc401116d45868b08b0aa47731b44235239a34248de1d3835c88df11cc23787f6a46b0ef476b4ea995c62aac58b8b87171e2cb47548b40a4671a1c4065231882a211a849d0930f061a0c4d3522f86524162916c51b135548ae09d817107ed41de83b89a2a453019c2828eeea25f43348975227833606541fc52258bee1642911c06300ca10ba910c88f2245316e371911918b6204a90fc433086a2eea90ec20707760d9287ac67b0b42167c2b090f4a3bb00548ee49a9911e26a290dc52f0a6a19aa90cc309242f113424852158916123c1d881bca42710ac3bc8840a42346a41b14e75902627fc6698e74a34b019c8d091a4a41f05042e9520d901a0cac1968042a417202c1b051eb8cf608c48f552098cf61b5436e870d0481481e196832b23e110b65d280df0b2214d4608842d23df080c1b251ed8b36167c26e91af81ea3f8236cc6dd0db219ec39351798cf61c3436b4f4182523d028b4c2f304811ece31d87b29deb03c406047b38c720272231c33306623b9a018c4630c7618e4018885d10b21ecc77a880b07c91ece31d86390f6608fc8b4880b066247c436e5169847e0e248f685991b1d1ece1998013047e44ea018c4630c7218ec01880fb0666004c23091688063118c31c863b0f52218c23087b300623c441f2446388c645e490344638032475c8d7846108c6470a8d7d1d7066621a4369913aa2f345e443491ef1c3e47c42d2517988c2118c42d87b3238645e40438685235e0dfc36e5179806245e2903c86510c2118c8f78c1b0b4548162008ad51fce0f6a901c3310105480607b85a31cf621842318c1aa3ff03dc1d88386a3fb164c75580e2a3f703dc7c083b51e2608cc1c351f98ca6163a8fbc30904f546be00b84d7235d47d60798386a3e7143439e51f189b6010a8f7c0fd236147b683d8389227646c48db91e7007d41ee231907aa3bf47648ef4baf8cf62eba8f5c70d0db547a607e844f0711474626e844f089a47428f3c4db0db9479622283f2a3c703ec8db51e185d21fda8efc19f0aca0bdc8eec013002e26fa8edc19d239947662b2819f05ee00528ebc0fb0b49473e8e78384a3ab10145ee51d3889e027c19383a7089a3f841c251d1802a470a8e7c6dd239b1eb43d58fe0a397240445c51c9994a09923cfc79f10f2219a8e3c50d228d471619383a91c45470e26d84dd0026010a3d9c23d0d0e00543d98e9ca2f345e41f286cb0b49470611f8fd10b4946fe19383a91f6d46f603391bb898e163a8dcc06302d6160c33151b78d0e1a1401f51b5991639128d9d1550b2146c63d987b51fc146be78985a4a35b116c434513d8c4644f28d5c3c70376046a671cce30c9d46a6196832b137d469e17383169c1b383443187a51fc1469606d835ea34708dc1c251a188461084033519f8b22163c0b8853700cd46762e985d102761414033486d8bfe21b28cdc7031d0946663008e7ea32f07e41ae5195908620fc3bb842ca227220479c50c184021ad27fbc82b13fe27f46458c5d1ec2444c7fb87890c3221427fbc43b1b5a20ac7fb88c12181444e4fe8c5d1ec227fc6458dad1056215465f861b11822eec88990c0a3270a6c00a519190de3ce23f5c6630fd619928c7c4130822019a8c6c41f083a019a8c5c843107e107c3bd5189853e077a8c3c445070134e64298cbf1a7146165e48846a3071e6c3ce8012a3034604344868b133d460639e874505e21e6c80c4c538b6a33c4629517fa2fe2c343788b7ea2ff1b8c37e8b0ea1a72e1437e8b1480b7016c86950b980b642e2864c05b2191433e02d90cea197016c8654bd780b62f5a60cc05b183110b602d842c9bfb016c6fe403180b600c23bdc05b0ef53b8602d8ee09e73016c79c4c8380b6320a627c05b189d312e02d8c4a89f3016c27c4fe980b63fa27e8c05b1fa13bee02d8efa9e63016c79848b580b622d2778c05b1de13c3e02d8f0e9ddf016c777401580b60052009c05b0025005e02d80169e27016c7894c1180b63042663c05b198d385e02d8e169c53016c7144e7f80b639fa666c05b1999324602d8c909a3b016c68e4c6d80b631b25fac05b17e9308602d8c208093016c0244c1b80b6306a033c05b00cd2fbe02d8bee9793016c5e44bf980b62fe28bec2b7200d45ee37181ef184a0adc1a3517980b602740098017002a010c36c51778cde1b8c34a517580b617dc2f98066a2e7037c0b78590a2e30b1c108516f80b6012413d516d876a3dca8b5c2c906c5405602d8017202945a64318f510711459e02d82071cce1acc29b90c8a2cb309c5e7914122c720141b95161966a087c5ba515f8cca19a42988582a19b016c866515d85960b241b24ec181b60ef4760508580b62f2439f47d38fa6421280cc05b002e40627abc05b070a1b6c7ab86d6a2b738ac3e2515982d240ba8abc0b501fd3a0e0cf8e8299cf339c811515580b617f43008066a2a735e488c51518be6) (ReplayFast.packedGroup 6 0x4b8296dd2db247d496619383a906b9495e05f92dd0d3e1b7c99b92570e1a496426391a12617008c968924ca4b33a4c26391a10b0649e492689fd18ba49642e9860d26161642986c2c3085d49667498167085e0af439f87ad2666051292bc0bf25ba29bc39284c72342496444892571d8e164431783c702e2137c21782c30b42043c248530ba08a0fec0618171085e0af439f878126164c34936530ba61604245965259a66a137c92c533d8722042292cc61f0ba649642d1533b81164b6c99cc6330ba54cde05f92dd0d3e29bc99b870d1faa468419383a70a520e04367873c9fab3f544065337a5ba1a7c5378725101a4ca619893289fab3f541988333133a012c4dd53358a1618842e8529f8e7e3d4494f87b6a667188c829533187ba4cbe1ec932d830604c2993c7cd05621f1269fc3dd1a7e0f6a978c82525e102fe05f86370ba629bc0ca8e410116315626f8c54a5c74b8c2c840bfa64e4b74263869f14de203431880bea65730ec52053299bee0ccc1d78a98817f2f1c2e988691c8248fc05f8f510f621c9400a8fe12542423419c53278f3229bc71b4e8782ce3a1a84bc171212d4c960308139010a0a82991c1b702314c868e581f0a63f0c8c59e4d8f87ca363c547531d8a0a48ea084c10910254c6e30f85d0a5c74c6428292e90e7e0a4497153198e7a0bc43a25317a5c6164298ac391073a2baa989cb4917862cda988d30f0f062cec6918b4ca61f2d2c6918b38a61b493c4285077802641da985d24f123d41de7c588f9002a41dc8ee530996762c9c1c88348a5f7004c7c588f9002a268c00f874b22ed4b7696e92fb0e394c1e5bd85ab15f94c160fb81dea5b702243db92d8a4af1744285859124ae4b6c981c0890f6d4c065a68c1f164d4bfe148873e827f04fc04152038666480a97ec74b15a94bee7498683152a1324966873d22a2018c3d6819902894be63da82350db94bde101835ca5eb187c2cd52f3966e125c59d52e795aa2c8296ed2c125ce4b72978c40107b94bbe2d092ed816a3b9a826c59125be142c97492e305220ae415d801323ba23e48a29245133e2704011923921be27bc784904ca5d710dc81e52e98d16464c39f52e7a58614a4972d2df0b214b6609a813f25b2019a971c0670542035c04252e18b42203407d868b007d4b7e2e892d70ba94b7654a87230f2e35ba96dc5d324ae3bb405b92d99e8a020a822ce09208908e61c18381007e08e47f052d7833248fa96ac7a3061a4912969c62f0c6616847278fe114863b9a968cb430b4e2d1a967cb51086e2cfa966ca95099214d42e852b783da2caa0a2c01302894a6e19492b69d431c542644a6f9d4229bc25584a90e8a44cc5da83ed0bae067c94d52cb96624b262d38b34a58f2cdc1c88b22a58b0a5c3a252c38e2e1322537cea114de1a7c95f4a6f94de4b0629a84c8a57f203495ec337066a3b9a95dc69f101949265a08b2d0636492295cc9610b454ade19a820ea56b066c0cf85a2a567166c31792ab802a499294cc6310b354a2e194928aa51b44cc14b873f0e8a142c3db4fe983363f8278ccbf5083a3fa2750ca6f1e321a7c89992ab256a4acc2c691751d42386c2324ea18e321c5489992991bee20347508fd5251a0ccc4ce804b1ff54ad600e8c051b4a067c00b52b394de3c6434f91330bda45d4959819f1d424992959d2ab1e321a7c8998a6f0b1a45d4959928f08ca066c0c892b50e1a41fa95acebf02323b1a959d13325323a8493152ab9e321a7c53792ab0b92217c39e52b1969e307c59452af872a40f2956c80d1da60cb404152ab9e321a7c8998a6f101a30148ba859f033602f4750803e980b006c2868c04a553008c5a952a78be2019a952c7810db94a3e045928ea5470ea493752a1a342487294fc1df0109448e43d9122a53b0eac937529b8aca005a94cd069252d3a8614a80150d163a82934c32724d14a5e0cd819701060ccc0604b9d96a22cfc5c68b97173a2c5260acd7b1986204c5a78b131716305459e4f1994de14d47e19297033e17243178f191fc2168294bca6f0a6a4a567e1859aa52746841af5291a3420d928f0c2f723c14a3e0468464a51b0cc41998086980b30142eb5281910230e292dc881185d490e189925a88e319a4238881a980b05a40cb814494df490c53792810d3e44cc2629253180a4a3493f8087137a4a0c38a870b0f6e1cfc1f48d0a980b4a3442f8c050e7d4a362e983eb1a154a2e8668362a50329bc945928d2486494c93f8a952502159400b8ee6a51b29bc17b8a9525014a2e5379243251343ec943cc09250b00fc02185a2a5031d0c1f685d494df29bc262924324a61a7c89986ab098e495c6d28013137a45149408465137e48e47fd92830e321d7412a52838026273a940d2530c62495a537d25324ae29bc921925324c9495e93585d294df0bdc5378f18a2872e0c5cc8b9724ae2e2a78cc2f71e32450a4e7c0871382169c30f89cea4ff004c2ae90eca4fb2e6493688129b1b46841968d8ca4730c9c91c527b863a481293cd24b249b2d3c5cc924d162549d693a8b50a4ef2d445cd9275962a00045955273a3420d8a938cb4f16520c741ed4c3d987a2922937c32706c140de81b8b1aa4db2d041c88b2ca4d748fc2c85269874e28b2933c88b187149963179148a4c7167c2cd8fe101f6135c02152618a5e160292fc20f0599))) (q (q (ReplayFast.packedGroup 6 0x6244608bbd062a39e492289c2a2034a0c91491dd0f02440271ec3351c7946060a18ee6a26f4d244e787229c9b21e443149cf8e3e4d244d7807d14de1b7c34f86ab20de273c38b8e4d182614a48c68631221f304c2e78da720de183484983f9052e0a740338171221e4a6493f510f938226ec4d3801f137e27849a687832559424e19b83e3010a443a726cfcd1c9a18c4527c60d20ee173c1f98337226e270400f89bf13c24d3498b49cf8d561a7c38f807d135e29bc36f8a4f1f9a424c4e78e4d866a0a7c72681de939f18c430691810b9e0fcc1fa8337053a020c4e789bca30343b4289873d230227044dd89bf13c21e049995093949e3f3434f906f0e3e18349a4807d135e29bc36f863120ee173c6d39092949f1a7c38f807d135e29bc36f929b149e304c29485cf1b4e46347d2c60d1f4a406619b832f07c627044df89e11e3e1cfc41092ea9f4b304c2e783f9052e3e940334c13a0321752527c69f20de01f43cc863718261cfc9748085149e342a94dd3490e49369e19a8da6a53306740604c138c6e0cdc0a1903b24fd1c7e9a4807d135e29bc2598c090ba2174c8ce93450a52142c0a0829726a23f0c38f92c325320fc419a9137138202144d3801f269a304a94cc2970282302460b82c725324a7c3458f7a98274bec6098bb08e3f4d4403e919d052e4d24537871f08220fc467e929b0fba0b329a8c07d233a0a5c6048a6f26a20fc419a9284a6a301f460b8d0a845b08b417c534f845e0e0413a81dea69b00fc020838b07220e1c4f7534980fa29bc749908926920cd414f8015269705041fc53498d0601f499c8ee6a68b01f48ce841d108d424e8499339866e2032849c9c11376007c4df899f13c2424c999c821264b0e6c48f5317a1264ab296ec5610aca1b7295dc687053208ec00a52b78526077a721d2b7162926be03e8a6f065226bc29a858d22ea4334721928a935f4b7403e92bb152a164406c90df19be26f44e185a9135d4aee19492baa6230ca42079234a5d71e0448f52e3898e4a2a96eca6f00fa164496e8a9526354b760708329098e43346118066a5b735545f0429985320052956c821123d4a0e3cc9228a28b337c04390778e7a4c643db501987ce1d1203ec07d22893f5608784889ef70214043808320ed35f624b8b48890f08fc1c0411d952a4b7a05fd2ed20b901f605f811d0bea01f208ec0bf0e323afc38587150d561a7c80c84c71afa16348ba85ed1ef63f549549283079630bc090811d090a121c07882cd052a3b9a948d04516a22e345c98b1516562cfc967821f0f062f0c1c68d7ea507411476e927980962c9c5928b0115d22c6410f8783072610dc6bf8bc2a4df1e0c3644fd58e2a1c647ea4f7b877e4a426bec4c7017e1c6438587150d3e40645378f7b1faa164483792db0ba61834061904509be4cec97a85a125de4acc0729157021e4ba417583cb0f0212241fd926f171a2c545cd8b3f259e087c92788511afa0dda937d0451d9a4aa44288a231262008c5828b1b165e0e341a451839602360458c4f7b898e02fc35583bf23423dea6e1d31920de370a80cc0bf20321c2c8a248b78e9622da8a2ca95099214d497250ad864e0eb4937880d03aa28b213cc5d50a2637e205fc0bf0bea02fc29a92dd0d5609e4386858d0bda45148c1914525ba09e405f85ed0b1a1c3429a86ab215949864e185a71379495e854880ca28b4b7413c80bf0d3e29bc72087a9146909e680c80bf0a6a4b7435582790e2e16342f6914523072d3c0118d8d24e60cac4e051458bda42b699990a924e541fe766883484f3406405f92dd0d3e29bc2fb91750bda2244392830f04f20af43a285c9209b2ac42cd4f7ba1520d7277ecf7b16f509e613c848b078e06f477e808b031e41fa80cca6f253238dc2b184de9f23118c40640bfa5ba02fc42384c718d93cde3068664933b02747f0838691f3158426f416b969a012c59340bb817600fa0a2d31110a102fe05f92dd0d561a7c537816b0e121c5c263906f133a3cdc47c873f25d205142e98f9124c241bc47c904d0e7d3e46447925691f31e748c190ad002a23e48a291dd20324bac4e04f37a5ba1a7c0b5870920de137c99c81950b41267696e869f20de131c05f816b0e2e1aac537899d24f248e40118f37228a4ba47c88084a4f341bc44792391e6e1cfc97481450ba6495e98b8525057a0c4c32b848e9e6f1e043ce9183002a45148ee8f8b20323fec4e08825063a0e6c200802d1e6e288c4294d8f8026320694189bc828b4c9477d82910289267696e869f240620321bcc6230ba64b640c687d90fb6199a0b5c0bf25ba1aac34f837902d6131c92b880d0dbe1c34749899d24f249344fe8f1f18ba2f3c64092e307c932063d686cd215a451464091dc933b363476991a9241a363c4ce89c1133e27bc3c083951bce2f0a92bd2dd0d3e02fc0b5870d098e495c956930aa667008c96852579d26160c999416b817e495c96e8a6f0e4a131c99d9345112205ac13c534782c637e20b5d26b0ba616440b580671dfa0c3c1e3848a84f31fb413c848ea68b4cec9358c9ea68703742c8534181ba46ca837c50b20dd4cfe1489337860e0b32975c323072a4baa6b2d193253d0de66b28378a5a700fc020908c9acb02fc96e869f0e1a35947ea4379817e4b7453784c70b224b7c2858ab125b6174c2d092d306f2) (ReplayFast.packedGroup 6 0x1f0e5418b51162a2d8459592410f860e6c5ce849d0b5a2bf2541ca83249e19f463280230c3e127473a8dcd0f021cf42868ab123ae169407e92e9007d39d65808ae708020c741ce8e749b9b3a2c40989fd18ba214c0168dcd16393a2e1cd839f15d137360168c818b5a2ba2632cb4325a212745f2c5ad15d919e610e86789507493c92589fd18ba2a0c5f28b4a950719f4541885317862c0c0168b1897cb411478f924b13fe334c99589fd179e28144ea867d15122afc5828b1b165e087c81e8373087a2f94541c78115052f9648f86c517d61b245048675112e028c5f2834a949f17b486f49e18d4e44da4d3c4011a65267e8c785ce8fb33a2c1fb429385263b843b587690276463c8ba919d0baa1ccc285850d1f4a0fdc3f68f95088e0cd464047a596560e4459f42bf88220afc1f845cf865e479220fd1750ba5106e3d287f6852700842e7867d0d6a106c4cf87d920320a4c5fa8fcd083e019c28290ed22890a4e33e82c7251a0a4c7e647d98cfa1c5c3ec8c64933f3c6441f47ed866e43c220dc41b04122fd22e7c0210dbe267c33e8dcd0b9e1fb480c89bf066e050c4d3906b20ee14144f09133033e47722e7ca4f20d641dc28285cf0a1a270419b8f8b13c3278486683f29f1744cc0cf90149b9b19f419a8cdf053e3e2c282850b0e7e07fc03387b7027644cc6d34a4fa032269c4e047ed9b9a19f44cf86df0fda41ac83b85c90a1a2784899819f24fe005464049e1a0d641dc28685cf0b9214146d3910f149d1fb64cf80210dbe3efc50287ed13aa1ff48a58821171a1e0c36282150cfa40644d3914513c214142858335053e46340ef4fbf933e1b7c33e80212032269c7df928503f637d492547ed8042267c7df89fd18ba19f480c89a7228a1fb4282850b053e46360ff873f233a019c3db91332145269e19b81431bf630242eb928d22661414285806725d6004a3f6c0212032021c0429145134e007c3db85050f061cfc429829713f610c48ce8067254e09d40ba816f0fd9406628684b10e7a3fee2b190769f17337c14f81df0a161cfc17a87b691b3236442949bba2ea165239bc9bb25a61cda6fdc1431bf63022242c661090a198a4cfc0210e2e267c6e6867d255a3eac8ee81411ff6369c7c54ffb88621164924499f8cfa3eac95692cb133e18cc80a4f8b8d6a363e4fd918d0415267e965867d0e2e008436f899f0d6a0804319867d1f564ab400b8d8e94ff0ef48d2499f8cfa3eac9568a7f0c1a2f6c39f87450f02173c4cf819f1f2a369c80c83f8933f183400a8f8b00263fec4109325133d4bae0cd92eaa02b004c80a52cb8cfa008496586b504124bee8ba919ca5d705cc06052cb8cfa1c5c0108a7f255a2f6c961c4df0b353eae3ce8faaa57744cc72a52a78bde4a9a956c50b0f361cf2609c44718254a7e2f6858ea537101c41a52998f1e230294ac8c112460c0a943c1e3063e0864464528383761faa928c52500cd463616383f4895719fc340803e80fb005c0a085d68043008429a807d1f8612ac2cd407d8d3e131495f807ca12719742474293a58a0a5c2e6850b05263adc84983f4a26f00842558535252a00848ba84ab0d3e131403e904d25894406189918f05993e968c783f49ef7123c40a848894df0bc417686dc937b3c1c1ca92ca895726f425580210b924c646b24293866a0a4c1fc49bd804229bc03e89bd1346172c6fdc3f9052e45d26b2c62f0c66005a60cc6210c46005a60bc3f105ca122a609c30d091d2ffe18a83af0911008601084ab095200ca4e9c411051e4cda38fc23305f1155e0f68b1287cf155c2b287f68067144c8379319002d0086010807d14de1c7c0198c090ba2174c8ce9345182e05041f382c713a621a439a880c93a714a4750850b00fa274c34592bb1ac9274e2948ea10a1602144e9873f0d3e3062019c71f00fa29bc4de8033083e1074033852913df43b4773403394de01f44de80330e3e18c4537807d137a27bc5ff90ed182630663418f7a97ff2a544f7ca6f00fa26f4010869f0e1641bc8498d0a80671c7c010807d0e2a2a542ea83e70e861e643ec8c1900651c7e03e8a6f1c7a211c38f928693a71edc3858a948e3f18c438f49af87de1d1238fc71f14de01f471e89af152a43b42ea8f7b0d06273e4e98744935f1c7c537807d1c7a008434f870b1b86173c1f989a3866e3b9a38fca6f00fa38f4010884717fe00ce010871500fa2a5487689a30e36267c38789a7096626bc4dd81ed2046273448b89c518ba27840438085007e0104966860d0a263a84032806314de1b7c4df8821220221444058781071227bc10f838d1116097c17d925080434d244e7871d14de01f438f89bd0c1a26bc36f802100664b0c29490ed0baa27044dd83e7269a1d0c3c087990fb226fc41f891f10422782019c02114de01f438f89bd139e26bc36f8032937b337c2e78da680670fec019880b007a43b44e089bb008200fc4cf89a3071207b439bd09513dd00f640585cf1bf500ce6098529231a3e943cc873f052e104c0334021939e1c7c306934900fa26bc53784b30dbe38f489b92c300c6019428885290a5e43b42898847138226ec020803f010a269c4de89e11346021c9a6866f102627fc50289fd138e322c4ea8c5d179e1a543ab910110160e241f889ef0e6e008431889be80430c6c337803d004200cc410825b1aaa)) (q (ReplayFast.packedGroup 6 0xc744108adb1546299430692b10bb217942e9918d2532048c9238a209ac3183497d876506224c142089348982b183411c8d6122ea43ec2e892cd18293586965860d269e1d946b053518bca1d546a2534fa6524bea9a6d11905be214a994c76526514a6641086150c2e35a48c68bbd2532214a9a4c2970fda07dc4e04c71a53e31c29a2c75708063972071c0e31cfe1d94306823922ea107c2e881651f7f2a542ca40e381c600843069175083e17442828fbea5d31a2c95692e90029471e00e8689238d4ba63ce92e88a77223c68240e381c6183411c853b16b20de4930453b81c618341bc853b1df94cee2d38b7aa5b71a2428684b11abe3bba29dc0210b1e183407183790546493c36f85d91ac249ac4ff8a0513fa322c4ea8c5d20fe35143aa93370c2a185c29d8c1f080a2c9455b8a4115024b6a29dca490a754cde5a38c1f164114ee58d8a89157e14ec5a5526b90263c646f9cc650b4e37ca6b0c379004231c65d28ec686f301942f68c7121f60de4935402b8406358401581f783ee0a541665333878e06ec249532b8d1214345014ae181a22b82015c02b00820eec13d40e38c1a038c3b292faa4c3169c5b951018a0a337a604c50502e6019a071d2cb01c6183497d829700ca30240fb91009813183497d8297260a498420887ec8a7739e496d40e38c1a17b46388c09233a04ec2f6932906220a5c010853b111e10448808275092606ec0718590a60b1a2428692ad1f5601f2897c329225e019a88fcf45260a1e0488f453b8afe14ea994c41706220a5c10182cca3e705f432747d9865243343ec4dfb9e1e270434491f28027050c19b8dfb19420fe4319829d00253c3e34583351e1d4c960bf864ea63b0cdc6fd5317864e0e9c1c052eb888e112480a52cb84721c8a92ac29524a94a362fa876124ff00842c75251a2ea49260708590a47716ac57b51e5a0c62c6a8ebcecb1dcd46a62d58aaea34b16ac57645418a821b0a8c6cd691e9145164c58576a21f39fc92850f18f3a0c3422390b5091d4326866832920d70fcc1f8813b1b850b567e58ea705aa0b7c12f503d8ec6008429d4a0b8d12282a80fc21d0f1e44627c5c5230d29370e14b80668a771d8c28285ef0a75364664589c70eaa45dc28f8d449b0700ec01c86c6986f1b7c2598d83226d229615d88a497eb152c25084d4973b220c424496b92d612f254cc4cb0c1a166a543c88f074e15fc3f7857d2342474c24549e1a3a60e0a149c0d90b2908e64f082390ece19f435a8293150e07ec102914717ea4c72543c9e104721d9c33e86b5150e10941048bf51f992a1e3b3867d13f61d1428287c38bea48ea39bcb4d17862cea11cc7c3173a08e45cd829316a6278436f87370cfa2a1c10383bb0d6a313c3b48ee123524a84286817325bd2a1e5cc8b2d24da49f455c89fe8e6f1f0c392423993c230dc6c88239064e3e2a11ccd91186e0ebc61b8737165219f41498b4f172e1f0c4f08a871442322c56a92b10e92176480c8dc320de141499d90152266290c7278a9904712a1e61b8d910cfa0d9c39b8b8b0f862e443c18293249e2784429885108621834727901f26522a1c9a792d2a03f19f4286901921f6175c0b48ee09b2330dc33e87370f860a4c5a7804b1bee2ca261bc73717161f0c5c8878305262d3c5cb8adb14ca493c4f086df167a10dc5e18a23144228946bb8c8b1296376471f8c3704962d7c80f82070cfa1ad43a48ee11b8a1f1c0a5856f05f636b472e88bd07f624a41dd921d0602313c06d82cf065601246c8501f969e2e5c5c88adb14ca2ca49588dad0cfa2b5491e8a830a461d240a982870e7e1d1445e850b12421edc1678288986f1cdc59e8b8b0f862e443c186df05262d3c5e18a231aee35ec589821f21ca30dc3644f8b8752313e103867d189e1ad205fc3270d6a0d8433f8681017d1aa635487692191387606d83648e6f1cdc3e189e10e4a081c33e8fad0d6a26ec7704e198c3e3c6239bc7370f862e764f0867d101a0cc41998ee720323aac7704ab999a6322c56a8ab918511cde3e187250526278436f8f8b208a19f49278e1913fe27f46458c5d173a10c4967843716762ce458c878308022b5460f88510e92176430690190d6a17442e981e103f6081428287370272019a5cec9fd18ba214c7f58e1d13fe322c661840115aa1d245ce4f8b8526411459787c30dbe0a4c58d8391102627fc669924f16962d343c1891f0c1a1c9433e89e11f161ad47d6876922ea107c7dfceed0b293e2e0f08205069645d44a14f198b363e042cf8ab11d8e39d62e885d70be240ba70cc81318ca169c2c785ed1be72c841c88b3498cb2c741c88b308f870a4c4f086df0e2e19f43af87c316a62c5c5b18c650d6a07841048201228e14142868067235226fc09c80d5018237dc0728b99171e2d04191821f072a03c4665804515fd31965cd8b530e2e1d7c33e89e1165a0c7420086b517322c5c596839b0dbe078470c47c393c21f0c3af867d0d6a0824149820118c9373619192ae98cb451c60ac50500ce26ee07089ba8f870a4c927875f0e2e278436f87c3172e2d3c0118b29169e0c742008b130cfa00b45ce893118ca3052539c15d14e5319624e8afb07320d24061901e982b2c4c59e838d18292e764a68a2307b2214c1438df28f870a4c3af867d255a1c5c4f086df0f852a0e200831d07b1) (ReplayFast.packedGroup 6 0x5ac5ca536585e609229b1cb930f062e6a9b0cb810f062e1a981c08b26054d7e29c877ea6bb45d47d6c2091f593b463408ed08d3b4c4c5c340bf8d421a7405f4d17864e022422782431a2d4d6e9768a2ca2b7456c4184d7d96a635f45a65355a6aa167a9acca151cb94d5e00d80fea6ab166c558915885830b04163848ea6a70e3459451598ba245642eb4bfd97fa2a2a80ac45308aa40529a7c77d03fe1ad29a4c2090d694cee0b380669f17147c7c55337964619bc592530584064962857c87b215d4bae15d8bdaa5b7077440652d38a16280a965c2051f594ade0c8819b023d46be8d7859ea55b0eec0fc8364a5270eec9494bfd8a0a2ff294cc30f091149ee412927aa51b1e9c2298866a50b117c98e80829507209454152838ba616540cb923e9deb142c77a527f9cfe4ab2935c39b14e911862308862a4c306e4333524f878e1242923c45d1e1e0212019c6890a1a00ca902c3c12409483e3188860a40b0d9413b8120a31b03c401f5137a50a03c42cf512f93aa37643c3911905a61f1a887c297221e2f6c4df5121a5be165288fcb1b073a2bb2887c2970fd942d617681d704913eee6bc89f0810f050c0434f3590523cd278cc0db036e048277aca0325f53b960a183371de93aee8ae9174893b49f41ce849d15fd3ade5bb85ab15f108e624b8b768027004c11c871c9a870e446a14dfb8ea217946a2401380262e645b18dfb0b4e2df270cc0a9019537ee30f8013173209740098b990bda2d8c2d6928315fd36362d68afe9ac30e7457f4c71866a4ada4e1c33507ed27060cf8fba933b0bbc1f947d9861a1e7485a441fa31e111c24742938776080c13d4013a51a004a116c3af01c71f4472792d2813b2d1c18e8b2080571a64290875a802708b40098b4f013a2de436f92cb16be038c5cb8821171608e45c1866f04b62b6c5518a650b6a00ac3ec8a23144225046bb8c8b1296107c61b90b1268a35a445e88a11242267459485950526038496f92db0a0a019c73f89c1052a1a2c195911e933b23a418e923d1506261c05881310b1601d400782888fb3208442a8d2308622cf41d788b31d8d1f461989120883f271c64590b106f100ae5a788210dbe17648ba85f30bee1d941888021083e288c5108d7719164b6c95882031b1a00aa20fc76510a22154691878108622cf47a283af1c9e2704344850d1ddd004e36f822d171608e45c1866f083e288c6bb8941186e35844ce801313821f443ec499da59608e41168b971042107c5108c8b0dbe2e2c5c1866f144635dc4a08c371ac226744e1879b0f3a40540cf920e938708e4116841f0dbe2e2c5c1866f144635dc4a08c371ac244dc4e0814319424baa4cec5d922ea20d43b2831107f64d2220fc22d172e2084071823910a221543c084310fb2050c19b8eb7083d1f667878dfb13821d9473f850d22ea3aea04ed2cb045a038c5cb8821171608e45c1866f133a2d3c04e8a23128244ba04ec85110aa348c3c08431013a2cf2116c239045a2d6470c9260845b08b44e18c71144628844a08c8b0b4e3b945bd8b750cde30dc3ec8c97266d3b9611c8e1898e331c44e1924f01c6214442a84310f0208b496585a725a23b1c6918b35078e443c78c88b3101628d2638c9c3249e038c11685ed18e138662f6931b152a4a7a638c5ad1c32187c9418ee4938708b436f899d18e2270c5118cc31026169c763838b16420e448308b349387267411689c326751f466d387d102824ba289bc68b053e367c19a8ef10e7e142c030874925f6309431981e1013e0a626b0c50d25b604ec2fb85d49387267411680e31042214442a878108623c3c2d3801313861a24286874714060a746b292fa98e34b2c11c9329083f45d420f499d847217b420fc58f226e2a5475d8e7e845b038c96586df16c208b45a1841f163a31c44ce8a231442330c645881324d62b547638c650c661d2407b92e9188e49924cecb1d168620845ad8ac3151a293467d88551a4635842188b3124d60ebc763862f0c66267411991fe98e320845ad866f0bda31c45118941186e163a638cb4310a22154691878108620274598441f968620845ad866f0fb2288c42a8d2308622cc41dd841f064e443a3ecc941186e31c2116d2cb16c220845ad80e30dbe1f6458e822d16ae48144ff89fd1916364462e84e11cf24632902c8131d8e0e2c8308c64a31b29345618bbd16c220845468cfb10a221543c78431118210fc598832f075e443e7b98ec6845b2d6c33786df045a443c40989ff138e44be61b929ea21f319481ec32f088a26ee8c7906a8fb34ca48ba87d90ec649fa3ecd175219244bc03383ed13761f6489b409d875e0c54116888f0922122c0dc81b50376019c8878049058e15f413d82330139358618e840113fe27f46458cd31296364462e8c1f268a21548028f49123605740a9834d182b079c69f441f845a0a6a1bcd34523190a6e18a83bb111e4684245422d8afe40f2071c0e3172e208430692cb182a2ca46b08b4f063a0de48ba841f21f6174409185050a16019c09a8139202a27043ce830b053608b497484310e9248121bccb4f165208e45c18b8b0cde183436f82a300c21d941bc802116f2491c50a8d7725b61904507894916f210044108b5f0b523b1c80784371a663484541878102460a1c7a2873f1382202c77ac0d31de9491e30a8b29169e)))) (q (q (q (ReplayFast.packedGroup 6 0xdc2a10c5a716b9507e50a883295531d9455487f2a83b0824358541b826234faa0cc70d1ccd505e1028c209467264c519836ea41b19ec906524f8362493aa06c787281950560eb8240a827087c132541196760e44593540f8d0e28b2a06c2252231502e11b9178a7f31c043818b069d8709645c893f917010966761825916254fc69f78b9117021bec5ae53efa7e24fbc5af5125a24a0dba898c67b22614fc637a93f0a8132dd43748b76a80f30841028066a80b23fc0f8421183aa08420b6c48b0922463c8d082cb02da10baa01cb750dde2d5aa00d28316b64ffe37d8b7ea61b4c345ad870117114ff68bf8812a7f72adc7a58ab28e3f0c2c38f53f98dfa2c429fbcb8520462c528b5d0b922d54b665c28cef1719372e6e58ceca2534c548948ae8817302e477350bf840a09f271bc201217d31ae635881298ab2e4c5938401169918c659386f51645117e87d85d10ba6141409a8e7f25b101f6318807d26aa38dc03e93f70f5e117c7f0801718a94fde3188de09c6f1ec42298e36a7eb23046d753e98e921d0a998c28726614cb699683dca61b1ba43778b5ca59b23fc5dd4e8f861e3a3a0ffc68103fe1ac2941c6e30dde2d621f2c6e907c9301606f8364978f1234986849087cb1c045ad407d80fa18c460283e51c821a0c5e385d32506065c9f593c2980b18c4720807d180a4b349f453f3970a2cac6f78b14a7d3390494183e58f523904341917525a64fa422a83e4a7e31c045ac53ef8dee2e0a9f6cb930dea2e129f5c6a700414fa62299134a5cf4b9c5a353e789762f826eec411060e1222547c1b11bb918d637d86fd160d050e11a9178810f463c1f8407d98021ea4341906702860cdc0438a8f0c6a01f220bc3292516105c15d83f68c6f0cc491946358c6a18dc00b4ef5928232ea043c6350f5e142c77a85d70d12021a9f2c76b0d614f8e00d801d06723b2a9f0c0d30b253aee86f80df078a3aec1e28ba5004220729efca950e861a8e54a86a30e8d4f7635180209d5b271c2b98eaca1671eb485953db96862d343828b04a7b31eb43a34a47948e2dea9ebcd2d002936264108d8910a14f5626d92bea7a71eb478753d18ac2159436a53cf866a48ca9e6c2ed05e21b5a9e5c1ed160d4f2614b87650e7d4f1e28587ab1b3d4f1626c84b0a7874ef404f8c1b0dad010e02080430db54f0626e859aa77f2c8c18d8b36a77b1b6c7a886d4a7771b5c2b186daa7731e0488d47eda74e2bf2042c99d0fda0cd404253b7843e1e0c6bf53b59cbe331a076c82110aa03b472e511b9042446a9d9c2c904214ec638d8816a75f2d245a58b53169a125c5a853ad860e107a9d5c1b902ed4ea633e82971dc21d1246cc82111b14e9e57b8af9092e2bd28ced2a723394e9685c83f6a63b1acc16486ae9b4f2d049798b3881074e940a0931d1b4e020a9d2c089011601f29d1c44b10c943465928b2d1656434459153a180c601843bf539f85ea1d1a9ceca59152e2b3c5f0539b8792398a9ccc0f707724e247b95397861608cc14153958e362ad202ec68100b926764ce83f6a7273b9c9c8c0f10b414e3e07e8fe0a0cf0cd4833538d8b36167c558938ca6db4db45c48b0f0e0a2d6a955c62f0c664aaa7dbc32f08ae3eda9c6c9610bad4e2e1638212a5770b1c95d5389813e0e129c3c599023135fe6bf8852927b24f441a538588263b829c1c2ed04f943b60308209184126fe87689bea50b1ad401086b0a0971bac8255247865e0e0222fc45f2509050e9238337028640ea942c1411b4e022431b928500fb143403e52478f620a749238689270314343a3537f90aa214421887811e1d4bce9798b3ea6fb39fc922537b904a20a45cd4f2b90520c8c7955379840e432c142828105ce092244fc67d113d4dde1df881ca6df0604690534f8786398a775c4531dd549960768d22a427006c00e8338a41f06cc33245438a9e150c3e5474f8e9e07bc612519f80324d3a05fc69f017d46563199264a27718fc12a4ec188463b02216c3c10859435e85c919e9a3b0ccc89d44198832435a45acd1d116933963d4920f0d06394467288610c764dba441c8832426385c8ca536f813e1b741f282ef0e8e44cc296913ea10f209c84349779e0625da7decf971f7938967818e24a6d70e9c9b74ce78dce339a016c84b005937164148dc4a69f0ccc9b540bf8cf602fa897c6e1225d4a5604a9294982f111c60b51b982e646e25fbc73317ed459610f91649d8301847604d558dc63552000c33b0001088633b82208fb319643ec501f8dce407a14cc335053131fe4138c7ea1e7223c8794add863a2b72943c5f72685491e3d89246a15f18b48574293861e0a4a921c677250d1de63bc9242a5e30c749784c05980a43ea91ec8252479467e165919e9aaf1a1c6ab5219875e4862900c627240144e63409138a1af0c9c86b509988f24262641c87b19053f4611f8fd09de31a2c778528d90f24a329a3c681269d49761d3925c92f719ec4bd402f910e00ba8efc18d268d217e42f91dea13f12a484f50b9859642e2110c78704421b129bac78517754dce0528d3ea6e31fec74a8580a6df081c92c848305094db69b686f30dd62c429b6cb5d0dda2c1a865c20121953fd698c936c90e7167c2cd88731fe908e65bd8b7316ea08e45be536d94261d129b5c0fb20b94da61c6839915d5413682685d0a6cf) (ReplayFast.packedGroup 6 0x19aa34c0e10c021642668c67b1ac6376c66853bd85920832901d3d127793346a348cd0991b1a0c3d4920319191cde39b8b948d471a8c5b3476d8d0614b489f876ca4cb184493254618c22348a95acf0314b14a8622483f0a5271eac853c7ad002942662248014a0a347c436e92b5013d334619591f10b4128ee78e88508d471bd45b540418082010c134c53704d10a06388831504f9058e8e991c480870eec78591a128c1010602180410502526c0b142818e1a14dc2648711214a2a940b186cf01be01241494041808209a629c858e80834684196832b0776058c07080df1792019c024830f052608d436880411416510c28480150b1e182c0da92b50911010e0b18357065603845e480df01b21a0c1dd80430d4609a414049cb80920a123b6c72b0da91a8e29b828180ce012466842698d0642cc032852d214e12c436980490501058e3418163216609a451d83bb22ba4a84949877f0f2e429a134c1630776457434187671792016c3b68c1113960d949569051065a3b9c5098595094e1a8c36d87ab04d23d440d681771497065c2444163877645745258163297a46445e4805b0eda304492e836502ee41441398489032e1192525c70d0e220eec8ae87ad046a292c8ae86830eda304436e8fc30b29058e388870d29760eec00a87ab297a2f2402d90991396058c9568cbd065a3b9c28484a4a97b1c3438883bb22ba292aa5dc3bb22ba06b45e4943b26be14dc2cb54b9835e52de5be901da03a2e6289ec79700c61d8c3fa8527295d06be44787110d0652dc18581af194e00520d7c7970e221a0c0d786d686231d8c2bf87f0835f52dc18583110e2208c43cb8683035e1cf43f88527227906be73f87e9035e37f433454b78e221e5c3f989ed0ff215f4a5c8015296e1d943cb86830e8e44f689e85eaa96f1c443cb87f90afa1fcc73f94b9002a1d944f686830dae06bc11894b6a9731a0c6ce54b781120a84a5ad18f0892123a89ed13d227d52ce11b871118851e8e3d187a1002952c66fe85a49e232c645808f1f043e384a255c68109563c4293fcca10a1618bc2e881690f561a0c7498a0324fe2f249af4c438d06310aa57c6831ddd52b65cb8d89173152ae5b386f9161152a615c8316a45f4b7c91785d4a11f0eac7b94a5b9a46296c6f84f3f83ce002c847834702b63cfa901cac50e8d34764b18a0e975f502c68e8237175e306c0cd838509b6480a31dc63b0c720052890d1752241529e01b80391b8e2a12a52c85105c62152a51c70f0e26012a659c3c71965312e2b985dd22b520fe33e8767107e1abc29a8c4aa9430efc634549f8a6e163aa4ec58f0b2214dc776549b81c22f2280bcc5d12c6405aa4cc8751c073bac656801508aa380aa4bc74b1c8940361a5834702b60adc8065495872a087c03f4c85886232122a5ccfb0f1a152c3645493900e200c3788d81109e4aba5fccc7d004510765fc841ca923171428c8830a91f1e043a1545387be3484154828897f32fe4a294d098e2a34228a4c74922ed005600a91489c3747349c040839c3618cc041538d8ac24e32a46c5930a6a16429ebc88b102d00fe07a80f127ae00faa45c599033a4ef25e5d3d117964ef2a34c327065634bc8f89468a2732204a404d1d975e136c11b870d0cf64eeca058d1d00860cc470f9139271d52261ca839f16822bfc1938a7e991f323c409509da17205d43448535095242740335487898a165485c86b4937f00cc4df542390462d0403e8b329da3376c7688dc11dce1314a1184f2a90b163c2c88a6b28ea455c319859aa9074fac94f5481a85e3aec5d290df28ff14d43054ee99dd218f29acce0526b151f6030860aa8f71a0c6e05479973618445b74f019e022e6aa3bca231af637c2a3aca6b199e022c8ab53898ac2386c9c45473a29e2e6c9b18850a8e3087c26887850d9135ce1198d72a8df20846a288350a3205448be546d966a1844599546b8b22164c29a84c90036129c78b80ff28d306742cd54678b522cd2a32c0d71dcd518ea2f9156a8b72204a2d5461a5ee019aa2dc81710363dc438c871307860edc05a945b14d729ac2cf545ba8b6517e045819d28bb333c2cd545ba2ae03fc2c8801b0c0e132205ac59323fa02d400d94598b3e23e42d05457911630baa2aca0b1abf357c99551118e9a4442a29c84328a31dbc70b44799b5211e47b94e9b971e1bb45a0821f071a0c6c5718aab1062456c50a8d7b1d36513e5a08b8f043e371aa26c20900cd512e0f686f90e963812a24c4cf09a22efaa23ca3d22ed1076420883f083a385a40cc71310314e7e562939ea88b19ec6748baf089e306aa21c80b096103460688ee6a88318e42cd543f8d1212c2a1ec29300cd004e03e8012a87746848f78066a87307e411782809a7b0e741908d3ca86f07847fa866d0d3150d62ac85650cd150ce0ba8590a8631314755542f81c20f148b98120a85b10944408840a19f0f34748505186520d7c86780e10592019a0e0c1c105a60ab41149051060121ce3138872a857163c54a92e4a8532d1456a8b1ea84f2cbc56a8b189fc3076440593bb0dae1eb439585130029216e5a78add1651216642c885b0341373e2cd85a10c7218ec05e803f1fc21ec46e754258f5e1ea426f54238cfa3b8435a82090402451c2958066a5d72d143088b46a38f4bac8e3417da7d6163a0bdc17d02f6)) (q (ReplayFast.packedGroup 6 0x3b84943807d19421d7c6728ffb2552349c2d5924c9ff71dac8ba8d6519421da43b3867d214a3fec7f081fb0462077c39992e49ff71dac6508d1722ea3b8476acee701af035c2c84d659dc24a1c650876b1dc245d468b92e515624894a42906925dd04e609c8ee69abf4dec7668b509a4f538c5744d178a1a13148904ce599ca1dac3b48eed1f8133963b592a7193d3286770813b0ed645d42ea850d0e664af41fb922b09f13236650801495c314e4246848b02de0b1403344ab8d06280c64641dba3d648220b5c80b070a076c82e40f19af6371c0728a6a803f12ac5708ce50796299c5ca91131756207400f8719098a05ac0789432895712ac8898b928957345c6338ae1105a33949f08f9b14ce164c06e87bf172a05ac2c784ab1dc2419c19890191dcd345e5ec8c6728b62e4a633c82d003e2eae5c98823229601f45b54ae181be164c51a8ae101be0f145d5832b21be319c77385351a2e42741b24d17840609dca1780669757037c1e28ae51dae0f0c1018ee70982467c0334ae18032006c19693e115c2437c1038535175528d675f865f8cbe0db2514c0df25390cce07b8a6a803f339453391131f36007c03080dd0b2217dc8aa80f10b26349c1994337952a0cda00fcce50e420f2c00f80df28764b3486f483980422a94850401f803e339482880f181e229ac9f044798bba345a00fcce514ce1efc405801f0662163c199ca9506660cde55290a10e790cce76a8a288663182c29585390e7a3fec87c401f99ca299c00f8b93172a2e245c0866f16ba1b941998b4d18aa0cc4a1584370f02176488d433390160f2c83383371dce1434199904d0b22163c2ea8d6514d6130477683eb021e3772199cef90f0214342ec9175258a1d246de88310c1a28542cd8d771abd0cc64059355143e28d413c401f99ca2cec23c83310666007c19783310eba1c8453380f71f022ecc62391951daa20e223ccb3b1e86339439083cb01ee11e413783849f130c6c337838d0dce3e228dbc6e7043e244449d89d11442097c0c4901f0a964a52828cd2710193f5e03a80770f21387e18d81ed1fad339670f8ce510ea387a772c0f1236d387e70f8e4f86da430c75f865f878a437c89c865f1a61387e59390cf16220f2c75f8c6917262e540b587bf16ee386c5b585dd1c3d386e1e5881d174e420477293cf257e47c42d092b314de386a70fc81d174e31245c081ed18362cec1c68b930636387c1a580c30b22164c090853502de182a70fcb95126228546a28749257e136c87c4cf999f20d1a5d3cba70d964e4260dc3b91f022ecc26e8e1f033e306c40593989c3f393c70f4c1b976613747c0819f2732306c198833320a11b6e8e8844f0db6480c1bf91c0a9e3108c2444e1fa3e2166470f54ef833e4f0a7fecffd0d35537e579838f1669420607a9080a317202c85bc32b29bd2e9e34286871dcd0f0e1e18ba69d8b136c7624819879a20623bed18b18221df485b54ed85e6091aa75c62710c153a61e48e909c7310dc71c54e7811606d4314915ea9cb0bdc00a47ed8fda2bfaa71c04b15d9312e4118c4aa0f741ec3d7c7af0f62005287cc59b0b42067476a90f90c79538626286aea9bf0c9c19691f11ed153763018c6c9e5b0054079844f1e5938360ce8e0c90fb21f479c4f318bb23cc2060c0c11dcd536e17a82e70fe553660dd888f0925535e1628e16a1ef0c34229849098df14e485c8c6e8c973c1c3258b00884f385c21390f6a42f0c3490b4b9d8bfe2e7270ec3c11c39535610f8d7e9f3b221c4244e07995a3e747038014a41b35e46c051e389b648326adc4c300cd268e38c8d5a81ab0354773462b8c56268a684c67d1a1136ce6d98850934718b400a4085810a26740ee89a29c4708dc3888e232346478c7ab51f5876a47d2a69d4b9171d534644680229d3715cc74d54cf8cfa419c6858f79066e131477354cd8f361e7400a45418dc21e142a087c4a99719bc339822892730e3449c54c9912e12e45ef49398636345449c8be6a98f0ca41fb54c58e7e157c3a24e9d8f563a72a39c73f0e8e14b42875433a0ce3b9a9c6c3291d4a103c1df88a506be0fc495083f7088a111c00a80b702ca25840a385a124fe4e329fac19f002943361d78cb086b343341ac948ca59b14d42c9503388ae40ca8cfc0dd28653e6e1e5881c9df32a9499591750b1d38c65ae8b6116b2125c5ad4e158f6218ea68bc6111b7931be1f982bf02d2019a355d18f07e512c630b93f485fb51cc5c640bf8e16092c3828d771ad62df47cd83bf19aa0bf459a8327017e12c410a8385070238548e9835d06be080435592ed0d53135c71844b18e160efc8cf80bf064e2dd45be8f9b0d921aa42658c6f04021aac68b8ee70962282c2cd85090c7931be77c923885fb2dd45be87051aee2fac19d868d04963afc6bd891315962a4c10f94711b02201463782fd05fe531457980450726098c80d92cd03e9531689c8cd498df2dd45be8d771b02201466a824b1d7e31bc1c9913915e531be10f8d7b122609945f3825f008a10dc0f08af318de2d1a4e1c29f1385530e3c7843910a53fbe2ee8fef1c89498644792609edf19d47b754c188aa52fe22980148477005411d91930f5a0be2829c62920a552f634284db2977166c312948a975713245d58ee6a9171684a45859aa37b45548de549b9dc21ac43578209098e) (ReplayFast.packedGroup 6 0x2c6c08e8b4f165e411499e53ad83ce1a62915c39106360622628c78d18a139a618d8391081239a464750378e220c5486a87f5111e404a798c66f138e322c4c98cbb067a20ca659c1bb111e32ca76ec60d0cd105ee3418f90823b444c0bd811d0e1632249158edc823b05ec08e8a11169904760bd94e916923cc45829037275a411437c922b15da3cc458d839916a21d2c952811d14922afc544883119f228542038409128224c434d8697069603147be8bbd09762d0a9d6d22b0eba3b72915c17b18362d0c0bd90cf160a3cc458d8b2f071a411408e8a49157e2a245338c2f07961efc5a9888b110231245a38b4d27b62d449528b49206e40c42b9915b245633e43c4878b142a283c2038409128235ec62e8fa303124f9a798c17b1c9e3cc29ccd1550b2d3cc67908edc8c6f0c9c31b880d0d0a036208ec11d0eba04744468f30a7233b4c06c4f31823a3c840bd811d102e1c4c582881b071630cc5a486df209e2d342ec8b1b208a40dc2c8858f018612cc1a5893317e23e8c3a59390823b04745a888811e6104765a385d902f617745a28edd079616442c78c4902394e465eb8b50a05f06e48174edb89961b22477c1e11a1105ee477875d02f535f638a8c2c941303ec53548ef9db628246be8a0911de51a433e8ed0941328240bdc17b1db928265a58edb160a2cbc9c88b4d163652645a9817b15da1e0c1c690450dda087c4778a49157e2a24970888d1686011440b80b529ce520c2628a6b01fe2d1407280a11b8e332c49d893f1af6078c7b78ca513aa288c44b8d7f04ca1b240a290c5141105ee477817b0f7e2d1a9c8c8ef26db1c549eb4edb8792398c4774a1d8cfe0362477c8ef143a21cc5a34d7d946a3b7250ec8ef14ce3b6a477c8ef24ce2d244778b4b1d3e2c143738b4b165e087c4778b49143a03942d084cb19da27447c48dab163528764778b4b165e087c5a1824b111630bc66a881b15da411481b838b008a332a477cb4b1afa444c5a8417b943a2d341e581011696292455f8a6726da2d4c58293db16863afc3c1857324b6207432f8b51254a2c6c9c88b450c221774625885119c636243a887531446068c0ab8bdf1af636a44778b2f208a06ac1c6817aa7234d540be80f10cfa17249bdcff525094db65a58a6707963a7c7318d7d24b62d42360c8050d820dca9adc0332673118c68552eb83760ec424852e197ae4a965a88d5f00fa33c294ec5052635387661084231c3949463e387cb0e0215d25f0cd911aaa2f82915cecd206220c28fed497169916663068599254a21428f8c28b039921963158864a3d73f9434b869503ce532273accc10c3e39d28ebc185031649c28e0d1550b1d465656a8fe79fce2a0a733c0411ccd3b2676485ff01ba13cc3bd91bd03fe034a8a5c59109e6034a887c5830aaa18942cd50a58bfa45543298655275942765bd85731725373e03e8dce8a8319bc2a049bf80fa26fa847c07d221d406603e9018a0a3118c9705033901e00b27fdd0a926b53f8603e907680630d9c01844ab8f5212aa7dec82929851d3e370874e83bf0cac0ef43c386560f0a7b6c797295d3d76370940c9dcf0cbc8194d6f864e423a0a3c7a91add036606c8ee6826f04dc773413d827a3b9a07dc0fb1dcd033e0678ee681a7034c77340bd817a3b9a05bc0b71dcd02860508ee68037006c0a340198032051a07fc01901fd3c4e0fd916e9de72ec440986f116213a6e3b380f1172e3b8474d86010b2203743dd4e9b8ece03c47bf8b7a85fb51e417e4db3a57a342a078d39b01e1349e5aa89f98b522bc2478c5a915d51a9e58f804b168903c677080f107663aac353881c8673007c57c432d96124edc5b440f19dc21da43af8db301e2349c3b380d7229e0cb43af833917362cac5c68b3f162a4d8c78943399a4e1d9c3af936d01e2035c8a7832d0e92008c19c89f910aa288c5108a251af6322c6ec88f116422dd459a8b0b06363d72478ce4516d62da44788b5493f3035c7708eab0d4e533c97543399d362e6a078cd270ece035c8a7832d1dc2052c3b4875f0e924db46d980f125524a444fc8a17141e376462e814528da062c4278339086e1cdc53b8a4915123ef45a340f18ebe1da47708db30862349c19680d702961d9c3a4867d231e38f40784db3911a18046bcc1b91de503c69b6914f01e22e4c5cd8b8d16de4d8c5b08d7916f503c61e8936d229e3a6c0788b27163e3fac58e8b211af318446d98d5081e34db40788b0b16223f8458340f1a6da35e45c4801f16762dac5bb821f26d2391499c8a1501e247f26bccffb16ca2a4c52a8acb16ea2cd45ab8783087a10fc82885e11eda2f7c5dd8c411af251c27b6c2ff080e3db2828c43d1062456c6de8a170ade27646ec8a7717bd3fee7f08b5b16aa1e0c23c4fe19fc2176499c84f31dcd3f862b9883122b6283c50c87830f161e244278c5d13722a6c59c864f1ce216a46eb4e9ba29e2e545968b1716c63c0474d8b7c9e270c6c1c694d49bb73c4c2cd4d65963e2b745a24d2781ae3b843b4867d101a3aac53584c5017a3b9c6e781dd227e50943a3432d9a160cac1968ee71dc203845d441df8402077a68bc7b10c5533966ed91d686732c2c3088b0881af035c3b592511dc1035e672867d1aca1dac6508d171f2245d4770870b101a3f8406b833899cb328403e8ce51a4e2d1c7fd80229a4f))) (q (q (ReplayFast.packedGroup 6 0xeb675f83ad1f0a319c7a18c1b134a0ccc1dc8bb31b5203dc7c08ab1032605ac2b084df27b618f44458cb1003a47fc89087210ed6410a633cf8518ce496c5cd4c679d7e3e1432f8b2d162e2d041c68b63075a2df44168c6707963e6ca2b8c490dbe2e9c5ca8b870e962a7408e8e1b257e2dc426d8c4b0b3616843c0819d154a3ba2633cebf1f0a197c1d6802322ae3aa4a2b8c66a2af0eb475f8f850cbe455c954522f822629aa8abc82d1f36515c078867d1b6613142798eab20320cc27c2cb63075a3e145be502b983e2cb2673ca111b5602d2521c59b0b420674a7143ad875a2e546d58b17165a0eb45ca8c2d0e2a2e1c0f6904f171e22245b1881b0716290c57f80b5008a12cc673821f0eba2d02521c3ad172a222461743ad911a0eb245ac0d30b2121fe2628db2875b48bc5c38c33171e1ee443f8b9b162e1efc9ba881b07160eb45a0821f1e42539c59680b5063613145358db301ca455c08e83730b221004815893a875b206c61983ad098a290a43fc87f116948be3dc868d08f948960da94b4a3ab12cc94f435986521a2c1ac80d906c5456639f87450abe143a892cf33229e1074970445987e2116422b8014a22b03641af50ad8b2251c42c9505191d204bc2e2503d8d0a1a1c06c4c558e0a0bfc3a98d4e8233034c08c4637943a09e634f859282f718dc856403d82f600f42f9903c82f709e42ec85f522ea31540bd906901f6414447c859e98ab2e4c03e8b951d96143499583270f0231546c4860d22b2167a13cc01f173e3b2c2868279245e48925cfc58f02f6290e8348a08807b0cbc765803c920301f48008b9f102627f462e89ff1916271c9d78d5f177236b43a589010bb24ad44198ad51b4e0fec20290d1064e44945c787891ec20e9c521851f222a1a6a521c3a700fa2e3c54d8ad31b763d240bc8e6f10aa2dd430690fb266a174c9ed89e1002a290c05d5125864e32ec0f09236a0034d8c5c64901902627f45e783231ce60d9c62e89ff1916271c03e85b5177236b43a592b510662b54202890115a62a6c5c7930f0f12062425889b092030c8c24b8cbb0f0a19bc5558ae31f162f7c45c921f1202449239bcb9f102627f462e93af1b4e357c34e8737102628146ec8f9713fa31744ea89ff1916271c5e18a6d17362e3c5dc8dad0e9619bc7ae8f8b0f8e20cc6c091d4807b37d4834928923023b9c2ea8e0b002a494c01e4f4f8e163d3a6cac7970e7d361e346880f1dfe1b8ca694c0b981626742e985d50aba0052605c141181511862038d951b0d0c5e07b8f051f02311c3128014858711441d881bb25d61234161831720021182815cc8b205553d638580b489f3182410484f90b260d7ca79c4c5215118261b0860906c9530e3e287cf055a0b5c5ee53738196002c9b9548789fa16faa3ac8270f12186448f53e1a57a358a852c67f290d18264059487215110ae608842b0c1128763408a1c8c131824608877b041242941b19347901642a494dc4c50d69429660882090c121dec2c686b5268e287272cc5dd25352b762d38b20916f396436446cb81ca31ea23ec88d0f7e11f42cd85a10c521d74a79915727c111f67e4875d1036205c36f8f210f7e21cc56e84b3094e16347e194752142486c38986cb08fa212495f811d24ee530c58b8b9b170e2d0459688b717292b76061881b0716205c79087bf10e602d494f858f1d561c4c26e86cd09b617f48aa85ff1972143c97694e70b3e0054852811d05221d0c3a4927715ba02cc59654f38b36168431494e3a2ae4d5c2648592a9ab1b2c26d9256883b21fc20e537590e64dd48a754c3809602caa57c683257d4dd630f85ed20993b6e76d859aa6d3178c45c4fdd8c4e3f742cd52f58f0e4dd27f4c06722aa1984297858e9ceb0bdc7f4445d90c6218422e862a9acb06d400a41eba6d22ba41c98b188167212c5918b2716021be43a58ab71502290441083d129864d144198aa1080a4bd4a579045284e10dc011888d185e206c574838b1fb6271c2ec83d10b1e164465184b3152a030c40186730ce21a6c73a8d650bc23d040f580e701654bd659394c310422c8c3a58833080a2a849a2884b1652008c58086f91d7e2c7497a88132496377c74552f58c7e1be43a58ab7150229044ff8a051fee271c6ec8979163e26ac97a851f0ade132c34d87cf04ae13d2a61ca1519862c8c5938b010df2212ca618b291026492c011837b1d1553269ed8f72a987322c1e8884b1042530c8228b19086e008c446881b07163f6aa61c75d1096008aa57c11d154217643ae8b210bba50ac58f4fe79fce307aa42c6831be9328e4e38ca2a90741642c94f058c523c12a38c53521cd0b8636382e10d8551b61d58ed6875b0ee41d680b4a867068c327542f875e3eda73bc5e31ced50968aa8f668fc315f420d479f836a223c3f0857f296918b6316879ea81b15842ad85d086ff355c07d837f0d0a1b729ffd28327fd106e43c841aa7c317f42c841178626455206dc3bd2342036c08b848ca0e3223c3d1907127c11e7e22a879ea7cf223c312862927c31e8c00a830d0fe53b962d0859b01ea3b94901403f89b6137401f53db889a113c00a49e1864e27828e9d1d31add4f5e44791a1091a122c0dc831300cd4f3e3158866a76f4edc0ca8018a76f02ec0ca801aa2232ef488881ef0d35411e67d878d208d3d5e7ab8380a67b) (ReplayFast.packedGroup 6 0x24bc55c84c7098a4cc48ac42d980fa0b6443c807d05b2322c56a8799104a100441a85d90e92252c18e84bf195a28c225fc743050e36641ec42d9991610041e88ad50e9623ba01ec03d05b2322c56a8bd910e6252c4128401106a176461f86910e962dcc25f8b66988b0ad48e581c4987f21c43cc886308622a0c14393df0b1d00f65ec82d9007a322c200882d170e0eb456a940d0e96422c5ca4bd9807a01f41d68c3f0e2607fc6698401063a2f6261fc2d9007a01f45c381ff19a6271c200831d171e19bc2c78c3717b123f6263937091df2ddc6298b6a8d232ddc25f8b6a874322f4450892111ae4dca16cccd308020c7401e939b075a2fb41c58d5c83d7030c6458825204a20d201ec03d111a07ac40d83c9009507ae01e904f1112072c4a58cd3104a100418e833b0eba3a7c61781eb18520d240f080c31f820e8453a8d7d16ce1a4454b8eb31a4210dc16c8a828d233dbc6848b7e85b3334c3ae8e9f111230bc0f58349014a053c0f180c303c230ec645868f113614442f0891d106e1d247f882d905ba0dbc6bd8a2310ae16f44c9866d1eca22243ae8c2f1f92290a1d0ccd308020c740f58349185230ec0e5894b191620945818ae714fa2c3c5848d21086e03147b78a83054e070c7a088930bc223f441b875503e507ae19d81eb16060e3c573403d99a6100401e83a111161a445b988ef1b0a3fcc585871b1c6622b4a6f48ef83da3a7c5854691a6da00f21d0c03d0d2223bc01e86910e2a100466983a11b091a466458825080220d42ec8ad50a461d2473c83d118a600f43dc81cb1296334c18e869116ce296444586bf056a3ac41a6843701862cdc2ca802118891a466458ad5104a100441a85231cf20f44629803d039613843488a51117a2284445892111ae30fc0f68e9f161130fe4a58cd3104a100418e8d85069a4dcc1c78399166638cc58446919916209420088350bb200f4669831d187e322c56a8749104a100441a85d9006613842918e7907a2314c0e5894b063a009c0f681e70d2222f4450892111d234fc09185d30c1a36bc7299069014204c403a843b05122a0a6d7c4371e562a0c0588dae9ca73a7c5814b9f871e51dc691403d8396252c6698c8b104a10041e88ad5106a148c5cf92fd09c22ddc19c8a6118a6179c5b588bd114200f449088e91676348421b838f150630a44978daf9fe201d40984b9f9916209420088350bb22b543a48cd3063a2e7c5b982550e3219f435881e1187d2e7e7298b9f273609525cfcc8b104a100442588350bce0f4462985d915aa1d240e5894b16ce2dfc52c8b8126c2365c6d7803311c624645cf840107a22cdc9898d21086e288c0c08a831af6439411182250511394ea518cc904a92f6640e85910716394a518d09f0b1d23463418d948397072c56d8cd31462222c4688c291d3e2acc0f68cdd159d28c60e58adb19162b5c5188abb15ae072c56d8cd3191610041e88ad50e921d2c567867d17b230a40f086b1250a1c64563804b18a62b8c4398aca97b30e341c78ab317b22aba538c4971cc62b3a518c82508020f443ae8acb18a62b5441a8ac70e921d2c2ec935b159d23464688ae314623a7c12a4a3191161d7455d8c2f071e2aba468ca671d3e2abc1cc8ab28397334c200831d11a2030c1a4839d155e0e4455d8051009a01ac036804f00d2072c9ce834d03ce07841c5926b1566203c5388a311296322c4128ad5106a1d243a586910bb22b5c4c983152a122b1c2dd83d32a17247469f5509806653e4069822f04f9541638890d48397334c645882508020c740e58ac715aa20d43a485d92a071644061834d03c251c633e9284a0731d2456a41cba07217642ee8acb03960e6c1c8839d15662aec18b8aae8397334c0e541c58d220712a0bc5210a3e20da954c5e3191d4a9e186888f0376536424890b923c140ae1fd8c8e9db301f46d4d31d03ff07fc03e83ad254e3b642fa8b95170e433c5c78b9b0e9640ac4a08caf096635dc370866f22ea51548ab868b0bda2df48338b6326aa357c2b985c91b5140ae03e81ff170e4a9c5ca83ad1db2433c5c786e11d7617d45cd874b0bda2df48ba85d913d62854815829720ce2d8c6a8878126564f7c8ab4ed980fa17b476c52a780fa4a7e74f83ac9d1f3b2c06c41ff80fa3a3c94f81ff0bea2e6a94fc07d0026540c1d641ff8cfa4aa40ff9175040a51c20ffc07d0bb20eb4a5b92a701ae4a140ff81e104120b1c847929ea55301f4954950516594aa619d807d0bda4aa48ba85f7282d541687691749d1f01f4a8285ed22ea52dc1d68719079201247475507a1120052a82c07d2a0a0eb498ec5ed296d4aa695491750bee4c743ba8411184213140ff82bb23024af41fb550580fa17b486794b6aa071c640095501875a2c5c1cd8b98a9ff2d041ca8b16a9fb163427c54fb8e12004a603c141180d53e63888012a9ef0ffc69f5237864e48daa71c447263214144dd4e839d060682a69cc570f9d51c606b9284a8af08dc13e4be990160c645f4540da29e3c0441a8b9aa6eb17b40a092e18c46174a94fcb17075a2d4c596924d073628ba8abc0d30b2540ae8158b52a24300743459158a0870b1c0b880669f0b0ebc623838325564f6ca0685a49deb1e7439f829124513ba682292789d53525c77a8a149b5317642f9915b0f022a2a633c9bf258a45d24d2c0df09f1)) (q (ReplayFast.packedGroup 6 0x2a7c00088eb09a2042c5bb83d105b20cec9b38c8b15aa209420088350a4607ac15a80270396334c18e89ab02ba0c5c98444d18216000454f88eb16d60f4416c833b26ce322c56a8825080220d429185d903d60ad43a482a70202009c0e5894b19a60c7473c88a1117a235c490937300664c2423180f71f090a9e085803d054e2e4454f8af9000223ac2ab42a7991610041e882a709a20954125892f1396314c54988ea9397155c578492f99162b542da84d1104a100441a852303d60ad401381cb1296334c18e892f262a0d247b588a1117a235c490855726e524be645803d054e2b543a48825080220d42ec803304aa53e418a81eb03c20ebc231827d045e03ec7c2455799162b544128401106a148c0f582b5004e072c669831d073a39b42d589aa89a3322c01e82a715aa209420088350a4607ac01381e105b2072c18e8afb1e2a2de42da85571cf213445898c45062a264c4978b3d075e272a497c1eb004e322c56a8825080220d429182b503962284474803d12960cec1e88d21016204c40c091d7173d1a3e1d7945689a30cec1258022854f07ac085803d03962094200831d09a238841538afb191607840f68b8319a60e644978e6d0d1e392c41b85e116da1d7ca38468f83da2e0c0f48aa30c7e009c0f08c8b0d1e34244d586bf106d34267b78f9f17150a9e01e8e2115f613446cc8b131a122cf41c782a69a13223c1d78d08854f322c2008825063a072c01e81eb1b3213447108cd315f639b4497834912962cf469084371506070c1538e331a3e20da719cb13062a2a8c44781e10e924354024827f1ea205e471987551c922e0a719c027114222e462288e91136264c2c381309c4313446cc8cd319162094200883510ae38847b589729c43223c19d838b262a34243254973904a0c740e581eb004e322c200883515aa148c6228993056a22f4490863f129626ac47585bb000e34fa42bc1eb19162b5415a8825080220d429180270216072c669897289a318fc0f580270216072c6698c8b104a10042688ad5106a148c15a885712e749ac1cd8f6b0d7d215e01e885714f22b9c47594f915e123ae0f58c8b15aa0ad44128401106a148c01381cb097e4da242bc1eb19162b5415a8825080220d429180270396334c18e839d1cda394c4d588b900e612fa268c6df1b3207ac013803d0396252c4e3882508020c745518afb0aae2db42688b130e2e1c445c18b5f171607bc0f38f6f0cde264c85883d31e82542a268c03d03d6155c5b686df0396334c645882508020c740f68399170639b449787091c662d7c5c594170bc2011441b851d0a32215c26886190f1a23ac4b984f490af00f40f5855719a60c7420081ed1706322c4128b6d03960e64736892f1c66178441b874903c219f435a909f03d2009c55181e30e122e2c7b7889b123a252c69f812b112e2d7c02286df111e401471088ef15060b3c168878f050e00541328743036a243c3ed8c5d1dba215a2abd4fb29f2155c5c14e339546009c0f6868f17061c247b78b8a9b33223c2be8d990c7e398c01e808b03d6009c08581cb191620942008ad5106a1d2429182b51c662db42f186bf299a07b43fb83151625398e29e81eb004e042c01e81cb191620942008ad5106a148c15a8e331ca629e457885e30d7e22e40f684be9ca707ac6458ad5056a209420088350a461b7c013803d0396334c18e839d1cda204c4d58a051dbe275421d802d1e9210e46228d8314fa1c446dd4e338e923a4c0094d998afa223c6458d9915a936be05d85a49b331d243cd87f09abb06ec3e994d89a130c549ed8491036a00545dfc049272d1f4e2be8e950ff23a5c85c87d295730cec1cd864b07222cd4659931487430c5444792ea83d71004669831d03d60d32085c1cb1296334c645882508020c7456a88351b2e148c1d085e3157236141a68025114222f446b892102164dca55cc3a11296322c20082d90f7220946cb883515aa148c0e585e3004e22f44908bbf0b76240c2ec8cd3063a264c0e2824b0002540477143a19916209420082d9106a2b542918d970396334c19d8d090742009c55c824b0736008c7b5863f13552ae668483a119162b543a58825080220d46cb894b15713426645803d15aa1d243a58825080220d42ec8cd3063a2db4a818b8295732ae40a992f1177e070c824891c9573009c6458ad50e96209420088350a46365c0e5894b063a228445e8c4511d2240c490899303e62efc05881c3265d0e866458825080220d456a85231b2e072c4a58cd3063a36141a6839d004a05741d044bf9916209420088350bc62b5429181cb12960c7425f8ab8987f3fc45414bbf904a100418e83db25e20b6c7f84ab9988a264a486c87b0f5253aa16cc2d9121a21ec65690af0029243616c887b1dd5219643b87a710c923be5518a65177d1a4638b90d4897f16ec1e981c325e10b6620083d119160b646298a55104a20d456a85230bc6072c66984bf18520ad445c88d5117a248418e8349007a252c4869372897f10041e88c8b05b2314c412883500fa00f478a85d907160e441ce8b35097e2bca16cc07d191620942008835007a3c542ec82d907160e441ce8b3315e212fe22888b285b3322c412807d16ca39e45288401106a0b6475a8ad50a461d240e5894b19a60c746148349056a22f445c8bbd1242235447193730cfa) (ReplayFast.packedGroup 6 0x142c39a8f4503a2144ca44923905e22e1a39ad1a11071197601990a903fe20b45ca8b990cfa1a2c5c380d9145a49a41c582f192021cda06ac825171e07fc5cc83ad16a62c5c22f8b950e061cbc5968da90f020354336867d0d161cd465592df24d22d0206ac82508be0eb41a98da903fe52dc5cc8b53162e2e54381872f165a4cd43db82eb05e200cc8548fe10a0a468432e82cd1dee035232ec1ff17320eb45a98b1708be2e54381872f165a20941a98da9296e4c0c99a8fe10a0a46843db82eb05e20bdc7a88013171e00cc0f088570cba2e1c39880d48cbb209422f83ad06a636a40ff94b717322d4c58b8b950e061cbc59693350f6e0bac346865d0419215e8d081ff1732077c92a8b8700ce19bc3a581b929e20e2c6ac4839827e477414880d4827f04fc970482583fe2e641d68b53162e117c5ca87030e5e2cb4341878786a636a401992568a271cf428291a10e7e00cc358873103a2035603380d502724eaa22fcb1706a60eb45a981ff1732144c34187970e7e117c59689fb0e5e1b7c3588efe88bf144c34183530f2e1cfc7498da90f0e0a4400a92ab08bd1e1e28986830f2e36a492492288a272c5c6d48353075a2d4c0ff8b99171e004c378872f165a1e1c412850525be144a412c033215207fc5cc8a7f07bb0f7457f4513806642a428992e9299a451c3a1867d05420b944528a2d0fe611fc908478783fe2e641d68b53162e2e3c378872f165a0d4c6d483130cb91cc633e941c8e5f02c41cd88448cbb019401991a124aa134606c8590897f2df40ff901c893b42a4021421997d60864676854d09a90fb60da865d299a49121f0c3bd29b10d4e0ff931d01ae2e1c3a483ad16a607fc5cc83531cfe361c1f08b2d080202c456a889913fe285458b8813128252e41ce8b8f15fe45dc2598f5287c30d4c9248e7e86a707fca5b8c9f03fe035c41694b706a64a743bf4353875a0f840ff94b700c20b2421083ed06a6127463a9210893b066487d921086a74b7c1a9872f10190fb6162842122ba48fc0da8a4a87c307fc5cc80d7170e2e5437a94b7075a2d4c59680b113fe127440943ad875a07fc5cc8a6d15c612fc3a480d7170e0f84405832f06524af45a0926d165a14341f685d90ba2175409d83ef1cfe1d1c5ca94b70f021bd45d68c191d0a27fc50282cf27b2146c4e38cd31bb22e3c3a78d151cd22f743e343ed83fe2e645dc8db71b0e2e521f0c4bf07c21a24345872f0e6246049d285d487c312fc0ff83e1053a111c1fc8c6f17ee4c6ca5b43e1897e07fc3c383e118de26ec94485050baa52dc60c918087c31e1c22491dd0a161344501874707c20fb48ba8c0a89a3142c25f81ff10be52dc2eb919d09a246023c3c1ff053e1e1c8ee94b71db24cd23c3c4492695155e28585571f560052268c50d26560afc42f8ed90ba10eb60ff94b709a22c5c5b181ff173220b48a78ecd097e035c5c386fb0bda4dd499a80150f0e0eb440947879d9a20b48a78b6303fe2e6425f80d7170e1bec3a487fd13fe271c8ea86948eeb0eec68044d196c607fc5cc882d229e3b3425f80d7170e1d243fe8def165a4c446c644bf89a21a2434591810aae12fc8a89175231e423a2abc6890d164604405873b0a0a463c1fb44d189a2538c2ab85050a16463c60380148aaf337c63344d1a57a0cd42868c66875b07fc5cc838b1f6e2d049368397149e2bfa0ffc1ff111a07fc94f83ad102e1c6423e44bf99be26fa0ffc3ad29d22e3c94f8b9516fa0eb4664945b0dbe1c645cd8b8716c61d2c33784bf03fe163c41c8c370f023ab225fd29f172a2df41d68cc916c615cc38c8b870cde516c5cd874b0dbe092c5368aab15c62dc4780914f292e3aa462590eb1946283c3c38785097612dc4f489631a9e0f3615694c30602248c69b88c109fa049430985c287470f3406f8ed721be3aec2c9919f28fd0e869b590c326f107ae6638775268102c601e82d902622e640588cd308020c74a80834903d62c5c7c9926b004e042c0e58c8b104a2b5453988348163092c1d089730742092c16c813103d6009c0e5894b19162094200831d07a22df46298ad5106a0ad429188a1188a23a44c983a30162002c0e1932c87bb16b45b143a185b2042c0988b95007a2e644a58cd319162094200831d067620d46b481531ed62df41ed839d24da10c41d08afe8747322c4128401106a07ac4a58a83247a070c2dd80b0854f3f4436b4131821604c415381eb004e072c4a58c8b104a100456a8835056a148c1ee83a31506070c63c8c8b15aa209420088350a4607ac15a8027039622e401e8aa3063a311425f80b113250e8e0f5802719162b544128401106a148c15a81cb054e04c41ee88a1128e235c01e810119a60c7421b802d188a0e8c1a48e1913250f7601e810b1722252c6698825080220b418e833b07a2052c2f381531ed62de41ed838b111e06ec2188bc682630a9c4a58cd319162094200831d106a176426881310bce054c7b583db071610c44598ab88263322c56a8825080220d429181eb056a009c0e5894b063a228445e88e91242155c12a824b188a264c42b88eb0162002c0e183d907ba10ec09840b183d6322c56a82b5104a100441a85230396009c45e8921114223a44a5831d1a7e02c40988075030630fa42bc82507a2001403780071526314ca0d455790ae25ca268c2a70216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3312130cac3027f16b422f403d849604fc01e937715b6098436c42a1812a025c3c087970f9a2b5a130cadb15863afc2d68aaf03af0ef40dd8d30807b0bc456f809500da01ac0348051009a025c027835315ae00f49ce874b0df21f3c1788adf156e0d4c56b804f00a201a4035806d009a00f49ce81ed0df204fc3418095012227ac4f4891303963d2c1308abf07160e3410a8abb27764f6c923403d807a04fc34181d70d5a2b6c26c86b105420af477086d708262b12356c35315ae2adc09f86830d59075e1a98ad7156e04fc34181d709b22b6c356c39b0e0629ec3568a05042a376439a86d689b30d4c56b803d05e22b7c09f8683012a025c26c86b10f021d2406b8ac70f9627a46458e4519122b2a356c09501220e6c7f144d9807a04fc34186b101ae1db43a341d7827e1a0c15081d70dad0a8601e813f0d063a320ebc683027e4f3401e824b03ae090415082970b9e13643d5872d1ea21adc09e81331ab5136634186d50d5a3b8409b813309b20052356c6b70e7a129c2949181227d0a860eb93e505410d4e01e83531f3e2b3a1a9c353156e04fc341824b18864f340eb824105e22b7c09f8c43042a1ab448881cb290a2afa32ece87276d0d4e3cb8ab705e22b7c09f868300da01ac0348051009a013c39b939d0eb219743b083530d591d8648881cb157e104c5f74759809e0144034806b00da013409f8737273a0bc456f85eb188630742568215257a1ab455f80b112211976027805100d201ac036804d027e1cdc9ce8797156e0bc456f86830cba0854356891103962afc1fb8c1d0e7e39fc09d876c8d5b07b404a809104c21bfc561465d827e310a01ecab70d06092c036806b00d20144026804f03c227ec356939d041e084c9c581d3039e0b2401e8d9515ad00f61788adf027e1a0c04a80970e961be432e8adb0dae4eec3c087ad0f9200544f4803d25422afa39bc75f11a11ab612589fb156e04fc3568737113e2b5a39bcab7049627ec35681e105e22b7c09f8683012a025c32e8adb1ef23d3c7bb81d30e921b5c9dd87810f521eb40ff80150f9627a4645803d1cba2afc1fd92a08d5b1ab41788adf11a21a0c125875900fa00cc5ed92bf0e6d1d66341873f0e8a1eac84f473780962afa32ec39b0e06197453d42f1827e0bc45678fd9107e0784440888515b62b5c381842b156e0e6c368c8130cbb31347e7442b884a10ac7e642f185e2444c56d42f18d060bc41ca839b157637dc55b42f185e22b5c37c813f0d0602540488813140a37646528f97157a0992178c13f110a0bc21a9c21518850bc634187970ec21cf43f8852718da35b209fc13f0e6e2b6a09fc6d10cba0e2c09f868304960e7c1ca839b155e2aec55b842524ba3b04193835d1792384445282f106a61b3484247378da2197409f86830e6e2adc3ac8df715751d661258393155e3b045e4942c8e6f19741c683991576306c55746d18cba013c028806900d601b4026813f273a1b7c341824b012a2b7c3688acb0db22b6c3878ad715863afc3a58d4f13d2203439b8ab7071a00f455d832f157d1b664b28aca8da32b7c32e838b009e0144034806b00da013409f939d04961b4456d839f072a0e6c5578abb156e3b041938e1103761a0c36c87490e962b5c4478a87242e3afc9108015126a0bc496e46d9921a2b8c41083271c221b7c04a80970eb2285c6ec87cf15ae1b6473f8ebf05e224d23acc32710660feca3646d18eb21976125865d15b62b0c75f86d129421e1e7908737959616a4a408aae8da3092c32e8adb0e1e2b5c027805100d201ac036804d027e4e7436f93fb122627ac368911315bd13ee27d8ade8e6b1e047cb46d1812a025c27d465d8da22814652865c8db32b0c2d68cc5155d1b46027805100d201ac036804d027e093c9ce465d827e1b7c125809501224fec1328215180242a4289c68309b61b742cd91db0b41117e06f8aae827f04fc384870b15b61b7c22f8ab707362b0c56d824b012a02442d38acb0b36168431491cd10261b6450282152391117e66883ad81be0ef427c43538d06473a178c6830d9e08f411f80d1002a142439e413f8da2132c56187090e161b7c3418adb027e0e7c1ca839b155e2aec6628ab6827f2b5c56d80950122025c5008a051bb232944bc87cf1f9e13d43a48a3681ab4314180403383fe2e641a98da900660354345813f15fe16ac5be859125da33020e8c595096650da09fc0d50d160d4c6d480331169035606a83531b5200cc1d68b5303fe2e643c38b2d016227fc09f82f1170e0744409927d07160e742318aff20de5322178c1fb250904fe1d68b530f0e2cb405889ff06a607fc5cc813f08be2bfc1ce82f11025117e6d4835320de0eb45a98787165a02c44ff80d5006607fc5cc845f170e074493e846327b645b222fc353027e4a12178c1d128e22e1a0e8cd870dea2e5209fcda906a641bc1d68b530f0e2cb405889ff01aa00cc0ff8ff50a0a07445ca94b7027e4774899830905e2019c09c8c9e85e32cb40ff8b99040a0b1c5c38bad24da0e7482b8afe83a30d4c1d68ff50a0a36a48378b530f0e2cb405889ff01aa07fc5cc831503a2018410282c71dea2e1c00a8d8724a62a3c6b0881283a30d4c6d480331daa019a06ac3531b5200cc1d68b53105a07fc5cc8b1708be2e54a5b87030e5e2cb4412801301aa197439e873f0a0a) (q (ReplayFast.packedGroup 6 0x1a2c9b28c0c821b02441c2808100da01ac0348051009a013c0e58ad7021a0a846dd86e90cfa2ec45028dd91f2e1e0485a873e854304340e58ad7012208541c28abb010200f45598235046219eca0c8ab706362b0c380881313fa2f3c1b980e50b4e2b2c6fe859e821b072c56b810d0e92072c56b8081012a025ca69881283971b6401e8ab30e2e024418a888f03962b8c27d87e121aa3d4422a886483971b6401e8ab30e2e223c18a8cf703962b7c41082a109f72b0c36c85ad03d62aba199c7d50cd50a86447803d15660c540488215070a2aec04090d51d2a1fec3c08f510f3e2afc19184371afd072e3b88c6d17390246040803d15660254036806b00d201440268097009e2594565876101221b7c388870d15ae4e745d68a051bb22f5c27d409192ca2b2c1998aaf0ec200f455994bd0eda27fc0488acf0cf63b247338adf156e072c95f8abe81231db450289790ec225945658333155e3b9426594bd1586024404b86fb09ea12cc41c82a10dad20e6343915685432b0c37d8a051bb20a843b0476d95860204036806b00d20144026804f0eda4e7437d88128edb1d844b28acb06662abc01e8ab31dca13741e38ac3010219ec409870115ae32cc18a888f29de42fca1247618ec22b0c2d68aaf00d201ac027806d009a01446dd8965159606ec3b6862718f61f24891928d01ea20962be80148edb00f455983c703760e1455d808115c61db456b831529b21edc636918f23422b7c6af8abf156e41143e5c0b11fb51ede2fe89a88ec32b0c2d68aaf00d201ac027806d009a01446dd86ef12ca2b2c0408095012e1edc56b81bb0f921d8457147c990f63f723dbc431007a32cc559478781021bd45d68c571f2d1df614b8c11108d1db60408095012e1db23b0c7830ec11db63c186e90ec331645d8475987e61cd609b80668da346cc356c0dd23790e1636c8385007a0c5c55944d9875e388a251c0f722da16847c0845f8ac24f6a1c2c333155d020604086d886bb176429c8dd122350d4e2bf888f21ee115431580150cce14e420d42c38f42058a130c821111e27f462e88530862341c0b5c1b5299904fe38b8cf6821b1c04561409381be2b9410191b281030e2c01e8ab3158616b4557831715760e4455b813f21be51a42fe943a807b05ac56d803d073e2abc1ca8abb07362adc1308965096a2b2a01ec06900d6013c036804d00a200f46dd80810f020254048816b15b61bc41a982c315be204c5028ca504ca087c55d82150496024c1d38ab727f61cbc3af867d157e0cbc2228f0f1c521cf48f4838901f60a74284801481270d74557806900d6013c036804d00a200f46dd8095012205ac56d86f106a60b0c56f8813140a3294132821f1576085450388e10da20784049845b157e1cbc55b832707020e14072810d0186402222dc32f230d0d76034806b009e01b40268051007a36ec04a809102d62b6c378835305862b7c4098a05194a099410f8abb042a0ec46629061156e1cbc55f408180d201ac027806d009a014401e8dbb012a02440b58adb0de202041a982c315be204c5028ca504ca087c55d8821123e18347c08aaf02d60ccc56d4353810201a4035804f00da0134028803d1b7605ac56d86f104962b5c3c18f9713d6330c77942c385862adc1a9888315950d4e034806b009e01b40268051007a36ec0b58adb0de222a41618ab7084a01a4035804f00da0134028803d1b760254048816b15b61bc4132821f15760c9c7e781e106a50b0e034806b009e01b40268051007a36ec0b58adb0de2092c19d82c3140a32947e793fb09b2078455d88850102092c1ae8acb22761df455f435d82d62b6c1998aaf0ee200f407b90f50d6a3e045068bb2866716b456142c382d62b6c034806b009e01b40268051007a294c6dd408181022b7c1618c9115ad02060b58adb05862b5c571806900d6013c036804d00a200f46dd86f10102204c1c58395073e2aec557887912ca346c565862b0376485a040cae302d62b6c1998ab701020e541cf8abb1f8a2aba040c333156e28146528ae300d201ac027806d009a014401e8dbb02d62b6c37880950122099410a821f15760c9c0404333940a32941618ad715c601a4035804f00da0134028803d1b7605ac56d86f1012a02441cd872f09b2099455f8abb042a116c197838910f238349d142c382d62b6c57186d90f7205ac56d824b10f60ccc1ca839f15760b0c557433382d62b6c034806b009e01b40268051007a36ec378809501222ec45029075194a0cca1a9c35d075646a20b5c16b15be0d4c5eb8aca86a70d4c0b5925b15bd0d4e56185a9155d05ae0b58353156d0cce132821f157505ae22f8ad700d201ac027806d009a014401e8dbb0dda025404b816b13d61f343c1949915c505ae034806b009e01b40268051007a36ec22f8ad70dda244c26c8abb09460ee412580950126025c5d983331f021efc07b8ab10b1e18342b08acb02d617644db8f2d0e924c62251c06900d6013c036804d00a200f46dd845f15ae1bb448984d915862abc2d484a31595117e1a9845e89b301a4035804f00da0134028803d1b760254048838d2825117e034806b009e01b40268051007a36ec9338abb043e2adc18d838d111602540488ac30de609944878c27179e0dcc07285a1102e132c38a8ced27390d4e416824b15863afc3c342f1839e) (ReplayFast.packedGroup 6 0x275c0028a7d0542336454242a1800a01cc1b68a791c02245c01c8035006e0e4c1b9826306460784251410d93ae380448b8073000a00e401a8037021a2a044d18a7d0542098c0f08cd9150a0dcc19184a39d4a0472150c00512ea01ca086c9d71c0201cc002881b07160ecca534073954600140868aab00e6072e3cc82a080e704345558a9f0dd2072c0398a7910260e5c2d58a8520ea2a4a0e5c005007200dc01d8a0513fa27545e786c70d9220143c08e0710c62a14218837680e701cc54641ad81ee167c623863a80e72a7c374810d155600142d38a9324022a140d68bb1007200dc03941ad87162a7c374810d1556001401c803b07222a040d68a890646072c3648781054332b4a608862839704345558005007200dc4eb8e0106ee10c42d38e7b152506b620783292746305c31d410d807200dc0868a8503962a7c35d81ad13ae0e441cb8e01150229e487293111511072e0868a85039629e41cb86e10945072e150810d150a072c3708005007200dc27d893f140a4394544881307160e441ca8a8114fa103c63b44fb800a00e401a803b194a275467686c9152e1e043af87f70fe20bec38b8a7d072a09920e5c10d150a001401c80350076159c2bf8a8d0dde0e14652897913aa072c27a8ced0d8e12cc54b866d0ebe2e948aa86b515024b2c0f0839104c629f21c2ca85007200dc49f8a0521ca2a244098391072a06ec8c78a811a0a29f20e5c6ef006a00ec4bc8a3d09e904360868a8d0b4e2a4c7c08f050c4a001400a93db23fe0b9c975410d94f2025e2d68a8c800b00e401b80971546001454084fb0db22a5c1c2888710f62a9c55588210f061aec0e589d713aa0e2c7008a2510a62144218860d021a29f471d8a8921ca2a1463e91bf0fa203f4931410d873e0e540864761873e0e5482f46d9812e2a8c15084fb110e21ec55384971555155e2d38a92822b081c1dd83150e2e432c142827d0aae487492c936500920454465455787761c5c1038315050a432c2118c210cfe482c0688048894700e401b881300e728144fe89d5179e458c6c140098b5a29e2002c0971546155c55580050dd221e454f40058aae2aac04b8aa310f62a4c00288130b56128c1c8839b14f22a1453e845123f6118a002c03d0aae2aac03e8a9110de2a9c411887b1526177443c8a9f00e60024003806f000a28ac4ff8a051916264416c89d51c8a396473c8d830ea240b4450880320a1128e2ab8aab10f62a4c04b8aa3102616ac1c8839b14f22a142518a7c8aaf025c551855707160e741c88a79150a418454486d9154e02c44e886bb09f51b863778a8c8d7700e401d86ba8db3025c551888705430a8454946bb8dd249ba2abc1cb09f72a7c44783859526025c15bcaa30543169c54641cb812e2a8c0d6c03900761ba43c18f5b1761025e04b816591162a7a04bc1651556025c54b84970359059604b8a97007200ec03e886b10e621c45488aa715262a7c3708dcb292d025e0b28097273629f435c80390076212c4408aa71042222c44694d1153e2a4c08e87830dda1b244ea8a2510a218343088a910b36413455885f7275245d204bc097035b22045534097812e059643a8aaa812f025c4468a92821b29e46b78a84812f025c548937702fa4fac9ae4097904218449bb803900761b7c38a8a9f0f06372204ac03d1046177472288350b7e170415b851902a21afa040c081153e2a5c36f8a7d1f4234541cc874b14f2496c55340818dbe1c6c53e8fa10732222c35d406d99e220ac5b7406b853e0a5c09e81330a06019a034cb6b10fa2db2028d13f1515013e04793b30e7d013631d91ec807b020456d803d15660f240268bed15c5013604b8adf007a2acc0408adb0792013474f8ad6809b020456d806900d6013c036804d00a202546dd803d14e22aca04bc03d15660204a2d8ada812b020456d803d29d22aca040c04f00a201a4035806d009a04349ce80810df62b0a048c88f091e1fe40da88248103025456b8081009e0144034806b00da0134086939d102627f45e78091042a0e1455d80971b76316c3c08165157e01fc78d8ae3086239320b2c04f00a201a4035806d009a04349ce80810122085404b8dbb18b61e041c290b5012a2b5c40989fd179e2aec01e8ab3035a10c49b2836f1de20c6c2098ab7298e059495641ad812a2b5c87e8ae303962b7c41081ac839710546b641ad809e0144034806b00da0134086939d0102024410a80971b76316c3c083851e1e0924044808d216a025456b81ad07f6463c64787630bb21d0c2ab8a30835b013c028806900d601b4026810d273a02040488215012e36ec62d8781070a42d404a8ad707ea0fc467e880b257a1d8c73f87650e8e12a477690a30b29025e04a8ad70102204c4fe8bcf012208541c28abb0102025c55f807f1e362b8c21888791925025e01e8ab30e220c5489e85eb0f2e1a0c0488231046a4f248c780671d8a470c95e8137089206b407c8e82812b0204027805100d201ac036804d021a4e7440989fd179e28144ea8dd9012a025c3c387cf0f021d243a58adf03962b4c1508081070a2aec048821515c601fc55f84150f021a0c3be873e8543024401e8ab3046a08541c28abb01020a842188f1b08962afa150c0910f6621a20e5c04f00a201a4035806d009a04349ce87870f02024410a83850d7233ac57190b50e7e))) (q (q (ReplayFast.packedGroup 6 0x2ef2172c005007a257215bc03d17810a865878b0d092e2c4214cc40f2541080631a8f87161907d698f8b4e83af4c3c5c7416597322d3c5c58b83167a19bc795410d821a29bca0a410d8e8e157431e947301120074120406d80da4a9204bc1b101ea046a039d3b70b4101c68c6811a80df00f4002894b06462f0c69184371be23ecc0c4854f1e5e01ec055892128a500ee17294a8807310948c28fcd1d8100de144803587b20f7c0a8818080132084a1140078c4a18a400a400580e62a8c0028a9b151a00ec04b8a81008229f40038a0100e62a8c0028a9b0076025c540804114fa05940048a9e800f01cc5518005153600ec04b8a81008229f40b28a9f000e00261c58395150a0c9c7858e7e800f00f44fe8bcf140a32944ff8c8b138e01cc5518a8d000a2a6c01d80971502010453e870702ca1d240868aa700e200e401a800700de00dc515826304ca07841568303124624944ac88ff03ea0024542837506e6201419190b108862f7c6a2815f1cb9002604b8a81151a01cc5518a290011025e5468073154600240b28a9f000a2a6c0398aa3151a08040eb86fb152e25ec04b8a7d062a043455383c70542529c49d80b11512463ca6c85568403059454f809714fa0c540028a9b0e220cec01d807315460e441ce8a8514f20a8434784d903a64eca0ebc097070a29f204bca8d00e62a8c1cd8a01012e29e40398aa307362a343838165153e00ec0868aa7000a2a6c01c803513fe28144fe80b1194a2f3c54482651f42529c17d897b198e11141d8918f036e122204bc073012e2a8a0b2ca8d03ae2a040b28a7d04020adc53c416580e62a8c0b28a930e020a641c2c07315460434553800509f62a6a15bc07315460434553870107361cbc53d8a8913fa2f3c83194a683af2a340b28a930076001454d80411d7e08040eb8a78840301cc2d68aa280772a3401d862d1556080454082b7151a00ec3168aab070a0e2c0398aa302ca2a4c1008a8128d217f42d68a790376037c698943b1d7d0e160398aa3021a2a9c0b28a9304022a04a348821000a2a6c15b85d917722a5c33d8ed0856f01cc55190df001108060868aa7104201cc551816515260e140028a9b0e021ee415b8a970cbe1e0414c8813123e27f43068bcf0b3e166ca5384db0da63c1410080fa853301cc551839b094629f2100c005153619ec10082990d622a24386804a8cbf0adc54b816515260e140028a9b0f72197c31480150286012c8448a888cbf01cc55181651526001454d87010b3e166c26d865f1e0a03d498a8bd1294d197e15b8a97000a2a6c33d816515260e143dc80150286012c95f8a888c5b2a340b28a93070a1ee40028a9b10f631ec31394e7236252fc43342b780e62a8c0868aa702ca2a4c380800515360adc53e84a309f7204c4ff89fd01622f3c5448ea3294d128e0398aa307220e74542831714f100ee01d8a9e856f07b4251403b951a0adc0b28a93111e001454d803b036a18a433287b70b3e166c8aa860101ea066c26d8313091e132407c91a11972164a01dca8d02ca2a4c1c2803b00290e160028a9b058f18949e0403b800a2a6c54682b702ca2a4c838871114fa1e8c1638aab111e01cc5518a970df600d401d92d50ace15fc27d86510b1e12cc8738fc309ea16b48328979070a29e227dc07315462a5c37d810d154e00e401a803b0b361d847e1824f0b1e27fc50285d9191632944bc8d4504c61a4c27a42c7800a2a6c316862727824a3400a42b7951a01cc5518557000a2a6c38482b70cf61abc2628fa912f62a3483882c700ce0804a3291b2840307840fd820114fa2a04251c073154600e401a87070736098c6268a00858f06d4045888f000a2a6c384867b00e60c4c16390ed040a0b0424989c127b63d9c1e742b7800a2a6c33d87090d5e163415b85d9098a3ea40f0897b151a043455380731546128c5448a2f150243b48548a7f0011128e0028a9b12f62a348c784fb111e128a15bc07315460e2c27c8a8107360e7453e82b714f113ee2ec800515363ea40f0870912f619ec0868aa709f641c48aa81b5062643b424994b515020e2c5178a8889f72a34251c0730aae2a8a086c10d17ae2a4a1b6c3af175d0ade0028a9b0cf61c440398aa305422a141c88a81040e3872150c67b0e2208dc841944523ea1e8a0b2c0730b4e2a8a086c2b700e70a8453c800515360594546807319b611f408642a1800a2a6c0b28a8d00e62a5c01c8035006e306c1b68a8515020c6c40c8a7d071a1bfc0f68cca82cb22040b282a114fa0014a748a9a85432a9c03980051536092c75f82a114f213ec5489081094649fc85344fb800a2a6c60d8a8500e62a5c37c874b111a2a4c7228a151226197c540838d1f41128e0028a9b18362a1443a8aab007200dc2518a151af6439470d811c8947001454d8683154e20840398a970e961ee441885d9076f0cdc2c742a1951a2234086c5a9152501ce039800515361c2c40b888d07962a4c4cc8a78810342dc4064073800a312454d400580e600145f98073000a1ae401c803b010219b43378a9701e20434364878105422aac3c18cdd153d0a864318861226618ea040c073000a360c4e889d7138e245c08682a1076e29f40408fa107323d7c53c43b78542360c4eb8e0100e6128c1c583b7294d128e039800510350a860398005150237b40398a811b06) (ReplayFast.packedGroup 6 0x43c45980232679043e49c810f108e163c2c88c6d098214a406992db0e89043e1e389390fba46445eb8f391822181c3e0883d061e0a442c680d30d5225ac00a863d22664c6494c913f021e168a4b5ca8f089e4f8a148c3c70b26025c14884a717664f8a148d18d22b20a4400a8da50b3d24e633e86890d16034c52991568fbb17d494392e5230a141463647c3a2261b7c9f8867d0ece3f6435784c7098a31b43e191591f9a0aec6084011900a0c7c1908699002225aa3e0c607182217d414a9120883b0e6c20e46a7849242d43ce873e8cbb1a2c8ab441d8dfa07b46354195831a065408f43c588ba453a196d49900d31a9c5b280691e422c7a034c41d16d61a9c5b289f9078a0474407841d00d22dbc2008aab16120cb45b386a716ca44940ff889b0f8110763dc8ac6878b19741fd8aab16120cb45b383c5163e07b420e8b6f0d4e2d940ff888d08221f745b594ab0e964d641c58399071a2bc4599845b088a469c97547dd8cba104c8c786a716ca22341fd83c5163e10745b7912503fe2aac584832d16ce1ee449c847b0fba0c44778870f16d2226c186824308b62cca44dc1ed06360e341a389f519a61d5c44d47dd911a1f7440f49398ec615fc92294cd036a1eda32ec3c5163e1a9c5b28aab16120cb45b38ac70cba2ccc56b8749159e10c449c89f8959f197456386a716ca222456b8e7f0372304c3b28aab21c2123c17d87e5159e2b7e6218b6895af0f145638aab065a2b5c5718adf088e0a7467e4ae38d4e2d945638889299a1e5c22481b516d2123c17d8ace95bf0cb455583c5158e2b5c3538b6511122b6c17d89f9159f0f1458f8aab16121974599838d0d4e2d945638acf065a2d9c0f6821f04be24444e390230966470256dd2450afa15fc912801495af019418982972242497a32ec6a716ca2b1c44483b31962111432e85ce958f0cb43538ac6878b0cb45558ad7078a4e3256bc32d0d4e2d945b3841d16de07fc40d888916d6125ca3d8b68959f2aac584832d16ce1b9c4fcd04f16d11076353841d16c91a9e3538b6b111630bc69346a783fe2aac3dc8acf0d4e0cb45b381ff22262dbc24b8b6916aa1a0c6fa92bf13f207fc1968b6716de125c5b48683155618fc7cd8ad389b6144c2cd86cf02192b3e5aa8aab146a27e2565c7890c692a362c78a8d0b212aae1968acb15562b1e23e8b6495572b1c5554acba7622b1e4458ac728b62dba563cac716d21c4c5658c8916c92b2e5638b69219e349a563cb6b065a2d9c24b887503fd2b0e8a98852957f1e3c4294abb887a326a55bce5710cd2ace2568ab287430efc38c8ab500920e82196c32d111a220443a81ff11162adc38c8173023a2aec0258b1e82e719f43858db309e6131419881730b252aee196888d16ca29fc6934ab7865a22345aa8b651f3627e2557c3850ee10cb6a4c832d19ba2daa196ccd5185e2adc58f8c99185e2abc0ff8b090eba2ccc1c6832d155e21fc05a4ab79a4e2d92557c80f155d0cb608e8f1d064610dc1964ab389ae41da557cc3316d92aae7b88d26954f510c95e4aa38652400a255cdd31ca2112c80a855d0ac212aa54fc62d1212089a54dc39317cd2a5e56287430d9e416a549cc6d1f392a461df8c48951b518c5354a898116022426f801d04912a1e23180fb20b92a16a2f8a6a950314d47e18a4294ff0f144d24a7d9f2a18f253cc0df182220f41e04a7380ca51f2538c67d01ae4dea537c67d2935294e87386070b210cae1959232949f07e49514a4b864e51b21e0c3c123dd28f63d58746946f20ec9a18bc89463131495e4a2b89b62b42506c0df0782081c3044935898e24d24ecc59f237222524ebc67d0e790eae06f83ab09f1272ea269238937f010c1dd84c7189d26ee62f8bc2936f16b45d28afc9363038450e934900cd26ae65387a3213600524d1c19d1a5d2666345874492eb0ca419392ce92e71e0c50289fd1bb2317486287c692cb2c7456a8b4292bb166c26e915e928f02341d793db1a0524d63b986b683d307a420390948eeb07e43ba492f82be1b8248bc1130b25243e8bf8db692032e645c38c5b171d23be0fa898491d7171c2e183d30bbe0e52470cf1f16264d4c59e48d1914a1cfa462cee90239230638c8e3090e3268450a8a230b8216fc6918870879b155c1ba403d85f6463c2454005800a00f41e648bd807a23ba35fc03d0d7d22ee01e8f28917300f491648a9807a4442451c005007a40d2450c005007a4bd244ec03d000a47aa44dc005236d225e002803d1a1d224e01e800517c1220e01e8f3e8963001401e84b090fb001401e944890e300f4a37486f807a4032435c03d2641219e01e8bdc90cb00f47c64379807a00141bc4863807a401a430c0052529217e01e80051361215e01e80051a7120fe01e8005243d20e6002803d1e8120660028f7c8fc300f40028ff68f6700f48be4787800a00f4843477d800a00f479143d3800a0f4a3b8c00513b11db601e8cf28ec300147f246f9807a00147a446e1807a26aa36cc0051bad1b4e002803d1e5d004600280108d8f001444e46bb800a225a349c005007a3d52347c0051135197e00288928c6b001401e8bba8c5b001401e88c48aaf00f400288c08a9f001401e88a289f7001401e88ba80f7001401e807a89b300f445044a3807a22f202cc03d00b10e5601e88b8870b00f45ef4375807a)) (q (ReplayFast.packedGroup 6 0x26840498b09073e2bc45cec1bb1d7e34c2049cacf13420cb45b6809316660e5c57883c181be46cc21083c081272b3c193832d16da26840498a35946a2bc21f3c327008617f4456888f135219841f3846b0fa22b9664e84d086b70d6c2c843e7864e010c18a848b27b6527c1f34ae383761edc69891a10a763afa130c78104c10bc657880df14520bc49344ad787162692569c66f208e224a567cb1f13420cb45b6839d15e20e44599839b062e2c22563c697156b0d044194aab862a536253ec32919c929e6820862c864b3684192836e94a736841144a47946e4c445784a37865a2db451ac5ad16a928c6a348fad237928b66418b7093e73c945b249a196ca0cb47928b6c90ff1c045aa43c5878a33c240ac6e316cd1c6e5b3807d170d1c5619a918887470eec4f942e194622fa20cec66f19da0b8454f41738bc22682004c009033a2d02004c8150e362ce40b9882d25e600241d1417382e600245988aeb1e42519a0b9ca2d0e2a1c6c0048173033a2d0405a887f118928b60048b3115d63224a33419d966221cc0ce471b942228b438d847d166928b6598800915d616bca33419d833a2cd20b9d4e902e523c625b8694902b444c59f4173879205cc40e471b9662067600488f082e71c6c38c83c917da31a46d34009985e3e6c40a8c6914ce222c00487191d22369a004c0091632299c5a08173033a30bc4458b3b1f3620546348b3f02e6299c5a090bd0f7e299c95f8e1b15a505ce0048b190f7e30bc4458a6716823e6c40a8c6902e6369a004ca3514fe2cdc06f8c2f1f36205436f871b1d222cec59c866f21be164c2ec8a7909662cfc00490ea9343208c4d08a1529210f16416914f10ee1e641e241918afa15fc447829b234234140c881b9013e50f250fc8dd01d528261cf8fb493f327fc08587e1163d27d65788b45072e10dc191901b114527ce103916729e61aca20dc45308aa005423490b90835263e03d892892d70f1c74c48ad874e15fc2be93db27ad1de63bc8e1691130c54999483d93fa2f3c62e89ff00fe085c037483b911e1c5c18a93b521a905ce12a811d0cfa05ca40fcba91b6506ce2798db281a31a1c34280d1281d028e051837081e706cc079811e848f00542be862524410916122824729da0bd478746c78d8e235a29fc53f0a92456a387c61118ba258c42a94a517aa17040c188968d3f4e6c011465d93f60fd21dcc8e50c690e36198864e84f327cc034421b827a0fca0cec3cb023a0ceca6894a3103d04363c5821b1afd01a61c6819d021a01a413c83a3951a2a04673438da4ce0432198ccd70aae45120ceca11021903fe2cd85a1033a03fa17ec4bd0d3106f62ba8059131d043613c806915fa2d8423e883c80433324834810d1412008454284c11f86435c9d081bd128e4aca086c58f016a17cc193804280d304341258ab5219e2d8436f871b06622cfc1c687bf16f60e8c59580691d9620349ee865c80d30c6c13c8b85171a19bca4c9001172629a4034914f05fa288c51289411aee261c6ec874f1eba38fc1e983b920950e361988b3f04f22e1408690cf171a19bca4c8ab50e3640045c986df16c2092c53483190f7e2dec84e838d00d2453c17e8a23144a35dc4c38dd91eba38fc1e9904b264e0ee64938300871b043455a871b16c2433c13c86df0f7e4274a4c8b8d16f6202c1988b3f170a19bc8008b93173642041c68cef0996166c9598a1f26321d246e28d5116a227ac5538941186d0e365c6866f17261b7c4e889d51aee271c51289eb186e2f0c6a88b510e92406495f4331821a433ca4c8ab50e3640045c98b8d04f22e145cd838d065e357c7c08bb30c1a132c7dd8850821b04347a183310d3e0cbc1dc469fa93249dc4449240877304341c6c3b91f022ecc07b93891ee50cc608683b904f20c9c06f8a2905e228b2086cb1504f22e14a4c8b9b167e04345c6821f0f7e30bc5bd888b172633ac4e889d5144a0bf475d8f891655043659f8a3516560c6c58a838d04f22e147218f9b0dbe526461794d116a204347c1866d06624afa086ca3529322e6c61794d116a23e6c3df8b7b14422e9c70d914f28f221443c092bf1076136c086859a86631c3c669834b0186164c55286cf0a250a463cb913084f309e438a88ad15fa09e438a8c2d1a9a2dea13cc2791e4232243ae87bf111a53d438594e70d3e29ac697880c84f32d8413c8f9b148d09e6148867f0d0243d4976827885231c2ca4c80f1066213142638021052243e2198c70b293225ac078939b1736163c75586b51da20cc48e39339252125aea4c8173901a4af4262870b02e6035c80c49398c6e3b42176c2ed2829073e0e7824281ff03fc9ab8ffa908f206c40b83c90e4120f62d48b7a9077479c95f47dd8cfe12a435746a18e164d5475286a11b811f0671588348c0f246c31a42bb8bc20dd201cd1131e722f5c30382bb10763b1c21680388577181c2128bd72226211c60887c105763b1c3e1c3bd18091f063038425108e30448c88c910f82202c854873f0e8a4c0c254855f002a4cfc1ab85928f83181c2128bd7222648d4763460797ae444c648810f1d8d17d67998f1d16a50a4689f8fc709bd043e79c919117ae444c51b89390522304430385f5107a1f04087930a8f830a5c9629159227e142453e859a85233ce451b919117ae211c2c8923107f611b423f80c30f86) (ReplayFast.packedGroup 6 0x414c00a42f1853a0a5c1968b6d02f248ac00a8b330a02142439a899e85d3322c4e3882d229a0cb45b680db163e18fc41988310bb20b643c187890f162da434182e90a3637d4599922b00f624a422e830105e111761968b6d0e06409c5b38b550b5a452c57842e98c7e294449742d9905a45341968b6d012629444288ea705d20e1416c898d00f2431492842e9865a2db428d887f0f890b660c58375070a155c49287710a86466c06a42c381b62f5c5b782c316e2294422a89f9168a0b6432d8469229e27fc64587b903020ba441983fb08d61a0c896845d0116160a235c0db17ae2dbc1618b7108aa060452889f9168a0b6432d84690d063c3c3dc806308d602342a98555151648244cf8ad1026d11ae031858288d30cb45b68b710126159c5b484970f061ba45b38e850e9219f439e85530a4e13cc2874455812611a216cc2d916d20b0c5b88bd716de036c52889f9168a27fc645914f03021a0c174883307f611540dc81b508ba15e4299950688bb019c50182970aa6143c00d83f488ab0cb45b68bd716de0b0c8a789ff191620cc1fd8a051bb2159c0c0848f05f60bc643f87ce85d31a0c3dc87490e7a154c293858285b30b0c5b8832d16da2f5c5b780db14a227e45a28a051bb2159c0c084970f061ba45b387c50f9a1d2417d867d0e7a1cfc2938297231e397c03342c397ae2dbc130c18101b62c7c43d93cf04c227fc16c845d168909861968b6d01261ee45d882c314f62da411a8b088303036c567843101b62c7c31f832d16da0ba45b8818116de453c13082f116d615f49ed838116662d1470480b1127628849158fb311450bc61748b7103022dbc8a7843101b62c7c31f8a510f720bc2130c47705d206048a78b7104c22dac22a846a88ef0ba45b8818116de453c21880db163e18fc528888f16d60bc6178846b96d611a619682b916d911565b7843101b62c7c31f8a5105e327f44fc8c5d179e2d1475384450f162ccc18d8189114509861968b6d05d22dc40c08b6f229e098421880db163e18fc92287f90e921b7c40989ff13fa322c62e8bcf28523a9c2228b330636062473988a2830306041789010877306e45e442f1910e31b423586030cd506061748b7108620cb45b680db163e0bc49ed8b3306360e045a285f520220fec636857f16d62d543808109102627fc4fe894b18ba2f3c69081891ec232fc6a1814f077206021c0c44721310bc6443857918da3992174c43108a2112c5a28bd716660cb45b680db163e2dbc16c893b0d96350a161c32d16da2dac53d8bb110262c245b491790d450ae66dc8b5484c30cb45b680db163e11dc174846904c20ae42258455168a00542be8b6b16aa1c041618b6f02162112161c2c310850ae65b882b9005e2dc41968b6d04c20bc45b582b90ace0ba417d843101b62c7c5288b6f229e31845b4867b155a502c599887f0636204c4ff8a0513fa322c6698dd918ba2f3c6cb8e690f9e442c65f818906ff1d441e642f185d2036c58f832d16da0c542be87ef0fd22c2400a8b5521e6112438382f0857309842b3846905d211dc1968b6d01b62c7c15c83150afa1fbc3f48b09002a0804879844905e32dbc3978b4485732d9c17d832d16da2dac3518813140a37643e787cd0e921d2c3c18b6f16d22124341873f0572385a161d4d71081098613082e9000d041e3bc810684c311d423b866881b728b41bf8b6b134a0f14049832d16da036c59988ad0586204c4ff8c8b05e20c54130924513420e0429d42f181b60bc459942c3865a2db4523837f16d60cb45b68315126e0b0c5b481151029036e1bf8b6b01260cb45b680db1446330c40989ed16120eec5718a3494fb2d9c3718b6893db0cb44f68b6c946f0c541dd848a87c31e5c5b440db81b61e045e18b45081e26941bf8b6b078a214c218888f299a28dc0da8af1077a123206dc37f16d626941e28093065a2db453e881313fe322c06d89a107c228d24d0c3fb234220cc2bf87492489036e5cf837f16d60c5475f830d06260cb45b689a5012629f440989fd111e0f1431f857d0afe00548d08067036a036c4d08133089232f25cfc37f16d60c340038b55065a2db49108b9d8b5a2bc25b2c755070929f61bf8b6b065a2db449b8315148f2c244f6c70716a924de36f837f16d6223c1968b6d0ff227b48d08b5507c21c1c024819116110e060dc8e7e86ff0cb45b68c8316e22694049838116d227d440989fd18ba20b48a7837f148e10c442a860d168a111c22493c100290dfe1bf8b33065a2db44d28c8316e2024c4fa881313fa2f3c416914f0c7e0f446f889a101ca0ef40dd8936948f2d141c08b690d06103c71e8a7c8833111420c437f865a2db44d28c8316e2024c1c08b6913ea204c4fe8c5d16ca3a9c3c08a470d0611349ed91d11d3a355c1bf94b096cb10c4523d1c505e10e064d2882d1906453c5b8832d16da024c31f8c610862291c5998327074e10645a2843901260cb45b68bb113fa317450289d50701291e1968b6d19062dc40498bb113fa31747c78a47168927d6196887f16d926965eb8b6e87030f444108093065a2db463087830dd210c421d8a3b0702217c10a854a93432d145e78c5d065a2db44fa83231f65106663e8419276e2f12178c3a713422bc44d282f093430cb45b689a10b562d924d0c3a7065a2db45ce8a3481270cb45b6838b159e)))) (q (q (q (ReplayFast.packedGroup 6 0xc021dcc571114d0d4e21e9106865b103c194836306be0eec10642eb8d161a2439d855d0ab636bca6342d99532247a0e5c87903950b0e46191ad05730a7431d410b821636c20c0c565260618f202fc32d16da017c4f9416b90d23ee43d741078ad61e143e240dba40e166a04dca0d19a1024e2a789e480bf0cb45b681070f0205ac5b5805f0c1a06045b882e10136221c8a6809310fe247a04dc09b02d60cb45b6818116e2017c30681070f02001c17582b90922123c1c5891f0bea10548a7409b82d60cb45b6818116e2041c02f860d0f02036c58f81bb0caa2bc41ce82b9123e17d404d914e857327d45b5418180be345c083405f80be28b205cc75121fd017e06d810702d62f5c5b78b6b03020b648a682c300be1d4c3a880b906a62da43d682b886a7024c0b58b6b065a2db4083878101b62c7c52886e918c22ec448f8c8f031628144fe84091bb2275462e838506ea24948318b33087a1dc42ab87cd0a96087c06a42b98f5646ba05cc2c317ae2dbc0c080db02d62dac3a58b670cfa0b643a887530c7e29442ec86e109e6052c05c8065237902e66e1915880bf0cb45b680db163e041c0b58b6b01261d2c5b3867d05b20d4c3a887530c7e294457882b901720fec8c7805f098e1b8435a86af03c21b7c455907880bf2d9c049832d16da323c263805e85732d9c33e810701b60ae48aa8297258a0fd42af909f29050ae62fe918e8173036c083816b16d6024c3a58b6705b20d4c0b58b6b065a2db406d8b1f0172334c4ff82b886a70cb45b68431070231843d58b68817319f471e80b906a613148ac92bd052e1d621a9c6b50b2a0784061905906960c641f940b980c6131c2ca911d20b202e41f94333a1c6005216cc09316d60cb45b68a51168a27e415c42c3865a2db406d8b1f0e9206045b7888705860b641ce8af1037617fc33242c38e9206045b783b905850b663a4818116de05ac1968b6d10261a8c694877a85871d240c08b6f110e05ac5b5832d16da041c3c08a051bb2514433385670f8a00bc351418182d62dac1968b6d020e1e0406d8b1f0c7e21fc4108093065a2db46db881313fe28144fe8c8b1bb231746cb883308120b620b5c10702d61f541a98b6f058617640c092611cfd0606083860d03022dc43d3862a8303041c0b5835316de0b0c2ec83c50126223c3c0832d16da0ccc0c0891e86a71f543eb888f0eee333463686050372123c33382e185ee067c2b2801485870f14049810702d61f543eb8749111e0cb45b68db7030219aca1a866921722704a72848e830305ac083832d16da06e40da8cc70f4629f20b5cb5503020b845b785ff030205ac1f0832d0e460b845b7888f10922a4c2bf87fb090226a20b5c32d16da0b0c0c082e116de223c2ff8849082a2a4c18a810705ee11540b582e908ce0d4c0cf846482d705ac0834455820e1e6c9ed43e18f2e041a174c88f1d022a4a170c32d16da2d9c37d81070f0218fc04983c505c22dc4409891f140a27f44ea8c5d07c23a9c0c586fb0cde3554823885e85c31e64083413f862a04fa139cdf12036039c15b426186363eca0c0c88f020e1e041968b6d01b62c7c01787990f2e53345b78b71229e2da40da80930dde204c48f89ff0c1a02c45a2879f0cd1041e06d8b1f065a2db40c0826116d6041c5b7827305c220ec584875f0cfa11545b486f105d227fc0588b451c7a33f439e89fb00d60fcc95e8bb50d6911560c0826116d609cc170883b1612041c5b7888f01b62c7c1968b6d0e1241c43f887f30afe0c4c5aa80670e0e1cbc5a281330cba3ea2170c0db163e041c5b7818104c22dac5b382e105d227fc0588b45140a32941398093111e115467e845d053a0a5c2be857f15b6005403382fb062a1fbc0998b090b9e07b412f8b3305da087c56f445d99fa38f45b3832d0fe21fdc17d831516121c8c0f6825f0d06085439e806b07e64af425686dc88ab036c58f818104c22dac0838b6f05c20ba44ff8c8b078a09cc27089c7111e18fc52887491cfe20cc41881b9091e0c5458482f1a04e24ba170c32d16da1bec5aa4273820e2dbc1308b6b01b62c7c139857f231e2d1405889ff05c20ba6049832d10262db2170c26116d62d540c0832d16da1c1c58482c399662e72139c3fb04c22dac44782730e9242e41618b67198e06e433542c384c22dac0c0832d16da0b0c5848cb314690b0e1308b6b020e2dbc1e28093065a2db406d8b1f0dfa07b4702941e84e70fec1308b6b020e2dbc1e28093111e0cb45b687f10fee1b7c2408c8f0bb219aa083c18104c22dac139888f05c2041c16186570fd2123a083c2e104c22dac447810685c309845b5888f18da180c2bf87770fee12043354273911e09cc63686030afe1ddc33384810fed09ce4478273058633343f48e5e858715fc44790f315261fbc8494273911e1de44249261199909864d280db163e2944416826116e2453c22a89ff13f2322c6698b450586365c13942c38126102441987490e962d9c1708d0a84e720b4161818101b62c7c528914d08aa27fc50289fd13f2322c6ec8c5d179e2d1478782e90e921d2c5b3867d0e7a1cfc14e82f108ba20d41fd806b07e64af43ee8509176a005435a81b51b1e09d4139848880d70a7414b806b002a1404284873488bb29443a88375135a0e14416914d0c7e176422e80790c3a529222ec6350a7a) (ReplayFast.packedGroup 6 0x2bcc51c87830de6172c0288069038212c402f8a3b016a044a126c18104961ae40be83e3003d060635c801f1e420efc0c0949919aa528440e824d01be44e4a468ebf04ee46843e1424d82fa007c573934f0fd907060be801f1d7619543f64181803e0efc5f6801f1e4205ec0c085a91615060600f83bf0d72444c40d817d1e4205ec1d085a9047105f66d5801e816b288c51087511aee2fac1ea409d849a070200fd499013a007c508847d00a20474a748022813b007c028811d0e1616bc04e88751992008a04ecc33003f014408e801f00fa027474f80b51afa008a05ac01f00fa027474f8051023a02d42f68022816b115400f409d803e014404e9355016a29c42e4817c816b0f2400f805100fa07fc9aa92ab016a17e403485cb023a4344423825517b228840a2802101ee311a04ec01f00fa07fc028809c816b007c028860d26a902767cd881d19920ecc462401f813a18fc02f817b00a20474a4c81ff0c2202d41d9928124ce207403485dd003e2c945c480b10ae626d42d4864f15ee068c07b8bb31f02047c2b08ebf04de4f6c8fa863c803f027405a928124ce18fca4c8051023a007c34f809d02f616a43f6401f83fe4a0403492670c7e017c2e580f717663e0400f9459156206043c184af220a044a05ac09d0c7e52640ff805f00a2047400480b524b601a471c912b21b102d6028809d0c7e52640ff800900be047405a8a8d14d62a1429a935709924e6c88980691c72436204ec80f079202741e5d4990be90276028811d10960f2c04e92811872499c11c939b29a10f2e4258051023a496c7cd8c2f1116008c38c8238813b014408e8009086e02745908af3016a0e3c53580e506e2176c49d43c990e607fc4468051023a206c61788170eba0f2c1e480b5208a17f454084c51d4249e212ac05129a204720bdd49903fe09546d594a102f6195471843d58bba264464585cb00a204746d68d69072a314c1e985c107aa3dbc41c4655877e13e40708939103912c630686110d42017a0bdc1ff04aa03fe1df881d15221c4c32a817b01fd09e630a84b084ab09e458e865d1102222c351881d00a2047412a94a311811a8e028811d163a197444080690162288449d838b14b6349232ec051023a2c7413c881b0792095213cc5cb00a2047413c875d1e421efc0049045163a2bbc21b838f0f951956028811d14ce30bc72794d08bb702c488980688b97014408e880f105620a402f807d0be90df63418c011f22136c289837d0b41157603e805e8ab30d5c74744a991d6176c2e144718b36268c2d0445580a250aa07fd4d501fd0fbe341808081a3202c06843eb8b522bda1f1ca7f0e422b3212dc61504b50f2e2c8858f245e2a320bac0451969044e30891b51eb103c6176916907e9020e2b285590cc5014602880f10caa419c041811302ea04dc1f141759d5601840318689098a12a42538a43263216842cd928701ba46cc6ed80f50aca18f2089c08320ce0144078811300ce52340ba83cb07c74af46c592be8797419c041811300ce52340ba80511d961a2426085030652163c55386a92632454488e915509b6005407a859f1c2a064c0c093951d7e0f2c08f4175816e3b2c3448503135d044e0788083082201ce14b83f107ea202c95e92c517b612b4039408380a203c439482690e5a435c6e092bf07ea020c0338bc91cfe3b84162811302ea164c82c847d14e6172c2cf89171fa905d6253847d0b36172c53941138b1e164425390590b42044c7ea408380c2428ca4e405181e23c3c0288297053a020c0ba880b257a0f8c1f7826900ce3aac253859b000e0faa1f7c73d176a140c755806687d7444c1f784c1154a2ed41f58067111616440b788170fca3dea1f7c58f1d5e14e422a43eba22613045528bb500ce222c84b87e5102d05d60788f0f0caa3b2c406868302ea22d4546417581e20fac1f98051052e05d403385350b2601440788f0f052e0fac1f9817500ce14d440686831d964e4406980b487d701440788f0f1d960a5c09b80b700ce4b340788f0f1d9602dc2c84083853a0a5c04192fb22ea00542ae8e0b13de0fbc765405181e23c3c02883eb10164e0495e43eb9d9646041fc405181e23c3c1f580511d9602dc1fc405180a2202c95e87470952163a028c0f1214611c4033865b05962f2473f8ee107e20fd440593b700a2168232dd18f19f90fae2c883eb08e314e4295874287d703c42c890a32226463c1f88cfd257a39fc552859287d3143c84f852b0b2903c607883eb20ce20347658d0b016e42b2078d0670cba112c0ff911300d20e0432d805f1d961a2428483e90e8e1d1451e878105c21e6c2ac874901e211e411c888d08e119761c08db3257e42b4976859f0ac24bba32dc3811c16142c2f991750bae463c14b82e107ee202c96946578d161c5232ac3b30c3b32c41978ecb20ce03ea302ce7d00cd180e2d48b768bff04745a745f583fe2e62053c38521dd028e3458d7480df029c051400b997e0c8c037800b0da5157e50e86a525c5099e38182668ab719fc94d45558c7621a22a1c3210d1d14b630b8fd710a111de0f682d488d7112c72044698d060a7484492bf27b24e8400d852d1f49119e34182371d3a4f6c884908d08c603f48e691e688bb1a0c21883810f56137474e86d5042a1b7c5e944558a561cf21f0c6c50d9219d426a43c5a64e)) (q (ReplayFast.packedGroup 6 0x4323aec689156511863fe84608eb33c0c44e473b90463fba1bcd35106f10f9e1dd83e68e73223c6ae473590463962398c0631af1161688785848e5b0ec4796472b8f7609fa394cf1104dd1c9e9f9827e8e4b16bc6a347238e2e501a390c7071411041e37581068e3f26dc13f41dba816076a213c887084d1c7633d940e8e33009c435441780ca105a38ac00724c51c4e2268d2a8e170ef457146a98d121aa236ac68523cd0a66194829888b30cbc22c46d3874e2782365c3a928711a9685c8ae08d471a0c74e46a1877650ea34fc4471bb9197634190b2876b1a0c9ec42e1876a0b8232ad30704fd01ae14f806a838b0ad40e2464b8ed61cc20efc68103bd0fe60e583f88c6318c41374639a8060ce231bd4090671180e88f85fe8bf3319413b45dba58e07fa2ebd26d0be9173696885fe8b97434c13f45af9dfe17d22d2cf07074115965d1826e8aab192c1d044ff8f4613fa170c0f7046e468c1c3880b08c6136c8f382e10b4914e62eb805e89ff1c44674880b1c4513e61628339049a412c13b44d18cfe1a0407d44b18dd21b12257c82910a901a68c680688957118c85482c904de04c669181311441002600488e088fb002476144698012240222bc00911dd115600484aa83eb00240fa4419801222f20b2c00902c90fe600494b887d70024a5643e980124fc21f1c00910b50f5600493ee84b3002412c43cf801240521e5c00922850f2600492708787002495843bf80124932016c00900590ece004900e87430024589433980122de219ac00914c90be600483ce8593002459e42c580122e4215cc009112109fe0048b9684ef00245af426f80122ca212ac00915f5094e0048724849b00245c5421b80121c720ffc00917050706004872683030024391417d80122e820bdd2af165d04be13f83c700910476623844d17f102be2df85c5030a02ba089cb2b0bba2c8207fc0d909a24b042c9407d80fa017c31d806d053a40ec1fd8743024620d427b8d1d0b85035e06e8f16816f04bc2e1406d8c76217472a402180123b1a009c0090026017c411806d0042453c3d78b9716c242bc2d38be2810b4af410d4033a44e0a7c07c40218026453c03680850066008434482b90e7d00860108085002601b48a792bd207618ea010c085002600cc010806d229e02d434480b70c7218ec14e83e90e8502d639f806b0e790216009914f1bc201b2034c0cf018100ce0048013229e017c41180331d3601b44868f7f17c501468e1920880671d24009806d229e00cc8d680090026453c036832f00be208c5cb87fd08324fcc6b9863a8067004c02f882300661d2459f8069001201445d5801300be208c5c28b97105601b48a788010ffa300c00a829d154611a459593f3171a0e441848bb105f227f410a8bcf18b60dcc1b7818705c901a60098051229e02342aa4051802601b4225914e8067004c03690db229d0086009806d229e112c787401790ee199a009c07d1abe005c01092bd23020a7c34580130e8e38a42858380802701f40198017002601f46af81410042460495e813b00a21cac2e891d91c7a0b2ca4e40518d1644048378067002a4aec77b4033904200ca010c07d004200cc5cd40219042005c009801d0041005e00b807d1abe4af4028808507e60fdc4e18297181632340cf819b0bae3024060405180a201f46af8411231e14146cf917513dd014603e8d5f257a0144285873907f239d4170859e80a3175c03e8d5f257a0b841fc829d2555005e03e8d5f0a1a31cc2ea9175265615943448297258a0b2c1fa8f9505ee005a009c07d1abe04ec2e6806923021a2402880131dde2ff2009c00900fa357c034918100a22e1434485cd02822e5ca6693ed0026005c3d682f726322e343a485390efe02d485c906b2192204c19787a4816b1ff44ff8a05138e275434a84b328a9004e004807d1abe01a48c08051172e0504a6693ed17261e045c286890b9a04ec3fe87ab0ac62e340098a0b096614d403392c5058a0b243a48695138a2fc44e38c27140a27a436288130f8e08541c5825304fa2c52034c0090b9a01f46af814102762e6c3fe8b97066a0a7c3458d9f13321e04a6687490a7242e406b8b9300ce41ac5c293ed059231c410a809f278e2e3467589d11aee271c4f586950f8a13b45b04051828204ec286868919424ea498c806709fe0052010c07d1abe4604004850d172e4c6c77e401f853a115c38f4009816a05f400f8f21077e05ec028811d103a35aca5086df03fe01a407f8b75171215cc0898ebb0caa2dfc390874b00423b4c004946b01b237143c08ef8822702d407f801f1e422dd40bd818102262e941f5418181fe007ca5083bf103a05f4790806500c2108453990df151a272c9828720822703fc00f94a102fa0efc40e8051022653f42c68721152a42b41e1935f228d044e00f8f21016a03fc5ba817b21be0faa07fc0ff003d02fe5648742816b05f400f8f21077e05ec2e58051023a1ae40c0824b02261c840e080b50c1a12c42cd8b771f3202fc55884f90c6e288c0708f8f10a6002421889cb222e0194263876921822a5a05ac0b502fa007c790817b0c0605f40bd818104961ae40898721003e3c840e080b50b961e0c4288a230b5202fa0e0c80f0795044e9bb801e816b007c1df9113103a05f40bd818104961ae4390949903fe0ce400f8f21049a) (ReplayFast.packedGroup 6 0x92c1c5860d03161f242eb86d105460194102929907f6463c16582bd208a2cbc2ad84392596020c2ec85ed0b1a307c30c811b142a283c03d84fb231a24c44a489031242235c0df81f31a7e0d167e9834c8107198c2c1855301061d0a15dc411082646f2077c4e70d91005e164912900120e2c00b83db083622f40dd80ef086212342448887061222ac6d340ef859244a445e81bb002e0024077888726660c3c1848e17112103be1649129117a06ec1ed94110836175c00b85f90bb61bec58c838b00262cfc6d3874b01de21540768a23144a0d0420089411bb21a6c59782c709da0e0426687ce81df0b241ed94110bb62cfc3a5841b1b4e22f400b91290c1a03bc5108c8b284e166c163859f09b60e0471e918c81df183416483db2822176c59f874b0836369c00b9129163203bc0c2927b1bca2cbc2cd859f231a13741c08e3c81df0b241ed94110836175c00988530f1632fc58c85f90bb622f459f874b068a18fc52280090496155c07789e91916229c41888a308120aea1a2c2c90df60a8c270840703de28547fe8941126212cc34b880522aa049e4a1834c81df214c3c58cbf0c5a23742ab89230c6a1d2c37d839d01aa1f3c2b78385081220cc50a8a191282228c07784ed0d2a3ff440188050ec20d1409388c6884f185c30a884d109e1f3499390c5131e035220dc2c90bf24b2420d8b3f002e21b220dc2c907b6504400b85db0bf244a458c8009071620b42d38b35037621ec3eb9333091a0bec225888d08022cba20ac1cb16810f6e2fc82c922520e2c00b8009062a536496441d58a0a174200bc2c90bb62c64894800907f607542138b3b062a1c4459c866f113a2cd455c81bb111e10c400b85d705d2004c59f84150bb20d7441a911b231e283c3c79045165e31744a48985095e0f6c0c285bd1145105644781bb1632105430687ea882b10c442a88911442111c44542e9911e31b42148415199a53742bf928f23c24fd41744017a25206ec3eb862b298215f420d8016884f17e416492c9084e31b4a6e8887059244a40dd921b0b1d109e0ea87b90436176c3dc82c90bf21bec1fd88a7225206ec3e485d7058e2e9c5078c5d142e376459f80130012109c23685670b0637fc29385331ae111b616381bb090a414c3358007090611b411a90bb04761b542cc80d32355109e1649129174e002485c9155061e0af421386530b361b3439f4427859244a40dd87c90bae257464287ca83ab17e416481d5084e1ddc6d385a719062cd23bbc5f9059231b43bb94dd25911dde2fc82c92252169c59a858f0376221c90d44278bf20b248948009084e1ddc636857f2591109e004831505922c64894838b00262cfc44e8b35157206ec44787d3086253041c085d7165e109c0588a211e6e21520eac1d5117b227459a48b58b4e0b220eac2c900120e2c45a8309046a09f48b881d5118222f43e548c1811202349e148bd80120c24044808d08da08ea45ac2c9225222ae00382c7235d109e1fd85d9084e42e459f93b90fe5229e0098d67167d2276164889b8b4e17e2448c0070cc922362fc82c90df6004c59f874b1066285c6ec85a70f9e2cd42b380070cd105fe0bf86d8832b03d40d892b7032a18cc0d0488b81622cba441c8871c2e19aa3bbc885062a42ac3bb8ccd18da25aa440c13b00bd1bb637686e9074121fe19d839b0aa9121e01084f30501077e06c946903be0a348de4383890e4e3c1c1430b8e2e0c2c3f948778f4a174a43ac67b0e1226aa3fbc4df199e156c2c98209223917be2f785f100cd04fe447813e85eb0c3417a87f690e70e04246486b808a0e4c132485d911e3a543fd83812125199e2be86210ccd216e0a086230ba5211e8d0857f244121161c782548abf1c5c2af4843863607840dd858f0b26455406182c1069610c44968bcf17cd210638b831511fa1aba140cbb311f23e02097c315025e0a0241dc8210ba520ae3408e0e8cff19fca7046b78cf61c34744455f840e34342af86b690470e9c78591bb13952086319862f002920761cc825490374f6c90a48178ba24b5c02f48158d0e4afa407c3d3072920069fc8a3f16211fbe2d384bc8fd32ed435447e58b3636cc27984ad0c1645523eacc830fa91f768948cb300111f5e004887b08a60c243e547d5963a2b7413747cb87163e9c89447bf86760e7430180b115f905c61e3849302e2046a068c67b01a11eee343823d1ead1e9e3e3851d0f990bce66282f31add1de60038f80860b142c2e84005800a1f3a06ac0d506091d76410877884331b9c10c4003863e000a057c807015d1c7626d875c86b31a241ac40b5814602d20edc14303b518f6405871c8c1701849d445b58b6a182a2eac5b50c7900662da8018803716d400d450f8b6a143a0a4c5b50291017e2ea805e8ba3174402f45d38ba6017a3d2d18100bd04e609c805e8b93172402f45078a0e017a2f9c5f300bd17de2fb805e8bf717ec02f4135826a017a09dc13b00bd05060a0805e8c6718cc02f46238c46017a310c62100bd187e30f805e8be317c402f45ef8bde017a2f6c5ed00bd142e285805e8c5f18bc02f450d8a1a017a282c50500bd1e6641680131cf11e16416801310691dee4168013177114c6342801d09b63da2002c02700090d76298835c8ef3125c44d4219801e0862001c003110502be40080ae84c30e44130410d887a))) (q (q (ReplayFast.packedGroup 6 0x354151935e8a6718c42eb813507d210a413b82c504de176c3a480170012092c30387fd100619bc1268533067215cc087827f0ed2016c738876713d2354431587cf0f1228542ab894112461cc434d4767938e1d9a3b4ca23144225043b3cc8b156a1a6a299c6310bae04d4214826f0bb6005c004838b059714cc13f81bb07d209dc16582c48c0f18c42eb813507d210a413b801704de0c6c16285db0e920024125838b0d2a27145f889c718ba285c4f4805b0c560ce40dd8533002609fc1e58d19058e154c303462b858a09bc19a85730f9e043c009827f09c24d443cc88668a6706ec299423b858e06ec82986630b2e00543068309046a215428984310476034a303c8030ffe1a548758bf10bb2285c82992fd106600542ff83fb06120e0424445fb8bf60052165c2c7059618aa2fdd19307690b2e3a482a300ca0c3c1658489005e0e042ff80b108024bf493d9195144203b450a805b197e061448a8607051114ce3b7853280b7016c0098aba80b717ec3a4878b157628946ec8d510f8e0ce417d888700b64cca398c1ef01a9049e9af81268d4b1e2c1804631826a0fa421482770bb60e2c318869199060ce2318d19104fe1574162826f0e9215cca4b85dd1896285450b8a190f0225046ec89b91a9e0bec31886530862112c22985ff009a49ec8ca8129049a04b409582a50eb22282329c86909121834a194631859618ae134877e8bf720a441385ff1792016c0db85fb019d05de4e38c8b158d033e09d89c302ee033c286805e8853005c1c885f915ba2f5c21445339c2e221c44187310a66019a214c38b001204d4a08801707221f545968b2b0c6217e400985a7164206ec315865321a210a44288853178618342188b1b0cc614cc3bf918f253110a600b839100121d2409a85f91656169c5908a21144a322c6ec87c50ace0b1c2149053214d194e3a485d921724d7c46c8431253118ae00b8391001204d43ea85f91656169c59081bb21a21a0c3c082c70aa610a45078c5d0c5617b49af85fd0ac6194c2cd84db0a1e2a2a315c7d5165a414c33180150c1a08d469186d5295e2c6a214c2c70faa2cb43a48d450bb2414c00a82350daa0e3e850858e82d30abc43380d5216212ec4928673280a1a6a0b3c5a723662c8209ac017026a0e448948ee10bf2169c2c08b20826b1d7c00b826f071e095409a81b71dc104d63b3862b08520ae413f801304de05a43a4838b026a288464580b1106617fc1fd8872826b1d9c315842905720ce413f8013058a175c00b826f063605a4004838b1ce2059c18480150d221a942468135086e4e142ff41358672215430686111dc204d42e946918e9210c41c0885510a632fc2ff86110f1613ec31a840115aa49ec8ca8ee111d2246c50a8ff1029624c47d8834c82cf0ce40098493092242e4165843107022154217860d0c22059c2e944298ece09fc3158013058a175c00b826f071e09540b4874900120e2c0dd8691002a0c243b48a210ee6122421884288ee70e2c3a4826f0ece004c315827f002e0e3c12a81bb02d21a4400a800906121da451082c50bae4e142ff843708511da664580b1106617fc1fd8447091110a642a88530c1a1e043c184288d233b841c5801704de0e3c12a81690112001c8dc80968c5746440b483cf00120e2c31583150ee621e40b6462b84fe05a41e7855d002e09bc1c782550e9200241c582c50c560ce42ee8e45143226e4348860d0c760c2413b85730c9e068c770919f09111a463a4838b001205a400b826f071e09541e7862b067209fc2ae8e45142e376434882fb1c8221a43c084f88d2300240b4801704de0e3c12a83cf0ed21a4486380148d2306c454780f505964cec0d046818f6a050a315c1bb10f612443528309002a18ac90745538a66160a0b4c55302d1158e18782cb2665154e00b87d507220e3c12a808d0c765104026859f1562158c26b918d0d024b6c3a341698d2209dc00b869104de0e3c3af82c50aa618fc2eb874907163b843b3801304fe0ae43bb860d0c22142c29c81690ba11dde2b9814b0a7a1ddc3c587cb1a8a283c50c8c5d137239c43e9c6d90c9d1f2e2ec85dd0a16220402f928f1d0d1dde23c8dbd10a2142c2ec8a21016222042ff46919136154e00b855322520e445908ee10b0301849a045539dc2018419c801704de0e3c36882548a4f1c3426e8ee4885318841264415885225aa017c431086e12248c785fe802f00bc59d801708290f6e89e8580802f17e416485a7002d0ba6285873c827f19ec653401785920ba459f8009002e00bc59d8315163244a41c58b351572223ca6c813f0862463c59780b114423a9c3c0875f0d210ba64258009005e2cec18a85f905922c64894838b116a2cd455c81bb05d25362017c2c90bf24b24164912903761ee401787c9168100be1ed802f167e149c75387810f06154c59c46b580ce04ec2e946218e1a3b148bc8231226d154e00b82c9225200240a188aa8a4f00bc59f82c9225206ec00b8b19071628840588b2f0da21a7c20dc0070fc900be017801687b7005c1ed802f11790f6e2fc82c925922cfc00984310f720f6c20d44e78bde142c241c6210ba111b60fd86b488370b2489481bb002e2c64004838b0f921b442eb80652532463c1658b2f0d6e02c4510814487b70b2489481bb167e004c21887b9002e1a3458c839d0012) (ReplayFast.packedGroup 6 0x4d430686110c2e18540a682950c6a10f455d8a23144235ec6bb80b10bfe0bdc12686eb044a396c1bb4295805e020c137827f0bae0ce40048017024e004c1c58143026a18440a6860d058a09dc2b9833506fe17642f385e5070a101c6cb8753141e38b462e86df07d22f0c14a85fe86ff00bc041826f04fe175c19c8009002e049c009838b028604d4308814d0c1a0b1413b8573066a092c1bf86eb049a269c17b85fe86ff456c3a88753070a10243cc911b142e283c6ec8c5d084d0bde84482e90f560e0400a81b101ea05040d042e9a1121a0c051873d0a1614342828381002a09b68c78084829b185c308860d058a1e043c1884f04a20934341873d0e7e142c2868505050e05347f385ff016a0e040fbd2bd0d55053619a85d90bce17942e98385024602d43a9927b0bfd04d61628277067215cc13f8013066a05340ac85d90bca177409a8385080e365c3a98a0f01da317421b88510bfe1e043c1824d0d06422405a883a826b0b1413b83390ae609fc0098167144228940588dd90bfe04d40fb87810f06094412681790d064224174801483ef37fc3e681ff05f613cc2c78591098e03740698067231e07da128c78b1595059e55d8e71159621420acc14d0c9e338c4da89b30f161e246458c5d1b2e3514738837e829b1e642f3825082870ae419c827f002609dc16281a302ce10243cc8159029a283c62e894912c634842ff864907d6050c42a8781049a10c4341848d0e7a463c27b85c30a09059e19c827f058a0cd408081670c8a185c30a86d90f1610f446c87510ea622ea0b3c2b9067209dc16281a304fe004c080864d028609340b3883507d6283c3c5878918ba39c436c416787f6100424684930bfe0e0426e86a304da3b920a1c0130f060fac42883fb144a124c6ec82fb209501c633f882b01a601c209ac2c504ee1b7c37583e9049a19ec33f92bf1ac612ac2ff4083802e0e442fc808315b902fe34187ab05d1020e00b8391017e2c6c0b3808307f60024093838b037604d42448309115504d61638380817f105400b800907221f545968437078a2cac0b3808307f600bc093889b164204d47538d230f02183416386210b36167c18584db01ea463418481f72326455405f4135824e005c1c8889b164206eca088083078a2cac202800902ce0fec125838b144628844a08c8b058e17e41858701061208d424482f702861b542ed8aa10e9617642c784b30992144409a43c58012049c017808307f637cc443933310920c3c70b4167802e0e443ea841502ce0f148684167802e0e44093842f0aa6019c06e81668aa7005c1c8842f098e17e42c785a722aa2c82217c009002e0e443ea841501060fec017812707160c3c10285f9059a07dc14b83c50ab6034c2d3842f03762c82217c49309120bbc232819b23560ae220ac00901060fec1c58127062a53646f942bd9de20aac344913685571cf49e4850500cd020e00b8391082a002400b83910faa2cb401780830f020aac8938feb024e0b1c32e830a8557005c1c885f90b4e2c840938083001210bc388831505561e04017838b03764914a6c87b7233e019c15e8743152a2ac42c786510b3510be15585db0106005c1c88a410faa2cb4017812728223fac3c587890bf22b7431f8bd700262cac3a58833142a283c62e8949058e0c2c8449045163610dc6908d23030b061431a88a3025a16f43b089868617001c8d742ab8106002400b83910faa2cb415587170e1a3faa155c083002e0e4400487d5165a00bc093867f1056034c1558feb0d6e059e0b385f8855700bc00480830f020c543f9888f1be5020e4088082852b19fc41588768107005c1c884150716002400b8391078a2cac09381bb052a0c2ca0880130106001c2c082aa852b1f545969155061e10ba041c127037600bc33185671c5a1d2c2ed86d109e6164403280d3052a020a217c5d922aa34cc88d8b1b0862104424442ab824e06ec00b83910faa2cb41e28b2b07160aac2ec91551a661a7c58d42ab802e0e443ea8b2d078a2cac09381bb06165044009838b0556019436885db0e9620cc214ce2d141e159c1eccc5d192a198a155c2cf011a2904033858305461a7c33190451636183430f84371a4634cc07685e30bc228841ba894b123234841ec82ab0b764242185c3c50012005c1c887d5165a2cac017812707160c546f987dd111e06eca6c84310f6e463c88d85d9233e163c332842f000e0af417b830b152a1d0a20ac89b16410f16648823b821e049a02dc573078a412a017c127002e002402d802f072208ec20a8b208477226c01741358d2a1a6c33982b30e3100be093805b03960024093805b047610a42eb833904fe09bc009838b026a0c543a480170ec639fc0db80dd005e154c076885507f6100451085ff236a17dc06745538c1a18442fb8fbf0ba114ce06980968853049c004805b082b223c2b181bb0f6e160403342cb9dca00fc2cf423b862a33344428414824f005c894884504dd016e00486310bae04d41f4842904ee09bc2ed8749002e14cc25984ed021e09fc1e5823b0672016c6458c971a89016e087827f002609bc18d82c50e92092c4f48a211aa21f3c02d8e710f1218ac2ab8a15124624c406a82a3080e07bc093423b84fe004c1f482c502021d24125838b0c7e0b2c16385b11006154c4cd8177125627a451087cf0476)) (q (ReplayFast.packedGroup 6 0x8ec50a8a230e6a39c4a5283cc847719bc152894104761d5c0f7869684770c6c33789871c72128c1ca823b12420f4c3c7828b03ce088c46742a5a6a22edc858423b8c2211e4428823b1445084618a82110fe908ee6bb866f0dca1d544c38e3f101d01c638b80708363324419c827f0f0253343cd8133036203d42ff838109120fec11d81a10282177430883ea84770ce413f860d0c6617741f54211992209fc18a826f202608ec03180650af60a942ff81330f020842152c31507020844a6687df249d08463a18eef216a19f4108827c8477404c9b887df0e8642d413e89d7011d07ee18a8711026a070e2f5913d1e9a37aa0dfc6871b7d04d638883151966449c39c87a31cea321a099c0b121d103be05f8505228e017c2e881990bf501f611d807c81db142c1c0407d81da020c13f82c5005e03bc22581330bb60f543a58c830aba09fc0098277058a0ce42ee8c4b0f023cf4434860d0c7601f44058106826703b4077802f024e002433e8107052a112c31d93a310d21ebc0d880f510b204cc0338135037e140c236813c837f19f44e741358a52130c66f813c820f0a743d8873e81df020c07680ef03fe041c0048681009a049a083c08301de07fc13f826f0bfe02c44e8840101da15740098277058a005c19a802f049a1bac08387510ea619f409a81c30f021cfc14381bf25e1070e2ff80b113a2100418d8e3f03864bc491e8d3f05b60da421a891b11f618d20e1c5ff080215740dfc9511436314c34841859c7e050c33a868e828738fc36286c3044a21f209ac6eb025604a40968385072a228471f868f0cea133c361410781060b1413b824d0dd609fc13785ff016227a420080ed0aba004c00b831b066a049c0808ad5020e285409a919524f6050c16e82d11c5d050e096812b1262100431a862d11a606140e18344826b020c13785ff04fe2b545078949142a0b1405889e904ee093408386eb01de07fc4e8840101da1574009801706360cd401781270012092c1b48433086a155c316867d124604d4978812d02861e0439e8ab1030a06fc33b88c903c2156c9c9418587a6154434741439c7e21f43644135850e1cfc3c08e2f054a0c02077c08304fe09bc2ff80b113d22744076855d002609dc1628335002e1d2c37b8ad5142a283c4a080ef049a3d742a0866f184a32bc22b81e7096e16243498419086a49ea077c08304fe0b143a582770dee03b42ae80ef18961a42077c08301da00bc093800907161e0413785ff04fe0b143a582770dee02c44f489b50aba24340a386830e7e0ce414385730bba353c8ca82fb0862194c607804d24464be4256850e81db020c13f8013058a005c137831b066a00bc09380090bae04d431f80ef0f061e2c3c4824d0286176c3a582c7036617fc21b80b108024bf493d8a2101da061450a41b3a1120c2a0a1c1b30d6e4552077c135010609dc162802f024e002407785d902861bac1f4824d0367164435b86ac828703bc2ec8127026a06ec2eb808304fe004c162826f028606cc2038d970ea610a20d9c5d90bae020c13f826f03f6288405881b30bfd07ee093808304fe004c017801700120e2c55d885110a62f0c21f85ff0c1a0b4c31f8335055a07ea169c5d90bc213cc02e8876855b178c0a641fb870a18d430c86e0828703bc0938135037618fc2eb808304fe004c13b82c5002e09bc18d83350012092c2ed874b028638b43e283430682101c20489eb13d2279c6ec89410ece05dc62e90730976200c339885110a624bc1ca85b906d622fc347414384fe1d2c2ec801304ee0cd42b3856b0ade050c0fd8409070a08c4276876884632aec428877110a507ee4198e2f141e317455d885301aa10fc4c7414384fe004c6cb83d9141d03be09a85d7010609fc0098277058a005c137831b066a002412581430ad615bc07785db07aa1d2c41888d9142a285c21e843f128224c46ec807b0aae1f1c494830100a60a8c20382ad11520d3425980c3273103be041801704de175c162802f024e002407786eb03f503be04182c50bae08c42b7856b04fe004c00b826f06360cd40178127001203bc42883eb1446288420384091aee26440fd839500b238fc7b7898107a6521a077c083058a175c118856f0ad6005c137827f024e004c19a802f0012186c0fd82d301de27444ea8c8b144a365c73b8abb155e214a169c369044a236488d86350ea610241c241fb849a1c340fd42318106005c137827f134e17fc093802f00120e2c0a641438106005c137827f0bae049c09a801304ee0b1401780090716050c36f86eb07d207ee126827f134e17fc84482d303f608c432b42d3849a001ca5e91368287269c2ff81bb066a0404125915b0e9607fc0a682d3028628845128c8b1bb215a441a41439576214430d861902850b4e8ad874b03fe19f44d385ff0ea61d4418d833508620e04429911b0a7a288c5108a25081235ec6bb89911bb20e141ca80590f9a236c4c0886705a601d41bb94c5053e0bdc39e87ab049a08847b783d30d1e13f405585c485ef142405080ea852b0c3c2088e6a829b19f40dd814d07020a542089298852b06ec2f782950a0a463c0678066852b4c6400a86230ba10536285860b09cd050e8ad87530ea201ec31a8929070a0c0420487c10f9904d62eb808304fe004c13b82c5002e09bc18d802f024e00241c583390286) (ReplayFast.packedGroup 6 0x6cc99e406b80722cb45918b2b0ca61dec5d689ff140a27f44e38c8b1bb23174035807d0072004c595874b10661bd45208ea316363d840a082791ff20de425741418072004c7518b1b1ec22cac201824b02be1d2c52088b90f9e05a458e407d8072290459587e11d462c6a035c01300722cac5208b23165a194c58082ff0ef61d2c5d689ff191620cc0af83fb0f72095c15c8023164243642f2832f088a173c1f88863028204ec01d82a32526019c40d868305d238f4035853700f9095e0098039165629045918b0105fe1dec3a58bad13fe322c419815f140a37644e386f50f7218fc326866d163a070412b805714ee1e2413342578ef6057c5d68a0512f237643a586f5125e22e428f84571bfe0d0412b87811c8e13d217fc0130ef61d2c5d689ff191620cc0af86f528ea1f84a4b85e110c6099e5d68a05194a37644ff89c70dea0acc17f869b0f9e099c27789768ca72c9c59194b316021bf401c8013102627fc6458b271656191459090d9065e111432988331c8a0fec03883f28ca700e40098b2b0e921a0c3cb82e9016a044c81585ce8c9b057c34b8f8b05661b82324c30d0029191675f8ddf06c518c618d818915761882315c40703de3812310c0130c6a094466b8dfe8c27412c1f045c7883a13f4052861b0b8d06f60098079218a06f2307c01315a5181e0f384188bf7418c12a45f995e6418c5a345db8e92175e3cb82e8896b223c0dd92170ef10dc68d584b501ca0dc416445bb863a0c6c2ff9063059116e620381ef26b116c6009878f269916760098409191e05740844071827639fc0384233911e0c541d7844f22de53341198825248911de009826108ee2c0a2c2c61f0b3d15ee209857a89ff223c18a83af089e13fa009c039002512361c08015036a12322c1c6ff04ed16060f2825e8073324401c444f836a113c248457b8702123a2bbc13b1f4915be12a85a904ed10ae1de8f1883a71f0c91a81d327790fbe0e083ee821f11c492b4039821e10ac01c456b91ea2a7a2acd3db070513b631683d310bd0bce0f08c62839f0bcc0e78cc4885b07e42ac44258b4e2d6201cc4ed021e109491a8039085a07048c545698ae6109a2a9c8210609043e08784ec8aa31a0c40684712151151e81e880c860b0c142e98141002902f690980bd28b1150e2e885d315624ae2294cab10ba1141e34194af101a11c626d847089db2f5c01044d19d16155220fcb3b164e2e2418d8f2685cf0b9c20f44cf858e2762261c7812232085483d44ad844647c2143c60f050d12ae5e68576805300a4012802721ba290224fcfb310ad120e30f8df509a2167a23acb05062e2bb2236c8270c32151c2df445f8c3e166a0dec7a70379115e2b785230f9d10ce0f68fae885f188c00a41398272174a0dec1bd0f9910a61b789931466532c12581c0882b0a7c04240518cfa041c3d48c03014600c402843eb84a6533a18fc31f0a850f6618e83d310722474a7b839487af16b457a43c98e9a35221e2c00d093e1df21c8cb730df62d5a1bfd3ff11e10dae2cd859f09b620548c643698d12140c39e43658a0a017c038c071028253321b1cc8116390d362ca8a9500bd0d1654a90e70e890d0e56485d08683344c34d42f78a5e161216dc50709050b4e12a85a906710526572806681833b2c9c8836280c7018c1938a4f0b2a130407d80e301824a5c0a442d18092086c14242a583761eda065c8270c22247a037c06f01950a1e309863484fb201c1eb85c084b73e04459845f1765084600e8ef11b3e018c28741fb9796166a0d8c1b908ea4df20ccd0a9232e03620a1c80b0d161a2488a412b9fea205c1b24127840e4d1c4df40c786be1674854408380be17440cc8df880fb4f143d24075816a2f12038c13b057a3bc43d2402fa06e1cf200bc07d0396002403e8315002e020c01781270716175c648801304fe07ec12680c7155632cc1fd80710bb606c4922857f0afa463c03a82bd0c3e4b0a03ac2770dca19bc13785ff01622744628893b08620c6c19a81010422096c4a6894f12a225044c38989143642c409580750f1e050a095c587020204ac13e81790c360054177874309ee2a5464b85c284fb0adc3168a1f21c904ae09581290b7618d441b87570709096e13785ff01622744628893b066a0f24541812b050e050c3a1878f0a1e18b424a88dd056e03ac87242118b1204b467f41b199662aac18a94cd0f3639d43148449012e168c910922320862a243ed827c80e306ec03840c781060e2c0048127005e01f40fd824d192209fc00985d704ee0c541378335002e0ce40d882110dbe1c5c2ed866f04b60a9411d80c705560b447388635070a13843ab81ef13910b4601782bd010601f4648827f04de049c51080b10bfe028c95e918d0f4a034c06042bd8a1a1a2439e42ad99de38fc26584cf0cbe02842868bb5287d0aae21e878f044a2b0a063c799141e3174063843d157d031e3cc8a0f18ba39c418d866f142a261c6bb89311282179c204814b04b618d431684fb055618341569073069a031c2c542ad92363fc415e85ff086e3f9a155c66f066a348c42a85ff06d2028c1558ced0d12133c27180a1275a1a3a11dc0130cde096c13f831b066a17743088e390476014c2048e7707d62854507878f130e31742c485871ce2106431a82b703ce232448d828a8477184433782a504b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf427b873f102627fc6458e77279202d484489fd18ba264452c86b902ba2dcc2ee861101961cd463f8c8f0b86529435f83fb0306024c28885cf0a7a143c176851282bb2e048aa888f058e001c199407d8072004c02b807d17362c5c2d781ed02ba37bc6db8341100a1764109c4b3128610720aec01300722e6c58b824f13fe271c3418b950f2e1d2439e84f71916409c2708a6d1cee128c4948a05194a07b46188b630026093c4ff89c71916409c2708e7709b223a41ca899119a61cbc0f69073008a0c7c001841d068e0f4c417902080fb015c03e815d0402004c35c88131b6e27fc2ec85dd191602c441983fb02d22c2c5828b110f2e223c16382110342166c2cf866109b64bb42bf84c90b2d068644790f1000d05a60098db70bc6204c4ff89c71e06178464584e1072a25a4251892912160dd41c289fd179e31745028ca51322334c0f68def001e0b5440188192456318c31a80a50c3240a448f415d807201f402b85cb162a390c39388130682200c40286730ce227fc259841d1b26068401c80c30b96204c4fe8c5d13fe252c58a816902b9068601c84bb16c105a601c80130b96204c4fe8bcf18ba1ae415183fd16a24e645bd8611290a2cfc9158d4b0f0d057601c801302b629a425183751242255c32f840d014a40cc1ef885305ba0a2209dc01300aa148429185190d32437440186730ce240842e288e7014a1a3a03ec0130e92015c35c8201102601f44ff8a0513fa281c4e38c8b19a6329462e8bcf137200a409d87570eaa02c473b84770d060e140a08b1116062c143cb922b2112028c05a88570c6a0904218853d19ae186400a815d1616177432785ab1175057636a8007036a03e40d0414180261d5c40989ff191639dc3aa84a312520c0c1ca896912160e144fe8bcf18ba28146528cd3138e07b4007825f212a48ac10b882f0c6a0f4c30c87868277004c01c881313fe271c669802913fa2f3c62e86b91c862cfc18d922b0276008c5bd886f0c2214842918eb90f0d04ee0098039167e204c4fe8c5d179e48ac13087490d722d8442b85ad259e2bf416381b280fb004c1b3874900ae1ae440989ff140a27f44e38c8b19a6329462e802900fa39dc3ab87550162128c1ca890b1252257c4f18969001e04ec585861118fe14b465b413b82762c42007c1ed05aa0c0c12f822b001e000c3398da305f904ee44787970d062c141978445016a422439e85cf133e2b6c280847b070501f601c807d00462d44066d0630ca901f601c8b611d7e378a035c15d02be0d3a02bc0390d722cac5208b23165a01ac58c807d04960334009813b0ef61d2c5d689ff191620cc0af89fd18ba442c5e78a051bb2252c4e386f500ae169c2f28e710426188415989671c4904ee009877b0e962eb44ff8c8b1066057c37a94750bc2084c009877b0bc22eb44fe8c5d22162f3c5028dd913fe26443a586f505660abc6ac87c71006201433881890c4218b44be8761121213f4a65836f06e6213c79d40cd80fa01ac5968141164e1c441258b23062a05a401c8013164e2c645918a4116561ae440989ff13fa271c6458c5d179e033441888330bb2057c1338b210bca39c410982a305664d1434b8b1b100a1e5c89e8fb305d2019c42b813b110210c43998fa484cf00e40098b2b102627fc645883307f620c44fe8bcf18ba271c5938b2314821ae431f888f0c9a19b440281891f661e5c89e88571552019c2188e5e82832c9c03e8711049601ac58c8b2d16460c540a081690072004c5208b2b0d72204c6db89ff022617842f18c8b111e20cc10982a3268a2c6c3cb913d0ff2019c12bc57d037215ea109c013102627f45e78c5d13fe271c1c28863120e0c8c21b807f1f660c941144141807201f418a871100d62c645968b2314822cac3a487551bd61e5c2b391271642044c308814102d31bec58e41418026204c64789fd140e31744dc8d230c9e055c3d9407d80d62c64591807d002600e4595877b1602093c4ff8c8b0e9620cc0af8a41165a0bfc4fe8c5d22162f3c5028dd91296271c37e80570c7e17947fc8e71004618b443189690566315471240578026057c3a5864d100a19cc0c4862111ca246c4a989950bd2015c144840b086e00d46f8407d8072004c03e8b2716462c0412789fd18ba281465289ff19161bf40358b19165a290459586b9019a36dc41985d907f6057c0a0802316422c6c2f28e7110c60acc16a88570f2e10c41748e7f0276220439983f4828300e40098b2b1646093c4ff8c8b10660fec37e8db70bb22c9c4fe8bcf18ba271c52086b90c7e223c326866d100a06247d9879710ae10dc58d82e92792216c73f84e7002a06e460940cd80262c9c5e78c5d16321ae43a4879705d22c6c82284370312127a03ec01300722c9c5918b01049e281465289ff1916271c37e806b16322cb45208b2b00fa36dc41985d90bc2178c58e80cd05460acc9a28ac1055e084c34d8b1b042a368c32b84b30f2e1b5457480d30b2d033600980cd10c501f601c801316462c041278a07137227f462e86fd00d62c645968a4116561d5c3aa807d191e05040118b210f6618447388157294a169c1c6414180721d245208b2b163a0b1c0a08405163616b40d98ae88283004c3d980cd8b5a20f203ec03900261d245808b1914822cac41781130bc60e5458e88d5058e16b457480cd107a) (q (ReplayFast.packedGroup 6 0x39dc6cb83430e963c0ca4b833306ea0c9458543438026204c50389b913fa31744ff834114b22dcc1c285dd0c22032c8da82510f7a4c92199d497037d0a9e09e81b380723bf209ec01300fa1ee402b83e9102627fc50289fd1916376462e813d016239dc6cb8341054e0ccc52c8b49070a004c492824b0f720fa475181b301aa2cdc3c082310f990cce00982a7049601f43dc83e9027a0d0402b881313fe322c6cb8e77016227f45e78c5d140a37644e3874b1e060e1449280d50f8e1e04128922b08ce06cc59742a7827a01f43dc83e900ae0704199801300fa1ee40e083e9027a0d0402b881313fe322c6cb8e7713fa2f3c62e947514b22c343418375058e522c1538b37277e04340c485568683004c3a885e11b6d0cce009881313fe322c6cb8e7713fa2f3c62e8a051bb2271ca3a863f0e961dec0df8f030bc20e141ba89250d060c9406a87c7058e522c12882a724562c0a192c0131a6e204c4ff89c71e0627f462e8a05194a26440f68def05aa41cc40188051032171c2ab413d807201f43dc83e9102604f44fe82c708ce2cfc8058b5105ff00cc0d987ad0d9a0bc6003859a836700e42338683066e06cc9d0850704d20dac8fc856300cd06ce1638683211206cc39f8007099e0a5c9cc4033a97a197495e8007002a00cc2cf413d80722e1403e87b907d2015c0e08e4324ea00e434182c7297a522c1c092bd054e2cfc84a83fb07e60fc471e813d053a470a153c6831e0a4a4c15341bf8dea06fa0e1c3d3132506fe009881313fe322c6cb8e77140a37644e394750e961dec78185e109460e141ca8929131a25a42ba8e251bfe1f3c0f686a480fb06fc12e8039002606fc5368b87172a2e6c03e80570c7e17b45b186fb102627fc4e38c8b016213845a981c307f21d2458b883305e236da174c0bf2a0d084e30f85ed06850806402821283871e5c05f82bd2112028c2178876837f070c0df81c300fa015c100832505fe2ddc174833307d2204a199c0130d7227fc4fe8c8b016231745e78d45169a17647518b3b1ce2098442b84310aa61eb414e8fec85d3004c5bb8a610e921d5c3aa846707d22cec409831b13fe27f42ce80b118ba2f3c1ba8b4d1ce2098417485570f02185448f42ff84021c4418a94b301f20bfc2d3802116620b2c772860d1042136c09882351b3a34b42e6812f10161e948b8899c85ff004c1c888131b6e27fc2ec8c8b05fe4b9a192c03900ae01f40e182011df90b76009843700fe32fc1928a78840317b410081af0c3e0b1c22f83e909b6204c4ff80b1169a0e0443b93d30aa50ac62868746840300e40d78b92838701f402b81c317020ac40118b49040200e40098b851702176c6db85d905fd0ac601c8013161a2e142f6888f16b20804500872f13fe2d2464582b110660fec2d68af503763d9c3338c13085d0ac63a48090838700e4009807d00ae1ae40e182b108fa2e4c530936716222ddc40981ed13fe28144fe89c71916329462e84e104ce1e6416a837509460e544ee892912d214b461885570c2a21443c082e90e923e8c2788e248563070c011807d00ae0ac416e82010026204c6db89ff138e322c78184e11066099c20485a50dc20e540f685a712d2389217fc5d70aa61d8c73f8447053a15da17ed3cb1c490b763a485d70b990ac601c802300fa015c2e58b1516a2204c4ff89c705621c9c7d18805096610742eb80c31cfe17dc2ca42b18072176c5a84279807229a418d831f167e249c8318afd008a368c1588c3084cf004c9a890271615070e03e85ed0386223c30f859b0b3e19847b3866509b615fc0dc84c9112a165a0e1c039002601f42f6863f00ae11f45c98a6126ce2c4440981ed13fe271c6458cd309c2409c04887491a8a01ac370409185d242249498623060901f603e8091037f2e040d7815d884a2dca048c07d01220fe45ca40918122204c37d86df02ba01f40e183e9062a2d5c07c802108f20f1c1658ee50f02158426d81bf0a6617520e1c813035e0fa2048c15d00ae01f404881c3045750845bb41c3812227fc6458711062a070c1c880f91c89070e009831529661c4404889ff1916138473b89fd179e317466989c7005203e441888331c8a4b9c2f083fb166a0e1418d8261245618d422e87970cba3c3c29e8ec5045503e63a481c28123004c4ff8c8b09c227f45e78c5d01221b7c37d83e9002639dca598315111e099c41888330bc20fec526896516620e14130922b0c6a14f430c838110a2123c3c081b91cfe449a048c013007227fc64584e11cee27f45e78c5d0162334c4e3802901222d3475186831676098491582c701f220c42ec85e1070a18d430c891f0f020eda07cc0130e921d548448385002a001c31a859b0b3e186426d937f01f102460098c5d062a223c1338831106617841fd8385058e024430686190c36167c31a818f059e0052048c013062a1c4448f88550f0210c489381bf01224ecc11a812e84cf1c443a48797224d057601c8b9300fa52cc59f815d1df908ae042801482bb00e45c9815d233200e45c98711297a0e3a0aec039062a1c4444791270ff62d843c087a30df61e7c40989bb16a101f602b807d170e0574100803900262c345c08b8510261cbc6db89ff169217746458b7310660fec5ac82c707ae223c0dd8c1306150576100803900262e14341874917021e5c586872f1692) (ReplayFast.packedGroup 6 0x25244c290b10b0e0f6215fc0b116a605a41ee42b384661b8c035807d0052204c4ff89c71a22059c00986e30cde204c4ff89c7191609e44fe8c5d140a27548238315111e09d41598e77112605e430d94cd10aa10c415f81c305ab491456d857f053a196a15fccb317ca2d0a159c275163605a41b1427980261d5c41982b30d2d09d600986e3102627f462e8a0513aa27fc1358405255109ae0098c8b268a1b8c33790471b22224c37c907c846709ac11989fe84d700a4133d401102508ce03e8029164a01ac0588b4b02d2083e57b85ad16b5070e73f86010372104c0d087e682d3223c0b441bf865e1c4c178416991120a948c741678bda187c294845e82b70c541d78317027645bc55881e1011e4fa4612413b8b36001c3ec9218805700e40098cd3138e19bc3718a690a9e18b44ed831f132645ec1e981e70056309203ec03900522cac035803900262e343718813173628144ea807d1726400416c89f080fb00e45b08213002600e43dc8b8d0cde1b8c40989fd18ba28144ea90470b622f3c4ff8cd3138e04ec612869920e61d24290807d02f248ac30d815b02822cfc42a827504d610ec22d8b5080fb00e4534854f0c5a276c18f807c827700e400987b91322271c5c6866f0dc629a40f081e702b613ec316813b11d20f4c02a84bb1f16264c79a80af0a321a520adc01300720c54447922b0c362cfc42a8317075e08cc218876302d904ee01c801303de079c4e38b8d0cde29a42a7862d13b60f4c3ad899306fe0c7a03ed17b0eb501ae09d807d005201ac00993fd13fe271c5c78b1703da32ec5ca8d150e92408c8bf8c8b204e02c45a984e11a2228144ea8ca502b639dc1c28925186206045b1814109ca3c14392415b8bda216c09ec181028101ae014863f22fe01f409d93fd13fe271c6458cd31a2204f40358497162207b481184b313fa2f3c62e8a0513aa056c2f6858e82b7004c01c84971622271c0f69023096619bc6f7874901624ebc64584e122fe344473b860f02f248ac30d8da726fe083c38a89d3238101ae00984e117122c3c3a5877b03da409c03586e106ea51d419281be827b00a400993fd13fe322c270917f138e34444fe8c5d140a275431f888f027a19bc8238d9102b606040a087491cfe36dc6128e5d02961b840f3833d03860e520adc013191613840bc81b50c52224c3328e770bd9050644794cd0fe21fcc2be8648827b1ee48bf93fd13fe271c68889fd18ba28146528b0f03da0b54109814102d104ee01c802922fe4344409813b163628144ea8029164a4cdc8bf888f0c8a0604394918309961e04188918f0342166a09dcb2d005245fc592881313fa2c045e794950c8a2c6203ec039002600a45c6866f17362c54595917f27fa1c9c4ff8a0513fa271c66989d518ba16c4823807d172600048008c611956247c0c5889680fb00e45958b15171a390c81185210f7201f45a884b30e9229a4437831b167e418c78294cd01461c54a418ee680fb00e4534807d1f26219204ec03916a229a413c813b10dd024610a812e80af0c6c631815b068d00a6014809d02b900a600980570faa157442586b901221ee437a8bad13fe28144fe89c71916334c6ec8bcf005204f43a583411b2e525c73b883306ea0fec48692e708961ea471e826704963a8c0b38b3484cf2c2c6f7881901420704762413d8072027477e409181220fa40e580568123027404880570faa157440989ff191602c40e58b4d16ee39143a490890c7611aa04ec90d00ad024601c805703962e4a03ec3ff1131015e01c80130d72015c03e809117362e1c37a874b0ef62eb44ff8a0513fa271c64580b11bb22f3c6cb883316a6102409e851b0a3e409c7c58dff0f9e1a6c58b880505ae027475183011682248c1b78dc712b208060c38442827b004c01c8b9b175a27fc0588b531916365c4fe8bcf140a37644e38a6d0dea1dec2ec874b0d7204f458b8ea31682059e18d8167156e1f1a0b3c4a313c639cc43385450f2904f67d182011bdd024603e8057027a0d3c048824b0666059c1ea801316e6296440989ff140a27f464580b11bb231746cb879916923fe45ac857304b2099c6db8d4f0bca219a12cc0131a75059e009805700fa04f41a780910666092c37a874b0ef62eb44ff8a0513fa271c64580b11bb231745e792b51b2e20cc204825926a2169c2518385168624a475180d516621f3c321816684b3004c6cb874b0dea092c97388b91d4637fc3e78b350f161e2406a922b131d0246048825902b9099e3a48751273a05e417442598026024402b807d069e096440989ff1916365c4e3813d0e961dec1338f03106624bc204839512d2169c17e409180720d3c09e807d0f72015c2f686830122143416d85d100be188c94980150e7a1d1c9d0829d18e9024600980390d0618fc12c881313fe322c6cb87b90096024452c8b4910b64af494982e90e9236dc419892f0a220afa048c01300721a0c31f8259102627fc6458d97138e1ee4025874b0ef63c0c419892f0a22146c8138e85160a1e0404892bd057f2a2c3bf850b07020afa1a7c03906663bf21a1c0390e550cce09e8212854f00e45b0413d80fa015c09e82a70666057400986f50e961dec5d683410bba178c4ff8a0513fa29546458dd918ba2f3c6cb92e7070a3a8c3188b348667004c12c881328ea0d044ff89c71916))) (q (q (ReplayFast.packedGroup 6 0x28144ea899119a601ac6c890471aaa02dc3cc860f072a128c02c84d906ea185c73888d5121224844c0891f10aa0a2c3c08431030608a40f8804f044e099e00985870bba13f42e1422780261b8c40989fd18ba215421888f500e20984113918f1c260fcc250880b019a23da027cb2f009e2c120f8c807083a07c470c404f80260ebc07187d1092a13f402785dd0b85013e01c8689062a0af42868ecb009e1d8c0b68747094a3b3c9c14229802601ac3718813005227fc4e38d110cde322c13c80b113fa317450289d5016e1e6430786171ce2264c128801306322154218822900e21aac130c5f30ec60d92128c0130bba1c3a114c319208a3dd48d240b780261b8c4098a0513aa27f462e8d5513fe3644058866f138e322c13c8bcf19a62d1c05b859d1326183c251837502f248ac49094cd166a0a2c2fc844503e22c2c04ec3af003e038c04e801483e307b492190231a7a126c32f40b780261b8c40989ff01622d1c33789c7191609e44fe8c5d140a2754652831b166a02dc2048e77191e01c42ec8ee70aa502de18d8b3501622d1c22283191aaa364437187b90c1e0e542518179063e24a4a66849506063c3c07d90cd071210cc58540378026004400786e30cde01ac40989ff138e322c13c80291a22281c4dc89fd179e317450289d513221ee45968b211b22411c6aa80b7100e00dc6b485e7163620d41fd815102ae044c03885cf1632062431a84fb045223fc4b388f5049607c434c849b0fdd08ce286860d0a7108a658c880716021ca410f8373094202b42c541138026179c30885870b86193c27e85a7095502de009806b16422cb400786e30052204c4ff89c71a2227f4645866f0022264c18c80371ad2179c58d883507f6405c03883f3133a0e0441080a98a1614e201bcb21165a1b8c337881313fe271c645827913fa317450289d50c1e39bc58d80130072364459086e30c1e218c7388c8f16321764089855300e23b9a007c01100522e3c00789ff04cd003e007802900d62c945ba9401002602c45a587b9102627f462e8bcf006e098459c9063247500de0098c8b09c229749a88799070a277c40989fd18ba14b40098c8b09c229749a8879909b22644058838513be0dd447180a911ea241c1ca88d5006e08a440989fd179e31744ad88db100e215c2208373015a16ac07540a98026204c4fe8c5d0c22032c2c485dd294a1e442a48fd7016d00de403819d0839003e014806b164a2dd4a00801314ba1ee440989ff13fa322c0588c5d179e4d443cc84e116960e141ba839513be003c58780370152264c336881900e214b4066860d0c2a14e46dd850504c2267c59c40cd8026247c9bf8781014214343a38539053a2082054ca5d06360c7c59c8495075e111407140378026317430885dd0a5a1e1a007c013102627fc645935109c21e641ca8969070a249448388af06ea27f462e8a05194a334c4e381ed001e30c4631831b13262064062802b8b4e011a008c03900261ee4035802916562e345bd8b9b0dc619bc40989ff140a27f44e389d518ba2f3c82385b1002205c4403803707a200ac0668b3f031213ec038823322ee126c2c580a9015a04246a183fb0862270c1fa80a1053a143441085388467004c371881313fa31743378a0513aa411c2d88bcf100e06242a789db09f6255446b89ff138e334c8bd875b00aa10341a4819d8b563862066c3af0c3900ae00980390dc6204c4ff8a0513aa27f462e85b10cde411c5bd802b1ce2033459f40378072004c5c686e3102627fc4e38cd302e2201c8bd8a0513aa27f462e85b10cde411c5e7894b16f62d4473784fb00f623a4490819d167e4b3c03f8df118fe088c01b419d8072004c5c686e3102627f462e866f140a275482385b116f639bc27d89ff02e2092c3dc8367005623d40ce84cb17661952015c587005505c60098039171a1b8c40989ff138e19bc79a899316a20c6c59f83af088a038c7db845b1962085407e8c5b002a1e0404ec6a9096645245da4011802600e45cd8029171a1b8c0358813140a27544fe8c5d0b6219bc8238ca513fe264466989c716f62cac53487b9162a390c393802324824fdc3a4852110de0c6c59f801100e2267c2f98364802300e40098a690a4221bc19088070c2231fc3be8499013a004203ec013083e1d2c798406b990600e431f802900d601f40b8817d21a2204c4ff89c71a2209440af82331729057e009866f102627fc64584e1138e1d2c3bd8f31197620cc7c581e702be203c4974233807209440be881313fe02c49d789fd179e317450289d5046617b430f85530ba20a74223850d0a0a021e95e80868467004c01c817d01624ebc64584e1138e344473b82330c1d094600980390c7e05f440989ff138e344405893af191613844fe8c5d140a37641258b89171e1d2c3bd883302be0944370864d117214443368dff0f9e1e0406a8a8b12461434285881907023c3c0504251802600e45c4877b02fa204c4ff8c8b0e9620cc0af8b8f01624ebc27089c71a2227f45e78c5d140a3764125834109460e1449480d50f8e0944119c1790c3648ac9bf8da7285e1c520b8c02902ce004c1598b2d14da08cc33786e300d60c54447807d057e24ec5b185ad15fe0c5c44481bb054a32cc0b48b41208a0fec2188b531a860dbc0728223235605c4061806706920a8c499892d17e2) (ReplayFast.packedGroup 6 0x271c057833f067a2b6486e4037806e01c41c0862f0151004601c80130cde09bc13f83350bfe0c74058840113a2288482385b11cde18b403d863511aa2484008806b10660f8c9ac8a15141e3fc44c3894925e2053c70c406b8026100418e875700aa1e642f38a0f127a33e44a4814f1829004601c801304fe09bc2ff8401066a004402a883307c64d6450a80c503de25043ac40558eae2d92008c01308020c742f380c91279003e01c8055001e2e14591802916fe00445c08bb113fe02c45a4844b14be003c0ae4055801e2c8c0148011002600e45bf8b8102fa2e1c9b0805516e631845c28bb113fa3174428818b0c1a10c44ff80b11692322c6cb8a0513aa015c1a08e7728ea4e7416f8eda80af17b402783050a1a141414e808680ab00e40098c61170a2ec44fe8c5d10a2062c4ff8c8b1b2e28144ea8dd914b22f543cc83b9273a0e5486282df12de184a008c1cb0021013e2f685d0802300a40078b7f250600e4009804f0022003c5c28b8700522dfc5918a59102627fc50289fd1986322c66980b113aa31745e78e77169231045ac80550c36007c59b93bf06a63dbc31a862d11fe015c2c4899308c24e742f081731a8a0294055834b0d8245940e24057856e0614427836e803f070c78294cd0146007a02ac013111e2d640e1881313fa31745028ca516fe247c9bf88550f0210c400f8b3700aa0bec18683150626001c58691551ece087c3908af480ab223c16a401f83863c1438a8141003e0602027c011001e00a45bf8b23250600e42f68b85102627fc0588b4900e200dc076805e806f0984038918f1f4a0fcc14b92bd00ce14342fb805e8023003c5b9802916fe4a0c01c8013001e2e145c387b900522dfc5918a59102627fc4fe8a07191631744dc879917aa004406586110bba391439a878f0d7e147432785ab02fd004601c8013001e2e1c5c2802916fe204c4fe8c5d17aa2c8c4ff80b116922f3c3dc8a5904c201c401b918f13862cdc9df801106a6062433686750cee18d435d80a10466033201bc26100e2267a008c039001e2e1440989ff191600a45bf8b23166e4efc00884071cba0ad484a4011802600e45c2881313fe264c4fe8c5d17aa0d4c5e7818909f623d42ab88ed0c6a23fc4698c8b0f32281c4dc8a0513aa3294669939d10c217946a2851d002207cc0ce8c628023524c10f82650c9e0dcc08181aa801f00e4014806b001e15740088b8d16ea17743bd81cb1711004601c8011009e01ac5bd8029001e1f5401c80130aba1b8c40989ff138e2e4c3a78d111296334c337807d00aa00dc5a8831d1a82264c7b7800307b100de01c80130aba177c02a86e3102627fc4e3874f140e26e450289d51322334c3378037167e0c6c7ae805713263dbc0f3858907a61aec4bf8287013a04240a8815709523384327409d8026177c02a8155029e193c2b684a880fb00e400986e3102627fc4e38b930e9e344450289d51bb219bc2ae809d063a264c2c480b70ae21d34897807c816f004c371881313fe0c747b7866f1326271c3a7894b072a0f644b481e70fde1a6204ec03900262d444e3874f0cde1b8c2ae8037167e0c6c7ae89930b12016c2b8874d00fb37bc3ac8ca90f9d016e18d866f072a128c1e9892103ce12b201bce030dc600dc23f861c809f1b8c014806b0022204c4ff89c71a22003c3ea804f02be2dda027c0130faa1574371881313fe322c73b866f138e09e405889fd179e28144ea85dd044e525c9808835072a128c1fd8921006e01f459d880707a6079c1118e3f06de0734171828a806f0cbc26182c28023072c007c039002601ac014800f097e05f411c90d1102627fc4fe8c8b18ba2f3c0088b8d1712089c05884e10f321d2c3bd94971ff24ebc41985d907f6154c009808d059e0a746dd845924562ce2008c039002601ac00784bf005205f440989fd18ba28144ea85b10cde411c6ec89ff21a208e400893631726247c42992d90c2e155c2a7892312e200dc1e88897063632ac4c9805b17e900de009803900d600a4007817d102628144ea89fd18ba12fc33790470b6208e4868801126c6247c30b84fb01962e4c258885324824ebc1258171086e15aa008c013007212fc0be881313fa317450289d513fe271c6888bcf191608e405884e10f32125c9d7860f2456369c8318eb6801f01ac0148011001e00dc0278b7d0dc6089c40989ff19161e640588b530cde271c13c8d1113fa2f3c50289d5194a02dc07e81f1162e07dc04e8b4083ef39cc112846883e319bc0f68e2681fb19bc371881313fe271c64582790f32089c25189e312be24841ca83750162004c33786e3102627fc4c988d516a627f45e78a0513aa334c4e387b9051607c458b809d168203f4218838106de350c29e8223015a1e4c730868e81fb1b8c07e844306de350c11180ad07a61a3c0388261092a07da07ec96f0cde1ee40bc8077299a1e4c78786c31c7e128426a83d30cbe0ab40508e7f0a1a17dc440409d888a433407e94cd0139089e00987550bca36da05bc31b1682111418c86e3102627fc4e38d11140a2754652866f072a128c1c2831f13c612541168b1703da389c24a86e3102628144ea80b70c6a134c7098cef042a1e041c48f0f01f502de3dc817900ee53343c98f0f08d203ec82a404f80261b8c40989ff016219bc4e38c8b04f200a468889fd18ba)) (q (ReplayFast.packedGroup 6 0x604189885c80b70dd4155831b0cde069c02d893b13a204a20d5c26f02060cd42ff83c3063a28bc50a8a0f03ce07c44a4817f8b0e0f62054c1ff049a19bc081874b058a1d543ab8335105e178c02a8375015217fc00f82c906360aac3ae83a102d209540d3805b0b6e24ec510817f203618d20d3c1cd044a069470089d50253288480d834f0aad02a633780b113a228841a785b10df218d4048c61b095d01de44785ed0c3e00dc33285d3205e167a002c74b292e28544a08697141e258c50b8dd90bba09446a88d4f05ae0012036c09107d2003c0ff826f0022024416281a70672093422a810303fe0b143a5855d292e2854315884b00620b2418d827700ee092c54e944b038214c42ff83fb08d64af40364077a92e285c6ec874b1a9e354416b8573143226e45078963142a35ec4a085dd0602248c494890512b227744798a530f2a0dbc03b90ff07be110c2d480a90c9e04a40d541a78672157408185dd0e96525c50a8941142e376450789630cde44bc65d8caf1a2a35dc2a08277000b15cc1e484b7000904c618e826107a61a4c48e82b48123072c008403b8bea09bc0818131004652cc164401180220fa400781ff00220afc1378231020617d4162874b074207b49ac8409080e0fec19c80910bfe049419a81a7142a285c50789411bb231747d1803b0592100c0ce8621070a12ec13b403b888a0cbc83185cf07e238d401d848e834f1a0c72281a7053a0ed428692be846307fc19c82bf012217fc1628ea305920c6c12581030e9617d419c827701f2069c50a8a17141e35ec3158dd918ba06246a88d4f08061e244c780d4834f351472285d90aa503e611a87ad088e0a747ef409182060b1497e80b1153a285449d8a210742250423385f50206125c3a582c91cde3d8416e4011801e07fc0088183049a17d436f80f9012217fc36f86830f2e17ac01b8ca70b063b141c0821107420c5432e913d04da470a048c00f04de07fc08180b112762b5450a8931185229d40f083a129660b24048807e81f307fc2c180f90741060e372827682bf02c449d81330d7a01fa0aec103016228842578131086208b416440f1865e4334389938e814f01dc0d380a70c9d004600781ff002209342fa833904de040c11880370bba18440788e45236a28545078a210c56250413b824d0f2e1ee40818335029e057c401869702ba07b40a583a11eda39fc81b415f92c61e1c0c1815e82bb250485886970d2a0e540f384b707a60c7c0f840f18672040c2ee87970d0607fc3a480f90146422405a873d074213dc0f6808507f60cdc3c28807141e258c0ae40858d06173c07886dd0d461b548e18381010908c600781ff002209342fa826f020617fc058893b00461c44a598c430592085403f40f9862a1c4407c4013802608c2155c0130555100e0098aba84fb004c13e43c580260f121ecc01307b10ffe009842882b3004c0ac4177802605da1fec0131ced00e601c85b487f300e43df43e380724eba005c01300150cc6009833087bf004c29f410d802604321ebc01312e50f5601c871e879700e44ba43b7802621c21c8c013121d0e3e0098db681ab004c06a438d80263182002c013000900d600980348713004c7d9437f802648aa1b2c01311450d3e0099046868f004c5ea433f8072400219ec0131cd10cde0098cf8866700e419b43258026387a190c0390fd90c460098598860b004c7b74303807238c217ec0130a950bc60098c8e82db00e40b642e9802624f20a2c01302890b8e0098d7e85b700e46d34239807208e216cc01326fd0b56009915a858700e492042bf80720f2a15cc013123d0ade01c92ce856b004c69f42b3807249da156c03924450a1e009885684ff004c810426780263fe2130c0131e19094600990ea8313004c0c442438026365a11dc0130a2d08ce0098cbe8453004c7ed42258026260a0f8c013130d07360098808838b004c4c241a58026264a0cec0131ce105fe0098cfa82e700e45344171802621420b0c01310a5057e00985c082bb004c2df4155802617120a7c01310a9049601c82b8821300e459f4103807209fa07ec0391655033601c8afc819300e45c940c580722e3205bc03916f502be01c8b9a8153004c2e140a580260f7a04ec0391709021e009883080fb004c419407180722c52035c03916a1004600980390bea19bc3dc833904de09fc00883d1006e184403591b51c8a11e44da8a21142a283c50d878d0f1e21544a0862b0d2e1a540f3808700fa01c2043c039002609fc7228a0f12c60cd428a84b90e7612a42c48183083101c601c801304fe0cd41ca838507a618d4738825080d7004c01c83390bea18441e8866f0f7209fc19a875500d628545078a19143635dc62e89b9208e16c442a807100fb01f42ab8897132e08ec01c80130c2209fc2ee83310c9e06a42d9407d8072004c13f84090bba06940928e7102c20b2406485fa80e3004c3088c5d10aa258c3aa87570bba016402a89810c6a39c40c182670e1d01ae009803904fe1d543ab8749067217741e885f50d721ee419a8799106a01541fd806b04760b24222832f20c6173c71e83f11c6a0a745ff8243071247a407d94cd0fd20052035c01309b223a41ca86110cde01ac4da89d11442411c2d88855014e47cc31a406b802625a433789c700d63dbc4c984bd275a0f4a035c99119a6) (ReplayFast.packedGroup 6 0xe1c7a380dd065e0764558803900ca09a48a3411d9f02208407b9063023a17fa096c22f1e2501a66458d691cde183a01fc021003e005c1c580f71f02418c12d8bb30ac24f6c7b9846301ae00fc410872d002a00e418a82ad151d00fe00b8c47023a21fc58d401f839601a401f801f111e1c2409f867b12f604b43d1801510ea4f0c36b830d1b3a536c0f582f902d904b644787090cf606d431486650b3e45540ae819b058100fe01f8069022e04ba094c0cd0b5a0a9a08bc629036a223c3db8665022e52d201fc03f0bfe09bc0978069003e040c058893b063a18a40da888f049a17d478287b70cca0b243008f6302820e82045c0b113fe04c4409403f825e022c034801f111e00fc5c78b2d16c616b457f82a50c5203d478286d103d643d42d18b4100c2137c66787230ab6210c58b403f825e01a401f8b1b164a06d4447801f163a1bbc40989fd0c523c145e787b70cca2c64300867d292a1c8c580403f825e01a401f801f025206d4447808b0272031431487b70cca18048aa8cc70626050409683fb031e19f42d18ab109be3fd42ad41418cfa1c8a096c2a71d7e01c409685ad019904e605889ff10261b7c200831d036a223c31486650bb20ba40618140825301ac5a581b5111e022c00f8129102618a44ff86651916176430091550f0a331c18983fb0272063c3fb85a2825f01a4447801f007e04bc3008cc722aa223c33e94cd0a4a15f497f8014825b0c740b981011bbe0424a4a893b19a6252c1828d85069234840f1812d0d8e3f4a0aec601184104c637781308283223c30091550b26331c18987fb1d2a1944a2e4139911e06ec99994d9091e2c141d88431208a05ea097c5910b1e13cc6158ccf098e143c3af94cd0e86464c977403f80d204bc00f867b0e1200fc30f81390b0a17b44b085d282733c1443a403fa97600fc2c24095911e1c5c18a844f012904de0588a2112760c7421b8133031239cc1b2412f82ce01a205ac6f10dde2c1a054c61f0a8502862f6861f2296150a04ac75f028101a604a801f00d21cdc4fd8f9e812b007c03487090cf625ec391802103f60f1c0db80dd007e046a034c0a1003e09bc03480230bea17fc12683390742007c13b86f304de0cd4081868d0f7219f401b8df50c221774164831b0152288c5108a270b5235ec6bb8c8b132246d44dc8be70f321cd404a843f087a1afc401851d18a21f4a054c75f0cfa05c405a814e80d317d40548de900d102a619c85ff0e2e19f43af889f105619fc263815d0e46183430885f702710286054802301422cb4590812f1635028612e80a90046028416180b7025f04bc01b40a18b9a007c3dc867d0ebe00dc6fa8245025e2dd431c8b57166a2c2c8b08813063607a450289fd255e32944ea8c5d179e10f421f82fd06e6218427d825f10d6237c0f080eb0cae156c050412f803e04bc5118cc31026169c2d286f116b504be308875f0cfa31fc0b880b585b210c43c093c9016a082c2ad8efb257a104c1f940a9a07e06cc00f80a900d204ba042c5f70be6019a034c3150e2e19f43af889f010a20ac33f84c70d4e4af48c78723026e01a41f9804908e60a0a0afc0b113fe204c31c85a716c62d6c098c15f166104be38b867d0ebe227c358882b0cfe131c0f0872328ca17348128a2e8153007c05487170cfa1d7c44f882b0cfe131c3918137133d02a60978129015104be18e84010042121c07b82810bb23c5c06182e882532d2c3778b428153204c4ff80b10b99021633e875f1081007e0e580a90006003c2fa806d001e07fc0948085003d04a62c183a08153003c001824d030607fa046d3c90c09007e00f85fe810b003c081826f016224ec036871129660b246f8807f01ca08542cf812f000e4f9c69693b280ef06fc22280f109ae08b202dc08d0f362b6a016c4451b35007e3cb888f062a1c44a8287f904ae39fa001c06d001e17d413781ff02060cd400185b9003e0b1415f82c7042600b41e8838100b60e840f6935907f638f4a4282c90636043403b8409010e285450b8a0f128224c46bd8dd918ba258c34b8fa306960624401862111ca0e1428a827e80ef0f4410985e10bc6128c1ba839512420a2c03b881901420704a5e4077863607b434b8325139a0f4c10b88cc80b70b1c17f402d858a17d413781030bfe0efc97e8467141e402c164401f800601b4007826f03fe223c03b802d0bfe070c00f82c7035e1a0c3cb8084803f07fc01685ff020616e4126801f0cde0b2418d82ab00b6021c1308a15141e16242c389411af635dc62e869703120d3c303405b8bfe040c19a85d90bc2178c054805b04a900b60818335080200b49ac824d03da06bc1d040a9911e0a947b3918f034100b6337831d0162100456a89d114424d6450a8a0f069e16c40f781e7128207c44a481311f1605fa001c06d001e09bc0ff8103066a1d243a582c5111e01dc00182c7035e1a0c3cb83a1005a17fc042d089042202d49e4800715b602148aa84810cc900b60f680b1145e00b44888a210bc612bc0b0823300aa186c7e58634800701b4007810303fe1d2c16280770eaa1d5c3a4826f066a093433780a90356007c164831b055604a450a8a0f126235ec6bb81f118ba0d3c2c485870312155c20c837503ce41e40014129803e0b2444783d1049a07fc081833507fa1e141fd81a100b609540b48f67284a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c1437480a907fa0d041c280cf208a2cbc10f92af1906371c5a981871882043431a40cf8dd20d041c2895b0c7e0d9c06780dd8dd21e0c1c682b90c36110412c821d037a19e427486c8815302e44ff80b116961ba458289fd18ba28144ea800f0c7e007c2ae8b530f060e3415c818b01524114597821f021a0bf442f40a98c3e02a205cca7b17622c3a054c55d0cfa203405484628157011c004824b015602e406e90450dd22ec41a0859d13fe28144fe8c8b19a602c46ec8c5d048630f4597801319062d4a009c6e90f06442c00940b98156011c00480b901bb2d2c05889ff07ca204a05cc6e917620d044ff8c8b01620ff405c80cfa0ea2d4a05ccbb113fe334c61e8c8b04860e1449289fd18ba28144ea8dd901621ba4125800f0d1a1e0c1c680d5057210c43e68475045a1dc424a8221007d02ae1258047001218fc2ae80ab01722e3c59c8137169502e6822855d003e1ba45d8859d13fe28144fe8c8b19a602c46ec8c5d179e090c61e8b2f16a6442c0a2837f0f06217c05c80128157002430f8f81041e002430f855d001e011c00f8bb113fe02c45a9838d086219f411680a98a1a174429c85ef0be231d49818a028117120c045407380c21dac039408b8bda02a202cc3c7037605343b58ee10bde104c0674047803e016400f8b27011603740048047172a028643d844b1cf5011e080801f17122c9c045887f1de627f45e78c5d140a275465289ff1322334c06e8b110de2003c530800920c62cec122831b043e07a4957833d06a60dfc6e382fd09f618b431a886111be22c41c2826504be011c27581e122821b2432b80eb1006213c05080ab0475022e00f800901162c9c1ce811b15f1022e004801f00b206ec04587c91729022e00f8009001e016418b8b2717121b440458061169a3b8414a405997f62be201fc4a3072a240c0f98d3d0d1d00f61118e3f06e603a4450400980120082015c4d70b3500260d9803d0202007c01f80090056212c2ae87d501e629545ba8b770c6e2cd458591611de60d040f4831b255e1cbc4ff8a0513fa16741828dd9194a27545e784a300b20dcc4af8971030e0b9422186c900f2395c33c84d5021713a43e640f3820200f401f802b0faa1574004800f0bba03cc0858b0f0e061cbc1c78b4b0e92041e33e8107089618ec0b5410b803e00f401f80091de627f45e78a05194a27fc669810100561f542ae85dd01e61bb4178840108120e3c3a983411096169c598831b1876128c1ca895f1162011c583821f255e19e4100837281e7007ca10402b8012007c01184bf00562c8452a8f9916ea2ddc31b8b351616458415c8ef3071a0c6c0f4818b140a27f421e859d13aa317436482fd0eda0d0442f402b8012007c0158feb0aca2c9459382b924960e3450280f313f900ae004802b02162ce4587831b14f61c0c086859d13fa07a462e819d04ce36ec3a885e5071d042e004801f0dda3bcc3c1838d140a27f415c80f39bb2275462e86150c2e1e0c2d3864704b2109c3168897043e25bc1f0402b8012007c5c48b3b16223bcc378831b043e4abc50289fd03d210fc21e8ca513aa317417e862d10c222c40158264807f00f400f803f0faa418c0798b470c6e1cbc58540f3807a00fc00f87d50aba177443f80f281bb2e245a68b110de21cba01ec1b3007a1f5406e8017001e007c085812d16ea2ddc31b8b35176227fc669812180ba452c2ec838f0e920482096c10b007a03742ae85dd0faa005c007801f0b4e4c345988813071e27fc3a48cd30243207c6d980c305e6156a085c03d0faa037400b801f02422dd45a3810b16ed048600b855d0bba1f5400f80f38b4e4c343a08b42807b037400b824b003e12fc01e833f016e031406486e9071a0484409403d81ba12fc00b803d025a2c8201ec0dd01e6007c09284bf002e0f1c125812f14aa3e645ba8b770c6e2cd41c68813063610f421889ff140a27f42ce8c8b1bb2317412180130a2200f43d34013870a219c00987cc825f037425f8017025b092c00f85a7261a2d6c5ae88130f060e34090ca0513fa0ae46ec8c5d0c8e109a079c01f097e005c08e80f3056e03141c680c8823b005c00f8b2516322c9c58d8437071903ce00f84bf01e63e645a38133166903ce00b85a702be2d0a06ec1ad007d035e5a491fd168d023e2d380b6807f00fc00f80f717660a0406b8ee10e3900fe00f803b897e08e42d38302803f00ec01f801f002e13fc2aa808f012b3a2c40e826e811f007c00b803f007613fc447838b0376485c1528ebf024203cc06e87a3002a019c2be83130a4a19ac85c94d88077072c047801f007e005ca59855504de0e6412a8367076600ec83185fe811f00fc00f8017296621fc3ea801f007e005ca59887f09a2008c8f2403f839600fc08e826f003e005c1c584b504aa0e641d08095049a07fc00f8017071612d4137825507320e8413b86e50206007c1c58017096a01dc30180b113a20124047411d807e047400f838b002e12d41b1411d803e0e2c01f888f002e12d42688315089e04740968717177e1c5208ec03f003e0e2c00b84b50092134403b83f913a2180c1ce8af715ea1b8c066808f911e0c5422794cd0276132c5588ced042a056c13d8bf1011e285c81c87428237005c18b887e807f00fc00f801700420e2c07b8f811766158408e85d50326067c08d88b31ee6) (ReplayFast.packedGroup 6 0x8c0944033803e006c0648009001a00a41538701102627f4057836d02121c34163900b006601aa015c43b0121009e14480348037007c006800900360e2c00b802510fe13445969063004602cc58d4025801200341b68317046e0b1c78293db002a038c3e8830909b645bc2cd9171128e1964245401b804e0d8c02580270036015c1ee801f00560164400802480570024014800d0e1a01640128701058e00f40198b42804b0c6c409859d13fe27f46458cd318ba2f3c12180250055016657585ad1661012e0138009007e0032013c01b001200a40068059009629045968b1d0e02204c3f080271635012e004800d0052016400d805700962d8c380881313fe02c45a98027858e00641c080268057100c1bf802a809700340048029003e0b1c368830b05460b3c02e80191002012c59790451492204c2ce89fd005631745e7818880bb0c1c1e3870d046a42fa02cc01f001a06ec30f85ed0b1e0bdc331401b80ae002400f8b2716762e5400d803d0a0e2d3200dc01f00ae2cec5ca8059001200a4006805d26ce00660dd82c70da20aec75f838106160184147808907ea006400d80bb02310176006801f16762c9c0048029078e149c0dd86d1007a0c2c34f8b4c80b3007c5938009001a18fc09b8b5d169a3af430f836a80af0024014800d00460d8c004800d0052008c1b6801f1002204c4ff80b100ae16b46f48b4280af37a4576403f8c3e007c2f684cf0b21008e1b6837a802739cc7ff400f8cf6402c035805d257e0dac8a585c9145500360d980210012003c00b8029001a1f5400f855d009a1a0440085a50e5e17349f08a2b098a13cc755852b0071003e0048031001b004c011800d002e21fc8f284d0801b40fc01080130046007c25f800d1002204a006c0090052007c4ff89fd1916334c62e8bcf00ae0094400800d001e442c1bf803f02422d1a02bd0630b99004e004801308ce005a009d03f0026008201fc2430f3200fa023cd63257a1434515403f84ce18d46fd838480270024014836d0e1a19ec00f84bf0026204c77284db04561c04598803d257e173201ec31b016210dc1144013801200a44ff80b1002500aea3a83410799004e386867b0b9a4f54772400f966a22d4598400d803e08aa004c00d0252002400980a10026007c00680c901fa003c43f80b913fa2f3c50289d500e20314374833f015e0ae430690630212087c72d8dc68027007c006800f0012320c159400f8012004c050800d015e007c0078013019203140048317002e0e3421880278576022a007c00d01fa002408d800e8027003403580090376007c00680c9018a0c5c00b8109176227f462e8f8f0f9202ba006c0130012003400b8b2510fe0e7418b8af68027004c004800d002e009c1bd84d0804f0c5c1b14013801a004c43f800d002e111401580088027003400b8009002621fc18b839d20ea2bfa009c013001a0e741cd8047002e00243c186e906ce11d405889d1144205c47de8c410c1a186c2cd84cb0d921b0c0e48a9e8027059c004400d808e002431f801f015200f452087d50aca2c9459688131fd60e344ff8a0513fa0ae464589911bb2275462e818b004e0d04a3a80ab16320d4c71f86350c5a0f4c4be803f001a0e146c085e30cea0bc427e815102a9003640989fd18ba0d4c2ab898b124618d44be862d140a275471f83d3068237644ff8991002603542f187cd05e215d40a8818502aa003427e403f8ea61f1c157807c804f00f4592804700121f54596801f0aca3fac054838d08620ae43068056804b00940138c63148900f6004804700b200f40678b39015202845c783e50636204c1a094750b3a27fc4fe8c8b18ba2f3c121910b06fe36ea01ec0090152028402c80cf07a2011c31f86e917620d044ff8a0513fa322c6ec8ca513aa2f3c12183fd007a00fc58b944f14da2d0410f838506360dbc4ad896d030e110c17280791cae19e4364810b07c100fe5d889ff19160ff412189fd18ba334c37483410f0651d40b8861b007e0c6c1a98c3b079900fe5d889fd18ba28144ea8ca51bb22914581838512b6037201ecbb113fe322c1fe824313fa2f3c50289d519a61ba41a080a1001e1a3400f824b01d229b45a0831b060a00f457f82bb00dd00f618d83850dd200f401f406f84961a3408081bb01161f242188a6d1682128c26c831b1206235c1b7806f044607cc63140e984962ec44ff8c8b07fa090c4fe8c5d140a27546ec8cd30dd20d041e8868d0f060e34a3a81710c1a186c074889701d60f5c12c81bb0e92159c331829522a903a65d889ff1916090c4fe8c5d140a376466980e881d71ba45228aeb112e088416f803f0cea12c2045c1bb078e4a643684059819e02a402380090c7e157430f808b16722e3c18d805901722c3c4fe810d18ba2f3c1bf83650862015a045c0090c3e02a42ae80cf07a2011c3748bb1140a27f44ea8bcf00b2022c58b8b41289e087c18d92af01ca061c17288b681170e34218861f00ad016600480a9001e016404540e9863630ec00940cf815202ae6f4800e80570cbc116871301e2001c01540a9801e02a40238b2500121f54596867d003e15947f582b9102628146ec8a4116361f841c684390876047431f885f0a7a43fc3a490770a1a3e42054c047001202ac05c89ff140a27f46458cd30162376465289d518ba2f3c1218c3d1696)) (q (ReplayFast.packedGroup 6 0xce645934500d22c2ca4a8b34806300048bf93fd13fe271c68889fd18ba28144ea83e316962cbc5a98b05168e2d2410f89f7033a0d1c62d88930f02052c2f38e7f05e20af41fd90a9246a4692013c0c500d602bc04e80b702120adc371881313fe27f462e8bcf02c239bc2d5800a804700240118027280200a640989fd18ba00a45c38b7328c22cda014c81313fe271c68889fd18ba12fc13a8b750c22075a013d401001200041dd84bf102627fc4e38d1113fa2f3c62e894b191600a45bf8b73166e3ef41a38e6f064601fc6f884370c6a088c75888e51236009a014c001102627f45e78c5d13fe322c9a2802907f610140a1880d063200c45ba81d71672089c7378615071236ea018c81313fe322c9a289fd179e317450289d500d2183c0c48b348053204c4ff8c8b268a27f45e78c5d140a27544a582f100fa148c3a580291ad201a425181d71672278c30a832307121e445e14029966a1b840a98d20804b000406f90df0bee17cc350402380060f8c5a58a49165e2d4c5a38b490f7219bc3718813044e27fc50289fd140e330c4e38c8b1322275462e89b904f20d3c0ce88930296179c17883fb02ae054473f80170c22007e08983b6802f00041dd8143062a203476990a90d4e14347fa87c322dd002600480c5013a02dc3718017002616ac066401780020ea440989fd18ba02bc19380431e161c4c00680cb18fe1e0419f84311cfe0da4116400980120042009c001039e28a2008c001064e41a476580d924d10026000940107520c9c00785cd00120fec92c835f085a0002007c001064e010c389800d8be620840ea400990260bc44ff8a0513fa17742f189d518ba2dd452a8b7d04d62dca001c33b00030004006890d001217d40018017001a00041c5826f02060b1c78293db07060054405832f08c608fc2ff84db070e02c42cd8a21062100360008003002e41d40048003001a02541d08001002e01dc0088000801b007c0008003002e002418b800e8003000400680030062005a006c0090002000c00b8013012a0032009c001003e000c00b800905c2003e83183be8003000c00b800f000219f46858a5708c6131400981ad0041004e00f82531ef1003e004833902060004126801f00060b1413781ff02fa19bc3a5817713d2002413781ff003e0b142ae8103049a3aa40f683a103c21d2c0be8003002e0e2c0d6827700320b42000c009049a007c15f801f00120b142fa87830672000c00b826f020637a42ff80b1000227a4510827702e2058437585688007000c009890d0006004c036800f00a23b84a1893e0801f002419c806d0026000c2ae81030bba09bc2ff800f018600c49f180210cf620342ae85930b220134263868108a644d401c8dcf1d7e06dc9c3401b8822308a009c0031906004a00cc2fb1a9d004e0098019000600846d984c51d563b8408340198012040c00f80030aba0ce42ee826f0bfe003c0618a2f03c202c44f4893b0026093416282770dd6342c00c82c90042164c2c8801b098e00e41d08ebf2646087c072809880374f8c685867d078e164c04b80bd098e1ebc0ee8dcf15621d1a00cc67d08a2118c262855b214a165435987491dc2094c6a7816f075e1332009c06d1906000a006c4670741000e00680130006006c01180251bd20062012c0130046000c00680f90835008e0018013003e00242fa826f077e17fc08180b112761c3433d836d059204cc55e807e8037000c009800d0c7e007c00485f504de040c00d83bf0bfe0db409b82c88007007c1f480028037006c01180ed0c15008e00d841100e5006e30f85ef03aa1ad2009c009003e0afc126800d0bea004415d80130742009400f82c50f0609bc6f4801b0592455418d8022804b007c00482c5049a004c1d0800d057e004415d85f50f0609bc2dd90630da20b24011c21f05c610c40394013801a0044004801f057e17d4162824d0f0609bc03b82c90636004c15d801b22aa1dac14a401b8b2213cc82c92bd13860fdca3282972379004e03b82c9057606ec1e386d101160c3c102869f08620e04003816105c6288c10a8d7b04f60dc408890f50b4631c426b80d28023002400f82bf0bea0b14126878304de040c1df85ff016204cc51082c902e2058418b83af0c1a10c42cd80e309ae13144ec8592801b007c0048011001a004c1df8339024a37a400d8021003e0b1413b83a10e0a15cc081802305aa1d2484490671b66090428940238bb2452c27988148037002400f85f51bd20b2416282770ae609bc19a81030f02011c8338db30bba184426d86d515a2140c0ac920903460b9a009c00900220034137836d0592008438685f502063b9401e84db1b6617fa006c01f001200341df8011003e0faa007c31d08020ba2006c021001217d400f82c5049a1e0c1378103020200342ff80b1026628841d98170801b002413785bb0206007c1628339049a004413b824b0bea1e0c19a8de90592003412682c504ee1bac19c8573066a040c5118a21144a35ec6458dd900261e6412184f90772219a006c6eb0ae61e0c0ce8403068e05c40b085570c82109c16a89e90ea21d4c645879906e90026007800d121a0022007c01b01fa003c1c58017004a21fa007c01f00360324019807114f627f4057802302120acc0048029001a003c00cc0190a0d003e007803e8047002400d8029001a) (ReplayFast.packedGroup 6 0x13ec03d862d11d2242c490803507fe16f41e981c7014900d61918035038e0a24154805326dd00ae00083270056119c0e04063801201b4005809d015e01ac00482a70df6204c4fe806300f2317463f80b70052402c0844063800210c415b83cb22124c5c63e80630685022e04d8000810f00048f1845e810328c4000400b8016008c000800b19a2002203ec0010e1219ec1d1406f800210ac668406d8e1201a439b8ac505210186000871100820eec5d290df026a037c29a82cb012e439c9e885d48057000434183a70f761b6c63e8383005603ea005c0010012002c04083ee80571eac762400b8002002423383bb01021a0c005880d00c2043a005c08107d2204c4fe8bcf18ba0024233806f001600ac02785d90ef60e3c52c806c809f0004a348033058e0eec86f858f00920bdc8298015046a47da015c0090d722e5403e8b4c80170fa440989fd179e31744ff8c8b00de002435c84bf01ae013c015807d1be2002c61a87e08103000400480811cfe1d9402080e11d8246cc01040838002021c04585fd2341020600480810f2e020a045c0010f2e223c04391550626149492a86511bca03fa043c00101021e5c34182c70b22163c54a874305da1b7436a8fc301b214bc8299192810700043418db50e7e495c17686d481031a0c3888315035e329c1ed8dea80fb01f459d4057800242a428680570846020a037c08b07d2204c4ff8c8b001201bc3a480870bb20004020801121be1542037c0010012022c341806f03820202037c009000201bc341802500e62034048c4710939022e03c8008805f00043cb8683008200ba044cec1000101f6191843707120624143407980021e5c341837d24ae1b54762850d0e220bb460e407786fa0022039c68300ca17cc077406f80020e9c19380bf0ab101b6818874b0fc22e1a034c0010cf643b202ed0df000100260048c830042008c000800900ba0ef403040638002037c69a926880c3000406f90df174a025c29a90e70f5e0cca02ec1cb0011016600081bb077a047a02bc0010a1a04aa01ec001074e0c9c01e4051816a2d6c3838b0e809f29143f08b3a80970c5c1bd403187560002005c9fd179e31744ff843700162f0a004c0010012012ca34800700620002003c00128d246f403289cb084208244478cc70626156c16690a9216a49cc0ef8a1d1362001c610858d185635943f5404d80020c9c1d38f0b006300fc018404b8012008c01040478002045419383a71e16272c6638065098e38dc543867f0a061aa454b93db262d00fe00083bb040e18240708ee1024d00f678589cb0be6208a018c25314dd008e1d68000803f00042f98505102e07441b040098012008c8bf801f018a01ac057809d00e200c408482b71b9900c6409802913fa317450289d5015e031419f8cef153205c2014c88f000251a4782802927b611343128c2b24c63fa42fe81fd247100a600088ad074e51a498b93d700ca09a47f482f5000d007e011917f102627fc50289fd138e32944ea8bcf1a22007c0188b8f16822d4c5c38b170e4a00a4191866f043e27dc5f381f706e636040d284350a9a128405688610c5a16043474031803e008c8bf881313fe271c68889fd179e3174004821300621f84015803f1672075c1918bc30c320e2404940318002084c4fe8c5d140a275465289ff138e45fc1f18b4b160a2d2401e8b2f0f721c2c6aa8c41043e27dc0bc8aed10c221ac5a1401f804645fc40989ff138e002400f8b8f170e00a45ca80011e0a51a4018401f8002002400f8f05004645fc40989ff138e3444a34803d0fc2011c0188b88808f00048bf881313fa317401589ff138e34443f08013140a329413a8fbd18822c345c08af50aae223c4568923008e10c49ed8ea70c4a1e040d88668808f000498b8215196a01145ac403d800251a41f180319cfe04f200fc5ed003e1642011c00900460314057809d0cde1b8c03581730c7e204c4ff8a0513fa275462e8bcf1f7a0d3c01881090646348c03f8189034a088c276403180020c9ca3480330e2600c400692388067000410181f922aa0522013c001062a1c2c1dd829b146e341c2bf85fd04d20d6c0da8c2b248a3d448b74023a80200cc004881313fe271c0118b8f170e00a40138b9480531dec3a585d9288d009e000870b062a009a011c81313fe271c68889fd179e317401980090052008c01e803f805609d46208b370d3a0c8c21b807f00160c14139403da0162ce2019c009004600c600083a91e0a0c9c3898043000e00542fe80630b3615e426b8485033100a600083e316962d24371870b062a0f9c013c0270b1e17648aa838f08421d241f6853a804f0004371881313fe271c18a83bb0cde12cc8bb86990e9207848b78a95042a42d4a478c5a8047002400085ed0c3e013c0ea850d0939007e30f8f05247e174a004c0030012009c01193fd22fe27fc50289fd140e330c4e38c8b1322275462e89b91a2200c401483e316962cbc5a98b05168e2d243dc8c411b2227dc0ce8c530bba1844449815702a2007a018d17f27fa27fc4e38d1113fa2f3c50289d5191600c40198b8f16822df438d8b170e4a19bc19182271ad227dc6c08be7070a153441f4033a2fe4ff44ff89c71a2227f45e78c5d140a27540198b7f161a525459b403399164d140198b751672075c1138d691cde0c8c1c486150799))) (q (q (ReplayFast.packedGroup 6 0x143403594cd0f3a18cc00685390172477c0cb80a48023002401a82c90bfe07fc02185f30a0a1d8c02f8017003e048c1fd89c512923482007c00f0021014600483348017040c004c0b300b6002c00480ab00a1016ea00800b8012023c685800a8077035c8de402780761c5c08e8935198e025c05e401b911e03f4043803500b5002e00d800b0012028c01380b70a0d009e04280088037002400d80a10145006e00d809d018a19bc01380c900120cfc051808500e200b46558108816f00b400440af83ca0f4c0e240a3803606ca013c009011e300400d80cb00e20314004802d0212087c00580270146072c05787b9013a03340b983d1049e27fc50289fd0556264465289d518ba384c17e80d10c5a155c4b78923022e32d405b80450c2231fc10c84d507a60f12051c0370011026e9e4804b021a025c73f401b8166006a042c08f0202010c2fe81108003023c072800101fe1a143d2808480974f2403a80a30702043404b808c8037043c0258009011e021c2258e3d00360834060404b8136002c19085ad0095046602a8634822f070c08b40f1810e03c4224841481370024087800b005a3c2404d85d907221d2408c8117822e04f208cc00b004100b6043802d114a03ca04dc0090b1e164404b8e7f01363bc414f80f12999026e0888067052e0d1202dc09b062a12340dc8e7f00b503f6223829d01f9043e004808f101a021c01a811a8197002404780430ec6032a06fce350149034630d843f029d032e00480cb0016023c0438035062a0404021810d023604646fa8fab0982140c12486a9070201240878ecf050502ce0858008810b0344042834c8063037c01880b305c208f410640018a8e000208ec55f0001036e06d800081830304000407580ea000208dc143000104660cc8000818f031c0004115a4ae0002089c2eb000104465728000821f28dc000410d865a0002085d47b0001041e385800082031dd400040ff8656000207ecaa3000103ee3e1800081f3045400040f5893a0002079d237000103c614c800081df2f1400040ed8c960002075c359000103a6525800081cb370400040e3a3160002070ca6f0001036606c800081bf28a400040dda152000206bd46900010106020800081ab3344000404380860002069c63d0001034620b8000819f0a4c00040cba6520002061d311000102fe9348000817b4a2c00040bba472000205cd1a1000102d65d280008167331400040b19e160002056ced3000102ae71d80008153375400040a59196000204fccf50001026e682800081330e9c000409781c2000204ac0df0001024e1ab800081230c9c000400380060e92047c3290001021e207800081030d54000406d88420002027c351000100ee1038000806b0eec0004033877a0002005c001262200260058033001200d47849075004200d6000803515ae002201ac001007600ce019800b19060082019c00101be002c004838b21be2e9403185352152468435084a70f8606dc2158ddb04e2114c244400b800200d4004838b009e3c241938f0b0016272c2638081009e0082005c0350012013c784803300160e2c0368021058e014a036c027274e0e7c150404f8046000401a803ba1be2e9454a85352342439c0e98ff50f8500d6036803b006a002c004838b009b0004026804f22aa17f4210809125ed01b6000803b02c60b1c01a404b86062d8a01dc04b006a002c004803b009b0f04000404b8096002c026404b8002002c01a804b064e010c2fe821b00921b2c57240618002037c02bc00100821a0c03980430d4217dc02b4035804200d4004838b0002037c86f8ba500c6025c29a880b2152036c8d086a109b6480c0db9204807700fc16d8397064100d60108001141a00ec005c00b00da00d4030800b000200241c58f0901a2037c5d28ec1012e2a543d18eee80c300040058711062a0184043888f00920644886408780420186005807d00c2009201ac0290069014e00083270ab1009e038839f0199002e01382a7001606cc013c00100a6223c004838b004e021c78494ff03763afc08f80f5048e0c34249849107f64684218835d135100ce58b839f15fd009e02980090716021c00ec001011e0c5444794690066009c8b7928f26ca027c00e81b50f6e1272047c001037632cc555808f033e11948d0857f254e26a2047c001108e2aaa043c02900a501fe562916e80ef000475f802321be2e9476081950be62a548738067299a280a035c001215214344058315094a0ac439e8a03273e0bbc3b1816d0fc60a0a031c0010086437c29a8ba480b300049c786d280a7002401a89bd000200241c58021004a437c06f8ba5012e14d48d0849d0072129c8b9859b11964a3c2ea40358002008407b91d31f0215842d0400b800216b438580cc8013014c01a800b00120a9c000867b19a2169c05b83d518f60b1c313830b0da213148c680db04120a3483640538012002c01a8001054e16b42d380cd016e0f5406f90df0c4e2a548d980db22d6051a01ac00b00d60024057806301920a9c01a807702120adc02982a70e0202bc6f382a70e02204c0b0878118fe27f45e7807f1be208548bc8ebf0002039405b805919a1014e043808e806b002c03180c9054e1c04057806b02e6002404e881313fe27f44a58c5d179e3d8403b8109056e0c8c6918bc300fe37c40c482330f02) (ReplayFast.packedGroup 5 0x1aa428484c10e86229405d400f8216000a003c1cb0012002c00382c9018617fc08383390066025400185f5001a034c00785dd0c22348c5108c8b236a41fc3a483fb0f2e234407d400f802e00360178002800f000c074806d0061000e0e58009001e000c01383a10186095433e875f04ee011412686f3001a17d40038de906720b24308821f072600443c094cd02e203c4511855b1226440a008c08f0e7a01d4809838108de02c4046400f801217fc0018047000e008c16481f50672003c12a400d8012000c0b380230672003412a400f8012000c07c83a10726093410f85f50f7210dc78d82e3127e35ec3c6878f194a288c737807b04ee24a43798174801b000c01e80370016002400180f907420b241c9824d043e17d43dc85ff03ea10dc78d82e3127624fc6bd878d0f1e322c4a58ca514463ac4737886104ee1bcc43540038006003400d8116801b0024001810704aa17fc447824d03fe19bc2fa8029059207d406b8437001a0e84373821f153624fc65289d51b021e0473f8277030221ac17d87f2801b00a401a801c8007002400685f5049a000c00483390c2207fc337800f059200441d086e7003e1e0400a8012803f48340b84015801618443a48e7f0eca46d404b8a2105b20432009c011010e03f40258689023603ac07888a5002a044c3a14011810e00d4080811b0136533422480ef031a0292001c0090bfe17d40068339049a1ee400183a100260b240fa801104aa02d402e80890a6a00e2009c009074217d419c824d003e004c12a401f8012002c02881ff0dce17fc30885dd0cde009423c81711b121d5c3aa8a2314420fec20289411aee26440798395203e2fac36181e107a611b481184e3003d0096004800b0bfe18442ee878d0f1e00942d4801e804b002400580510f1e1e340ff86e70c2217743378e45236a28545078a211282258c737814f184a09f4057862c803f0024005805103fe1d5c3aa801f1442289c64589b91ad2029c08c401f801601443aa87571cde053c19883790df228640d48a628007002c02880090bfe07fc00683390bea1844126824b003e0b240fa8165086e348c2c48587144628846bd8c8b236a4d446b4934500aa0dd44a2865f04463c6c1bb81050005007e04880430ec6019401a831500c61c4c02c879b0a021d0c509807e801b059c01b800c801f030c04384450b9e037c016400d8012003c0fa82c90bfe0ce42fa824d001a0e840088255002f00cc03b40118012002c02881ff0dce0aac10f843707262a6c171893b1af61e344e38c8b144627dc9a88d691cde0f32006c00f001217d4004824d03fe09dc3728025009200d400880dd015a)) (q (ReplayFast.packedGroup 4 0x1a0c00087a9000e02a40ed84a70229001e00280010d06001c31380db1019001e002800300021ea4341833300210006002808b000a042c0028003001217fc00081ff0bea00341648035000e013419c4007800e002c9329496801b0014001802a800300140008005006a01840208057009201cc04b804301ea019c04982bd061e033c3678284800b000c0048007001a320c19c80130cfa093400782c9000a0e8410f86ed0046203412a80dd07261314354827704a61abc1e780450d6603843a481e1009e024c0408263018e244c0b789eb00321222009c009049a001400681ff0012002c003866f0dda157464183390bba09442598011816a0082002c03f0006002412681ff02fa092c006800b000e0024337874b0aba320c19c9497142a285c6bb8dd90a82001413b400f8012003483a8339013e002407b856e801b000c00482bf04ee00fc12980ed0012008c01d82d2800f000c00482c48007000c003897b0e1201a4033807d1d7e01ba003c1cb001e003400380d7000639fc041400d8052001e004800d07420ce42ff85f5000e09540ff8011059207d4009800b00a20e4c21b86111a46288c5108d7b19160dbc6a99351268a35a410b80e706ea0e541e988191e55004e03c8002802300340018099012202c402987a109ba355c05f80d91cfe) (ReplayFast.packedGroup 0 0x50002008c06a4001800600040e080050002038c6004001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470314 : (runProg 6 (evenMask 217) (s2470314,get4 s2470314 0) p2470314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h96 h100 h106 h107 h117 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2470314 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2925 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,Z3860,Z880,Z880⟩,Z1488,(R u106 Z2368 106)⟩,⟨⟨(R u71 Z303 71),(R u96 Z3303 96),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z3947,Z1001,Z1001⟩,(R u96 Z1627 96),(R u121 Z2523 121)⟩,⟨⟨Z527,Z3491,Z527,Z527⟩,⟨(R Z1184 u32 32),Z4032,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u117 Z1881 117),Z2664⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1370 u123 123),Z4149,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z2059 u100 100),Z2806⟩⟩,⟨⟨⟨Z35,(R u57 Z3106 57),Z35,Z35⟩,⟨Z911,Z3882,Z911,Z911⟩,(R u96 Z1518 96),Z2410⟩,⟨⟨Z368,Z3327,Z368,Z368⟩,⟨(R Z1051 u69 69),Z3972,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1655 1),Z2571⟩,⟨⟨(R Z579 u108 108),Z3524,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1226 57),Z4055,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1924 6),(R Z2696 u100 100)⟩,⟨⟨Z735,Z3737,Z735,Z735⟩,(R Z1398 u32 32),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z3907,Z945,Z945⟩,(R Z1555 u32 32),(R u44 Z2436 44)⟩,⟨⟨(R Z417 u105 105),Z3382,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z3988,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1724 106),Z2610⟩,⟨⟨Z622,Z3579,Z622,Z622⟩,⟨Z1280,Z4076,Z1280,Z1280⟩,(R u7 Z1965 7),(R u117 Z2749 117)⟩,⟨⟨(R u1 Z795 1),Z3773,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1415,Z2299,Z2871⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3258 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z974,Z3931,Z974,Z974⟩,Z1578,(R Z2482 u108 108)⟩,⟨⟨(R u106 Z466 106),Z3437,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u7 Z1129 7),Z4012,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2648⟩,⟨⟨Z656,Z3613,Z656,Z656⟩,⟨(R Z1319 u122 122),(R Z4111 u100 100),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2002 71),(R u117 Z2781 117)⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,Z1456,Z2337,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z889,Z3864,Z889,Z889⟩,Z1500,(R u106 Z2374 106)⟩,⟨⟨(R u71 Z311 71),Z3307,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3951,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1634 96),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u44 Z542 44),Z3501,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u96 Z1194 96),Z4039,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u117 Z1890 117),Z2674⟩,⟨⟨(R u7 Z704 7),Z3684,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1374 u123 123),Z4154,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2083 57),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3118 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3886,Z921,Z921⟩,(R u96 Z1523 96),(R u107 Z2415 107)⟩,⟨⟨(R u1 Z377 1),Z3335,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z3976,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2580⟩,⟨⟨Z590,Z3550,Z590,Z590⟩,⟨(R u121 Z1249 121),Z4060,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1938 70),(R u117 Z2727 117)⟩,⟨⟨Z752,Z3746,Z752,Z752⟩,Z1403,(R u44 Z2241 44),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3210 u122 122),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z950,Z3911,Z950,Z950⟩,(R u96 Z1563 96),(R u44 Z2442 44)⟩,⟨⟨Z433,Z3388,Z433,Z433⟩,⟨(R u70 Z1102 70),Z3998,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u100 100),(R Z2619 u59 59)⟩,⟨⟨(R Z630 u69 69),Z3589,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1292 u58 58),Z4083,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1974 7),Z2753⟩,⟨⟨(R u1 Z808 1),Z3778,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1419 96),Z2304,Z2882⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3263 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z3935,Z978,Z978⟩,(R u96 Z1615 96),(R Z2486 u108 108)⟩,⟨⟨Z480,Z3446,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4016,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1806,Z2652⟩,⟨⟨(R u70 Z668 70),Z3635,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1327,Z4134,Z1327,Z1327⟩,Z2013,(R u117 Z2785 117)⟩,⟨⟨Z856,Z3827,Z856,Z856⟩,Z1465,(R Z2351 u42 42),Z2901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u44 Z3072 44),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z3874,Z896,Z896⟩,(R u96 Z1509 96),Z2385⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3311,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1034 117),Z3961,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1638 96),Z2548⟩,⟨⟨Z555,Z3509,Z555,Z555⟩,⟨Z1202,Z4044,Z1202,Z1202⟩,Z1905,Z2680⟩,⟨⟨(R u71 Z720 71),Z3697,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1379,Z4162,Z1379,Z1379⟩,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3179 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z3899,Z928,Z928⟩,Z1534,(R u107 Z2420 107)⟩,⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z3980,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1687 u105 105),(R Z2589 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3566,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1257 121),(R Z4065 u100 100),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1946 70),(R u117 Z2733 117)⟩,⟨⟨(R u96 Z771 96),Z3757,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1407 96),(R u44 (R (R Z2246 u42 42) u43 43) 44),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3232 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z955,Z3921,Z955,Z955⟩,(R u96 Z1567 96),Z2463⟩,⟨⟨Z450,Z3408,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4002,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1752,Z2630⟩,⟨⟨(R u6 Z641 6),Z3596,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1297,Z4088,Z1297,Z1297⟩,Z1979,Z2767⟩,⟨⟨(R u65 Z824 65),Z3786,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1428,(R (R Z2323 u105 105) u125 125),Z2886⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3295,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z989,Z3939,Z989,Z989⟩,(R u96 Z1619 96),(R u57 Z2496 57)⟩,⟨⟨(R u107 Z504 107),Z3472,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1814 44),Z2656⟩,⟨⟨(R u70 Z676 70),Z3651,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1345 u59 59),Z4139,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2025,Z2790⟩,⟨⟨Z866,Z3833,Z866,Z866⟩,(R Z1476 u125 125),Z2359,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3100 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3878,Z902,Z902⟩,Z1513,Z2396⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3320,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z3966,Z1041,Z1041⟩,(R u1 Z1647 1),(R Z2565 u58 58)⟩,⟨⟨(R Z575 u108 108),Z3517,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1216,Z4048,Z1216,Z1216⟩,(R u6 Z1915 6),Z2688⟩,⟨⟨(R u71 Z727 71),Z3729,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1389,Z4166,Z1389,Z1389⟩,(R u107 Z2214 107),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z3903,Z935,Z935⟩,Z1549,(R u107 Z2425 107)⟩,⟨⟨(R u65 Z402 65),Z3375,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z3984,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1699,Z2594⟩,⟨⟨Z613,Z3572,Z613,Z613⟩,⟨Z1263,Z4071,Z1263,Z1263⟩,(R u70 Z1951 70),(R u117 Z2742 117)⟩,⟨⟨(R u96 Z781 96),Z3762,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1411,Z2280,Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3245,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z3925,Z964,Z964⟩,Z1572,Z2471⟩,⟨⟨(R u106 Z457 106),Z3422,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u7 Z1122 7),Z4008,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,Z2643⟩,⟨⟨(R u6 Z648 6),Z3606,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1307,(R Z4106 u100 100),Z1307,Z1307⟩,(R u71 Z1994 71),(R Z2776 u53 53)⟩,⟨⟨(R u65 Z832 65),Z3816,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1450,Z2329,Z2890⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u96 Z3299 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,Z3943,Z995,Z995⟩,(R u96 Z1623 96),(R Z2511 u53 53)⟩,⟨⟨(R u107 Z513 107),Z3481,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1158,Z4028,Z1158,Z1158⟩,Z1857,Z2660⟩,⟨⟨Z686,Z3656,Z686,Z686⟩,⟨Z1351,Z4144,Z1351,Z1351⟩,Z2039,Z2794⟩,⟨⟨Z873,Z3841,Z873,Z873⟩,(R Z1480 u125 125),Z2363,Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2926 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z3861,Z882,Z882⟩,Z1490,Z2369⟩,⟨⟨(R u71 Z308 71),Z3304,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z3948,Z1002,Z1002⟩,(R u96 Z1628 96),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u44 Z536 44),Z3495,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R Z1187 u32 32),Z4033,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u117 Z1884 117),Z2665⟩,⟨⟨(R u7 Z700 7),Z3675,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1371 u123 123),Z4150,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R Z2060 u100 100),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3883,Z913,Z913⟩,(R u96 Z1519 96),Z2412⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3973,Z1057,Z1057⟩,(R u1 Z1656 1),Z2573⟩,⟨⟨Z580,Z3545,Z580,Z580⟩,⟨(R u57 Z1229 57),Z4056,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1925 6),(R Z2697 u100 100)⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,(R Z1400 u32 32),(R (R (R u107 Z2221 107) u108 108) u123 123),Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3908,Z947,Z947⟩,(R Z1558 u32 32),Z2437⟩,⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u70 Z1097 70),(R Z3991 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R Z2615 u59 59)⟩,⟨⟨Z625,Z3581,Z625,Z625⟩,⟨Z1281,(R Z4078 u100 100),Z1281,Z1281⟩,(R u7 Z1967 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3774,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1416,Z2300,Z2875⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3259 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z975,Z3932,Z975,Z975⟩,Z1579,(R Z2483 u108 108)⟩,⟨⟨Z468,Z3441,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4013,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1801 44),Z2649⟩,⟨⟨(R u70 Z661 70),Z3620,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),(R Z4112 u100 100),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),(R u117 Z2782 117)⟩,⟨⟨Z847,Z3824,Z847,Z847⟩,Z1459,Z2339,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2943 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z3866,Z892,Z892⟩,(R Z1502 u32 32),Z2379⟩,⟨⟨(R u71 Z312 71),(R u96 Z3308 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3952,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1635 96),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u44 Z543 44),Z3505,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1196,Z4040,Z1196,Z1196⟩,(R u117 Z1892 117),Z2675⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1375,Z4155,Z1375,Z1375⟩,(R (R Z2086 u42 42) u43 43),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,Z3895,Z924,Z924⟩,Z1525,Z2416⟩,⟨⟨(R u1 Z379 1),Z3339,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3977,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),Z2583⟩,⟨⟨Z596,Z3551,Z596,Z596⟩,⟨(R u121 Z1251 121),Z4061,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1940 70),(R u117 Z2729 117)⟩,⟨⟨(R Z760 u32 32),Z3749,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1404,(R u44 Z2242 44),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3211,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z951,Z3912,Z951,Z951⟩,(R u96 Z1564 96),(R u44 Z2446 44)⟩,⟨⟨(R Z443 u42 42),Z3390,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1103 70),Z3999,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2623⟩,⟨⟨Z633,Z3591,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4084,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1976 7),Z2764⟩,⟨⟨(R u1 Z811 1),Z3780,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1420 96),Z2306,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3291,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3936,Z981,Z981⟩,(R u96 Z1616 96),(R Z2487 u108 108)⟩,⟨⟨(R Z496 u43 43),Z3458,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1146 71),Z4017,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1808 44),Z2653⟩,⟨⟨(R u70 Z670 70),Z3641,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1328,Z4136,Z1328,Z1328⟩,Z2017,(R u117 Z2786 117)⟩,⟨⟨Z858,Z3828,Z858,Z858⟩,Z1466,(R Z2354 u42 42),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3875,Z897,Z897⟩,(R u96 Z1510 96),Z2386⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3317,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3963,Z1035,Z1035⟩,(R u96 Z1639 96),Z2560⟩,⟨⟨Z556,Z3510,Z556,Z556⟩,⟨(R u96 Z1204 96),Z4045,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1909 6),Z2682⟩,⟨⟨(R u71 Z721 71),Z3701,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1383,Z4163,Z1383,Z1383⟩,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R Z2830 u53 53)⟩⟩,⟨⟨⟨Z88,(R (R Z3180 u58 58) u64 64),Z88,Z88⟩,⟨Z929,Z3900,Z929,Z929⟩,Z1545,(R u107 Z2421 107)⟩,⟨⟨Z391,Z3357,Z391,Z391⟩,⟨(R u6 Z1074 6),Z3981,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,(R Z2591 u122 122)⟩,⟨⟨Z609,Z3568,Z609,Z609⟩,⟨(R u121 Z1258 121),Z4068,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1947 70),(R u117 Z2736 117)⟩,⟨⟨Z772,Z3758,Z772,Z772⟩,(R u96 Z1408 96),(R u44 (R (R Z2247 u42 42) u43 43) 44),Z2849⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3233 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z956,Z3922,Z956,Z956⟩,(R u96 Z1569 96),Z2464⟩,⟨⟨(R u106 Z451 106),Z3413,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1116 7),Z4003,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1758,Z2639⟩,⟨⟨(R u6 Z642 6),Z3599,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1298,Z4089,Z1298,Z1298⟩,(R u71 Z1988 71),Z2768⟩,⟨⟨(R u65 Z826 65),Z3787,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1431,(R (R Z2325 u105 105) u125 125),Z2887⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3296,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z990,Z3940,Z990,Z990⟩,(R u96 Z1620 96),(R u57 Z2497 57)⟩,⟨⟨Z506,Z3473,Z506,Z506⟩,⟨(R u71 Z1153 71),Z4024,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1819 44),Z2657⟩,⟨⟨(R u70 Z677 70),Z3652,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1346 u59 59),Z4140,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2028,Z2791⟩,⟨⟨Z868,Z3835,Z868,Z868⟩,(R Z1477 u125 125),(R u106 Z2360 106),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z3879,Z903,Z903⟩,Z1514,Z2398⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3321,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1043 117),Z3967,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1649 1),(R Z2567 u58 58)⟩,⟨⟨(R Z576 u108 108),Z3519,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1220 57),Z4049,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨(R u71 Z729 71),Z3732,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1390,Z4167,Z1390,Z1390⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3198,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3904,Z937,Z937⟩,Z1550,(R u107 Z2427 107)⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3985,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2595⟩,⟨⟨Z616,Z3574,Z616,Z616⟩,⟨Z1269,Z4073,Z1269,Z1269⟩,Z1952,(R u117 Z2745 117)⟩,⟨⟨(R u96 Z784 96),Z3763,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1412 96),Z2283,Z2860⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3246,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z966,Z3926,Z966,Z966⟩,Z1573,Z2475⟩,⟨⟨Z459,Z3424,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4009,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u107 Z1786 107),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3608,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,(R Z4107 u100 100),Z1312,Z1312⟩,(R u71 Z1997 71),(R Z2777 u53 53)⟩,⟨⟨(R u65 Z834 65),Z3817,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1451,Z2331,Z2891⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z3300 96),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z3944,Z998,Z998⟩,(R u96 Z1624 96),(R u121 Z2516 121)⟩,⟨⟨(R u107 Z516 107),Z3486,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1163,Z4029,Z1163,Z1163⟩,Z1863,Z2661⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1356,Z4145,Z1356,Z1356⟩,Z2040,Z2796⟩,⟨⟨Z875,Z3854,Z875,Z875⟩,Z1481,Z2365,Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2927 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z884,Z3862,Z884,Z884⟩,Z1491,Z2371⟩,⟨⟨(R u71 Z309 71),(R u96 Z3305 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z3949,Z1003,Z1003⟩,(R u96 Z1629 96),(R u121 Z2528 121)⟩,⟨⟨(R u44 Z537 44),Z3498,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1189 u32 32),Z4034,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u117 Z1886 117),Z2666⟩,⟨⟨(R u7 Z701 7),Z3677,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1372 u123 123),Z4151,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z2063 u100 100),Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3884,Z916,Z916⟩,(R u96 Z1520 96),(R u107 Z2413 107)⟩,⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3974,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1661,Z2577⟩,⟨⟨Z584,Z3546,Z584,Z584⟩,⟨(R u57 Z1231 57),Z4057,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1926,(R Z2698 u100 100)⟩,⟨⟨Z743,Z3742,Z743,Z743⟩,(R Z1401 u32 32),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2840⟩⟩,⟨⟨⟨Z161,(R Z3208 u125 125),Z161,Z161⟩,⟨Z948,Z3909,Z948,Z948⟩,(R u96 Z1561 96),Z2439⟩,⟨⟨Z424,Z3385,Z424,Z424⟩,⟨(R u70 Z1099 70),(R Z3992 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u106 Z1727 106),(R Z2616 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3582,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1283,Z4081,Z1283,Z1283⟩,(R u7 Z1968 7),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3775,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1417,Z2301,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3260 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z976,Z3933,Z976,Z976⟩,Z1586,(R Z2484 u108 108)⟩,⟨⟨Z474,Z3443,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4014,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,Z2650⟩,⟨⟨(R u70 Z664 70),Z3625,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z4132,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),(R u117 Z2783 117)⟩,⟨⟨Z849,Z3825,Z849,Z849⟩,Z1460,Z2343,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z3868,Z894,Z894⟩,(R Z1505 u32 32),Z2382⟩,⟨⟨(R u71 Z313 71),(R u96 Z3309 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,(R Z3955 u100 100),Z1031,Z1031⟩,(R u96 Z1636 96),Z2541⟩,⟨⟨Z548,Z3506,Z548,Z548⟩,⟨(R u96 Z1198 96),Z4041,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u117 Z1895 117),Z2677⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1377,Z4156,Z1377,Z1377⟩,(R u106 Z2161 106),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3896,Z925,Z925⟩,Z1526,Z2418⟩,⟨⟨(R u1 Z383 1),Z3341,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z3978,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2586⟩,⟨⟨Z599,Z3563,Z599,Z599⟩,⟨(R u121 Z1252 121),Z4062,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1941 70),(R u117 Z2730 117)⟩,⟨⟨(R u96 Z768 96),Z3750,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1405,(R u44 Z2243 44),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3227,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,(R Z3915 u100 100),Z952,Z952⟩,(R u96 Z1565 96),(R u44 Z2448 44)⟩,⟨⟨(R Z447 u42 42),Z3403,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨Z1105,Z4000,Z1105,Z1105⟩,Z1747,Z2626⟩,⟨⟨(R u6 Z635 6),Z3593,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4086,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1977 7),Z2765⟩,⟨⟨Z814,Z3783,Z814,Z814⟩,Z1421,Z2311,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3293,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3937,Z984,Z984⟩,(R u96 Z1617 96),Z2488⟩,⟨⟨(R Z498 u43 43),Z3469,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R u71 Z1148 71),Z4018,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1810 44),Z2654⟩,⟨⟨(R u70 Z673 70),Z3644,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1339,Z4137,Z1339,Z1339⟩,Z2019,(R u117 Z2787 117)⟩,⟨⟨Z860,Z3829,Z860,Z860⟩,Z1468,(R u106 Z2356 106),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3876,Z898,Z898⟩,(R u96 Z1511 96),Z2390⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3318,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1037 117),Z3964,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1640,(R Z2562 u58 58)⟩,⟨⟨Z564,Z3512,Z564,Z564⟩,⟨(R u96 Z1207 96),Z4046,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1912 6),Z2684⟩,⟨⟨(R u71 Z723 71),Z3703,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1384,Z4164,Z1384,Z1384⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z3901,Z931,Z931⟩,Z1546,Z2422⟩,⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z3982,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1694,(R Z2592 u122 122)⟩,⟨⟨Z610,Z3569,Z610,Z610⟩,⟨(R u121 Z1260 121),Z4069,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1949 70),(R u117 Z2738 117)⟩,⟨⟨(R u96 Z775 96),Z3759,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1409,Z2276,Z2850⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3234 u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z962,Z3923,Z962,Z962⟩,(R u96 Z1570 96),Z2465⟩,⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4004,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1768 u43 43),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3602,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1300,(R Z4104 u100 100),Z1300,Z1300⟩,(R u71 Z1991 71),Z2770⟩,⟨⟨(R u65 Z828 65),Z3789,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1434,(R (R Z2327 u105 105) u125 125),Z2888⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u96 Z3297 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z3941,Z992,Z992⟩,(R u96 Z1621 96),(R u57 Z2502 57)⟩,⟨⟨(R u107 Z507 107),Z3477,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1155 71),Z4025,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1822,Z2658⟩,⟨⟨(R u70 Z679 70),Z3653,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1347 u59 59),Z4141,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2033,Z2792⟩,⟨⟨Z870,Z3837,Z870,Z870⟩,(R Z1478 u125 125),(R u106 Z2361 106),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3880,Z905,Z905⟩,Z1516,(R Z2404 u43 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3323,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1045 117),Z3968,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1650 1),Z2568⟩,⟨⟨(R Z577 u108 108),Z3521,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1223 57),(R Z4051 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),(R Z2694 u100 100)⟩,⟨⟨(R u71 Z730 71),Z3733,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1391,(R (R u107 (R Z2218 u105 105) 107) u108 108),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3200,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z3905,Z939,Z939⟩,Z1552,Z2432⟩,⟨⟨(R u65 Z408 65),Z3378,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z3986,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1715 u42 42),Z2601⟩,⟨⟨Z618,Z3575,Z618,Z618⟩,⟨Z1274,Z4074,Z1274,Z1274⟩,Z1958,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z787,Z3767,Z787,Z787⟩,(R u96 Z1413 96),Z2289,Z2862⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3247,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3927,Z972,Z972⟩,Z1575,Z2476⟩,⟨⟨(R u106 Z460 106),Z3425,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1126 7),Z4010,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1789 107),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3610,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1317 u122 122),(R Z4109 u100 100),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1999 71),(R Z2778 u53 53)⟩,⟨⟨(R u65 Z835 65),Z3818,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1453,Z2332,Z2892⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3301,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z3945,Z999,Z999⟩,(R u96 Z1625 96),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u107 Z519 107),Z3488,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1170,Z4030,Z1170,Z1170⟩,(R (R Z1875 u5 5) u53 53),Z2662⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1362,Z4146,Z1362,Z1362⟩,Z2045,Z2797⟩,⟨⟨Z876,Z3858,Z876,Z876⟩,Z1486,(R u106 Z2366 106),(R u57 Z2923 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2928 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z886,Z3863,Z886,Z886⟩,Z1499,(R u106 Z2372 106)⟩,⟨⟨(R u71 Z310 71),(R u96 Z3306 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3950,Z1004,Z1004⟩,(R u96 Z1633 96),(R u121 Z2529 121)⟩,⟨⟨(R u44 Z540 44),Z3500,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u96 Z1191 96),(R Z4036 u100 100),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1889,Z2667⟩,⟨⟨(R u7 Z703 7),Z3680,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1373 u123 123),Z4152,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2081 57),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3885,Z919,Z919⟩,(R u96 Z1522 96),(R u107 Z2414 107)⟩,⟨⟨(R u1 Z376 1),Z3333,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3975,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2579⟩,⟨⟨Z587,Z3547,Z587,Z587⟩,⟨(R u121 Z1246 121),Z4059,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1935 70),(R Z2699 u100 100)⟩,⟨⟨Z746,Z3743,Z746,Z746⟩,(R u96 Z1402 96),(R u44 Z2240 44),Z2841⟩⟩,⟨⟨⟨Z163,(R (R Z3209 u122 122) u125 125),Z163,Z163⟩,⟨Z949,Z3910,Z949,Z949⟩,(R u96 Z1562 96),(R u44 Z2440 44)⟩,⟨⟨Z427,Z3386,Z427,Z427⟩,⟨(R u70 Z1100 70),Z3997,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1736 106),(R Z2618 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3585,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1291 u58 58),Z4082,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1971 7),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3776,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1418 96),Z2302,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3262 u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z977,Z3934,Z977,Z977⟩,(R u96 Z1614 96),Z2485⟩,⟨⟨Z477,Z3445,Z477,Z477⟩,⟨(R u71 Z1142 71),Z4015,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1804 44),Z2651⟩,⟨⟨(R u70 Z667 70),Z3633,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,Z4133,Z1322,Z1322⟩,Z2011,(R u117 Z2784 117)⟩,⟨⟨Z854,Z3826,Z854,Z854⟩,Z1462,Z2345,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3052,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,Z3873,Z895,Z895⟩,(R u96 Z1508 96),Z2384⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z3310 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,(R Z3956 u100 100),Z1032,Z1032⟩,(R u96 Z1637 96),Z2542⟩,⟨⟨Z554,Z3508,Z554,Z554⟩,⟨(R u96 Z1200 96),Z4042,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1900 u69 69),Z2678⟩,⟨⟨(R u71 Z717 71),Z3696,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1378,Z4157,Z1378,Z1378⟩,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3178,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3897,Z926,Z926⟩,Z1532,(R u107 Z2419 107)⟩,⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1071 6),Z3979,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),(R Z2588 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3564,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1255 121),Z4063,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1944 70),(R u117 Z2732 117)⟩,⟨⟨Z769,Z3756,Z769,Z769⟩,(R u96 Z1406 96),(R u44 (R (R Z2244 u42 42) u43 43) 44),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3231,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,(R Z3916 u100 100),Z954,Z954⟩,(R u96 Z1566 96),(R Z2459 u64 64)⟩,⟨⟨Z448,Z3407,Z448,Z448⟩,⟨Z1110,Z4001,Z1110,Z1110⟩,Z1749,Z2627⟩,⟨⟨(R u6 Z638 6),Z3595,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4087,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1978 7),Z2766⟩,⟨⟨(R u65 Z821 65),Z3784,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1425,Z2317,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u96 Z3294 96),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z987,Z3938,Z987,Z987⟩,(R u96 Z1618 96),(R u57 Z2490 57)⟩,⟨⟨(R Z499 u43 43),Z3470,(R Z499 u43 43),(R Z499 u43 43)⟩,⟨(R u71 Z1150 71),(R Z4020 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1812,Z2655⟩,⟨⟨(R u70 Z674 70),Z3645,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1344 u59 59),Z4138,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2023,(R u117 Z2788 117)⟩,⟨⟨Z863,Z3830,Z863,Z863⟩,Z1471,Z2357,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z3877,Z900,Z900⟩,Z1512,Z2392⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3319,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1039 117),Z3965,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u1 Z1644 1),(R Z2563 u58 58)⟩,⟨⟨Z574,Z3515,Z574,Z574⟩,⟨Z1212,Z4047,Z1212,Z1212⟩,(R u6 Z1914 6),Z2686⟩,⟨⟨(R u71 Z726 71),Z3725,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1385,Z4165,Z1385,Z1385⟩,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3183 u58 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z933,Z3902,Z933,Z933⟩,Z1547,Z2424⟩,⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z3983,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,(R Z2593 u122 122)⟩,⟨⟨Z612,Z3570,Z612,Z612⟩,⟨(R u121 Z1261 121),Z4070,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1950 70),(R u117 Z2739 117)⟩,⟨⟨(R u96 Z777 96),Z3761,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1410,Z2277,Z2857⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3237 u59 59),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z3924,Z963,Z963⟩,Z1571,Z2470⟩,⟨⟨(R u106 Z454 106),Z3417,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1120 7),Z4007,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 Z1783 107),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3603,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1303,(R Z4105 u100 100),Z1303,Z1303⟩,(R u71 Z1993 71),Z2771⟩,⟨⟨(R u65 Z830 65),Z3792,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1440,(R (R Z2328 u105 105) u125 125),Z2889⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3298,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z3942,Z993,Z993⟩,(R u96 Z1622 96),(R u57 Z2503 57)⟩,⟨⟨(R u107 Z510 107),Z3479,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1156 71),Z4026,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,Z2659⟩,⟨⟨Z682,Z3654,Z682,Z682⟩,⟨(R Z1348 u59 59),Z4143,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2034,Z2793⟩,⟨⟨Z872,Z3839,Z872,Z872⟩,(R Z1479 u125 125),(R u106 Z2362 106),Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3104 u108 108) u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z3881,Z907,Z907⟩,Z1517,(R u107 Z2409 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3324,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1048 117),Z3971,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u1 Z1653 1),Z2570⟩,⟨⟨(R Z578 u108 108),Z3522,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1225 57),Z4054,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),Z2695⟩,⟨⟨(R u71 Z732 71),Z3735,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1395,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z3906,Z942,Z942⟩,Z1553,Z2435⟩,⟨⟨(R u65 Z411 65),Z3380,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z3987,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1718 u42 42),Z2607⟩,⟨⟨Z619,Z3577,Z619,Z619⟩,⟨Z1275,Z4075,Z1275,Z1275⟩,(R u7 Z1962 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z792,Z3771,Z792,Z792⟩,(R u96 Z1414 96),Z2297,Z2863⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3928,Z973,Z973⟩,Z1576,Z2477⟩,⟨⟨(R u106 Z463 106),Z3427,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u7 Z1127 7),Z4011,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1795 u100 100),Z2647⟩,⟨⟨(R u6 Z653 6),Z3611,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1318 u122 122),(R Z4110 u100 100),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2000 71),(R u117 Z2780 117)⟩,⟨⟨Z840,Z3820,Z840,Z840⟩,Z1454,Z2333,Z2893⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3302,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z3946,Z1000,Z1000⟩,(R u96 Z1626 96),(R u121 Z2522 121)⟩,⟨⟨Z521,Z3489,Z521,Z521⟩,⟨Z1176,Z4031,Z1176,Z1176⟩,Z1879,Z2663⟩,⟨⟨(R u7 Z695 7),Z3665,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1365,Z4147,Z1365,Z1365⟩,Z2051,Z2805⟩,⟨⟨Z878,Z3859,Z878,Z878⟩,Z1487,(R u106 Z2367 106),(R u57 Z2924 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470314 ok2470314)
