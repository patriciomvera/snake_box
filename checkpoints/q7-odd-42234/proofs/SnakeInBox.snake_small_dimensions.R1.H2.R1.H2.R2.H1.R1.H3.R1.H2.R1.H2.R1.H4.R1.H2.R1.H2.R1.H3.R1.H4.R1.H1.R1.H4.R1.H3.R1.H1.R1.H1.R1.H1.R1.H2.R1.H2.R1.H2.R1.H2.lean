import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (lf 57727112241189) (lf 56630687883331) (lf 7315742821)) (node (node (lf 270353) (lf 12080021509) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 1080987069898670224) (lf 132507192107217)) (node (node (lf 101715631349911) (lf 12885426193) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552530070) (lf 1826911) (lf 1148555359906676926)) (node (node (lf 3422855203) (lf 136351656640566) (lf 3422855203) (lf 3422855203)) (lf 35738356211743) (lf 59930430971941) (lf 3424553))) (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 14564253893) (lf 69826572574827)) (node (node (lf 14161207443) (lf 15704342533) (lf 14161207443) (lf 14161207443)) (lf 132504104607913) (lf 679957) (lf 2056437)) (node (node (lf 10537361555) (lf 16643981329) (lf 10537361555) (lf 10537361555)) (lf 35737953542169) (lf 122610245099679) (lf 3187075)) (node (node (lf 55528088969251) (lf 131955757547606) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117039) (lf 61029942616103) (lf 3424567))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 129206509461699) (lf 132507192090831)) (node (node (lf 47830433718291) (lf 12080021511) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 122609976631447) (lf 206716307046488)) (node (node (lf 6375612447) (lf 139648178307096) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 1153045214564909264) (lf 3178765)) (node (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238511067168) (lf 1071983720075411622) (lf 3490115))) (node (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (lf 7449485359) (lf 14027448519) (lf 8855513644349823500462)) (node (node (lf 118209782210711) (lf 15704342535) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930791) (lf 14564384921) (lf 2056411)) (node (node (lf 35736342749209) (lf 14631206964) (lf 35736342749209) (lf 35736342749209)) (lf 1564843) (lf 15504023779) (lf 3277079)) (node (lf 100616656707747) (lf 97322144410151951708749891) (lf 13355938164155175485482) (lf 3424597)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57728185999399) (lf 13893165251) (lf 7584194605)) (node (node (lf 1319057) (lf 12885426181) (lf 1319057) (lf 1319057)) (lf 35737416605737) (lf 679955) (lf 141303419347121)) (node (node (lf 119309428007061) (lf 1785873) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 1576329145188204574) (lf 141304358904033)) (node (node (lf 3422904355) (lf 15033958464) (lf 3422904355) (lf 3422904355)) (lf 69823216672815) (lf 13134568226422340206628) (lf 3195179))) (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (lf 828759099802173576) (lf 14564335813) (lf 62129856897071)) (node (node (lf 1677893651) (lf 16643981317) (lf 1677893651) (lf 1677893651)) (lf 1466419) (lf 5973254165) (lf 2056419)) (node (node (lf 14698143899) (lf 92369177608216) (lf 14698143899) (lf 14698143899)) (lf 66524279119897) (lf 140202699579551) (lf 3252619)) (node (node (lf 55528894308389) (lf 15302606948) (lf 55528894308389) (lf 55528894308389)) (lf 17114325175) (lf 13208364209916567371846) (lf 3211583))) (node (node (node (lf 11342651529) (lf 3539321) (lf 11342651529) (lf 11342651529)) (lf 11879686315) (lf 128656686538946) (lf 132507192058031)) (node (node (lf 47832447049751) (lf 12885426183) (lf 47832447049751) (lf 47832447049751)) (lf 31339638579237) (lf 972895731106496662) (lf 1693419987324829752)) (node (node (lf 10805829787) (lf 117659019165736) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 9445746397715736690848) (lf 3293453)) (node (node (lf 8412526040113556504708) (lf 139653278580836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248559295) (lf 66528037642343) (lf 3162439))) (node (node (node (lf 1302673) (lf 57349) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 14966972619) (lf 1974385)) (node (node (lf 7896026205551422750854) (lf 16643981319) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835947558) (lf 136904298930329) (lf 210015244632158)) (node (node (lf 106113677910169) (lf 128654940913716) (lf 106113677910169) (lf 106113677910169)) (lf 12819194011) (lf 15772475619) (lf 3178785)) (node (lf 127005875314855) (lf 15235326147) (lf 130307900137643) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (lf 89464347826474012186542088) (lf 15503843527) (lf 132507057873069)) (node (node (lf 1543675923) (lf 1785861) (lf 1543675923) (lf 1543675923)) (lf 91880723694654925561987088) (lf 14430134467) (lf 1085498367919390896)) (node (node (lf 7969822190145161576596) (lf 15301640209) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136309) (lf 123710025195679) (lf 141303956250817)) (node (node (lf 15235063971) (lf 131954281152576) (lf 15235063971) (lf 15235063971)) (lf 11732696719070564040734) (lf 130307497435301) (lf 3375413))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 11745468587) (lf 118760544960648) (lf 61030076833871)) (node (node (lf 86321931657363) (lf 139271) (lf 86321931657363) (lf 86321931657363)) (lf 3691405347) (lf 52232775720983) (lf 1859763)) (node (node (lf 10537361557) (lf 117657945423896) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 9371950412022486253726) (lf 3449251)) (node (node (lf 88255274414894044026257412) (lf 16644784248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551833759) (lf 13208364209366475784230) (lf 3375425))) (node (node (node (lf 1286289) (lf 3391869) (lf 1286289) (lf 1286289)) (lf 1450157) (lf 7449747535) (lf 131407411994831)) (node (node (lf 87421443301523) (lf 1785863) (lf 87421443301523) (lf 87421443301523)) (lf 1387139475112869924) (lf 8120901719) (lf 1153058410180837560)) (node (node (lf 10671579287) (lf 126455112319016) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 7181475939) (lf 3244303)) (node (node (lf 30239724216359) (lf 139653412798566) (lf 30239724216359) (lf 30239724216359)) (lf 17248559265) (lf 62129454227497) (lf 3244363))) (node (node (node (lf 1433735) (lf 139269) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 16040845519) (lf 62129722695729)) (node (node (lf 31337759301653) (lf 10200743953) (lf 31337759301653) (lf 31337759301653)) (lf 11437260579116744491030) (lf 122610245001371) (lf 141304358887647)) (node (node (lf 123708011454621) (lf 105565330604086) (lf 123708011454621) (lf 123708011454621)) (lf 1581213) (lf 15772442787) (lf 3227941)) (node (lf 127005875364007) (lf 14161633475) (lf 9224444023324234498218) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 127008023044291) (lf 130307833233580)) (node (node (lf 10134659219) (lf 15301640197) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 981902380672499858) (lf 811091)) (node (node (lf 1269787) (lf 15704342545) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 140202833862863) (lf 1157564758855778496)) (node (node (lf 15235113123) (lf 15034138710) (lf 15235113123) (lf 15235113123)) (lf 17114341567) (lf 1099004218327990436) (lf 3506485))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (lf 129204361715875) (lf 58829174300739) (lf 69826438291535)) (node (node (lf 702645114753925252) (lf 10200743943) (lf 702645114753925252) (lf 702645114753925252)) (lf 12148170915) (lf 12617969311018801217558) (lf 16712114357)) (node (node (lf 1286293) (lf 126454038577176) (lf 1286293) (lf 1286293)) (lf 136901614297269) (lf 141302345490641) (lf 3383707)) (node (node (lf 125905692565667) (lf 15705309290) (lf 125905692565667) (lf 125905692565667)) (lf 11806208975238511067168) (lf 130857387704486) (lf 3522881))) (node (node (node (lf 1417373) (lf 3539325) (lf 1417373) (lf 1417373)) (lf 1941677) (lf 7449731143) (lf 140203773452495)) (node (node (lf 118208171548823) (lf 15301640199) (lf 118208171548823) (lf 118208171548823)) (lf 1387139475112755220) (lf 15101272279) (lf 17114816731)) (node (node (lf 14966579351) (lf 139649252048936) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 6913024067) (lf 3522835)) (node (node (lf 56628540203047) (lf 136355548954736) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 1925227) (lf 3211601))) (node (node (node (lf 1695919) (lf 10200743941) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 15101206735) (lf 13577312605488510795824)) (node (node (lf 84628054252196339615170568) (lf 12080021521) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107859607) (lf 1126021967331868826) (lf 1153061709118554334)) (node (node (lf 8265006124671624773776) (lf 125356540198966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953493661) (lf 59930162520133) (lf 3227943)) (node (lf 8486322024707295297670) (lf 1459221259480481796) (lf 9224444022773874507946) (lf 3342687))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (lf 31339370061863) (lf 56630687948871) (lf 7315742765)) (node (node (lf 401425) (lf 12080685108) (lf 401425) (lf 401425)) (lf 1450033) (lf 1728595) (lf 132507192107185)) (node (node (lf 119307817394327) (lf 12886089792) (lf 119307817394327) (lf 119307817394327)) (lf 828762948696850582) (lf 69825364418639) (lf 141304358969585)) (node (node (lf 6644080675) (lf 139650191573046) (lf 6644080675) (lf 6644080675)) (lf 69823350956087) (lf 57731139018789) (lf 3457321))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (lf 828759099802173604) (lf 13356277897) (lf 62129856929871)) (node (node (lf 7748434236364146507923) (lf 15704563818) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 5570600981) (lf 2007267)) (node (node (lf 14698127515) (lf 16644186232) (lf 14698127515) (lf 14698127515)) (lf 66524816023605) (lf 140202699612367) (lf 3195139)) (node (node (lf 55528894275619) (lf 136353804124246) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 61029808365639) (lf 3473719))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 129207314800843) (lf 132507192090799)) (node (node (lf 47830836387863) (lf 12080701492) (lf 47830836387863) (lf 47830836387863)) (lf 1466531) (lf 122609976533143) (lf 206716307046456)) (node (node (lf 4228112407) (lf 98967321215016) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 1013431976446263456) (lf 3195149)) (node (node (lf 6641602578041397330052) (lf 128658162139236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187618644951072) (lf 62129454243941) (lf 3195205))) (node (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (lf 3154468903) (lf 14966989007) (lf 9372026984762365821102)) (node (node (lf 6715326495144419672198) (lf 15704580202) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307680279) (lf 136903762043033) (lf 3113068)) (node (node (lf 1297054836638023696) (lf 15033860148) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 1564827) (lf 15772459235) (lf 3408153)) (node (lf 127004935774371) (lf 13356277955) (lf 138004750246123) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 89462576903014139050622984) (lf 14430036163) (lf 7315693613)) (node (node (lf 1450129) (lf 12885991488) (lf 1450129) (lf 1450129)) (lf 62125695672361) (lf 5839151171) (lf 132507057660081)) (node (node (lf 101715631349897) (lf 1786001) (lf 101715631349897) (lf 101715631349897)) (lf 35737953558581) (lf 123710025195735) (lf 141304358904001)) (node (node (lf 11208532131) (lf 125357211287616) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 13134550210374361710628) (lf 3244331))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (lf 828759099802157192) (lf 118761216065732) (lf 69826572574799)) (node (node (lf 3556941843) (lf 16644087928) (lf 3556941843) (lf 3556941843)) (lf 3691421747) (lf 565269) (lf 2056403)) (node (node (lf 14698111123) (lf 98966247473176) (lf 14698111123) (lf 14698111123)) (lf 35737953443865) (lf 8265145767599913156766) (lf 3326211)) (node (node (lf 55528894341157) (lf 15436824678) (lf 55528894341157) (lf 55528894341157)) (lf 17114325167) (lf 13208364209916567371814) (lf 3277119))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 1695823) (lf 140203907735759)) (node (node (lf 84022336846697872777953286) (lf 12886007872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339638579221) (lf 999917878962077846) (lf 136905641107641)) (node (node (lf 10805829783) (lf 14631108648) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 1153045214162190496) (lf 3326221)) (node (node (lf 8412526040113757855876) (lf 128658296356966) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12953526449) (lf 62129454243881) (lf 3342663))) (node (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 16040714443) (lf 62129856946225)) (node (node (lf 1253401) (lf 16644104312) (lf 1253401) (lf 1253401)) (lf 11437260579666835947542) (lf 16711884953) (lf 210015244632126)) (node (node (lf 123705863954585) (lf 131953475846196) (lf 123705863954585) (lf 123705863954585)) (lf 1126004372394033306) (lf 15504007363) (lf 3211553)) (node (lf 100617059360931) (lf 13624729795) (lf 131407411765419) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (lf 89464347826477860678582280) (lf 15503909063) (lf 130307900350637)) (node (node (lf 3422724115) (lf 1785989) (lf 3422724115) (lf 3422724115)) (lf 91882494582086001678942224) (lf 14430134419) (lf 9445818464107209818288)) (node (node (lf 7969822186296669536392) (lf 15302008932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558569) (lf 123710025162959) (lf 141303956119745)) (node (node (lf 11476983971) (lf 136352327729216) (lf 11476983971) (lf 11476983971)) (lf 12953575607) (lf 1099008066820260036) (lf 3391797))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 118761216065672) (lf 61030076833839)) (node (node (lf 99516071190675) (lf 1187847) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 52232641372183) (lf 1728691)) (node (node (lf 1286299) (lf 14630977560) (lf 1286299) (lf 1286299)) (lf 106115288719541) (lf 123710025179345) (lf 3482023)) (node (node (lf 88255274414894044227608580) (lf 17047437438) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 9371810785588483047582) (lf 131407143526599) (lf 3408193))) (node (node (node (lf 1417361) (lf 3416479) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 5302214727) (lf 131407411994799)) (node (node (lf 100615582834835) (lf 1785991) (lf 100615582834835) (lf 100615582834835)) (lf 1387139475112869908) (lf 5973401625) (lf 136905573990584)) (node (node (lf 12819095707) (lf 128654135607336) (lf 12819095707) (lf 12819095707)) (lf 106115288604825) (lf 6778806339) (lf 3260687)) (node (node (lf 56628003282983) (lf 131957099724906) (lf 56628003282983) (lf 56628003282983)) (lf 106115288670369) (lf 66527500738601) (lf 3293515))) (node (node (node (lf 1695879) (lf 1187845) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 8781650092566125297862) (lf 13577312605488510992464)) (node (node (lf 48930482233367) (lf 10201735192) (lf 48930482233367) (lf 48930482233367)) (lf 105015777091763) (lf 120410684874907) (lf 141304358887615)) (node (node (lf 123708011454617) (lf 117659958689846) (lf 123708011454617) (lf 123708011454617)) (lf 1482925) (lf 8634112179769926238370) (lf 3309861)) (node (lf 6715398561535624495238) (lf 8338874188302428700867) (lf 8781713157805590528170) (lf 3162463)))) (node (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (lf 97318121824393) (lf 127008023109831) (lf 131957302001836)) (node (node (lf 10403094675) (lf 15301910628) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 729171) (lf 811059)) (node (node (lf 87421711769747) (lf 15704662122) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136297) (lf 140202833862815) (lf 1157564758318907584)) (node (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691372719) (lf 9003074083391570215076) (lf 3522869))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 15772016811) (lf 181424653688898) (lf 69826438291503)) (node (node (lf 810733704834072708) (lf 10201653272) (lf 810733704834072708) (lf 810733704834072708)) (lf 12148170899) (lf 12617996332616565440534) (lf 16443547829)) (node (node (lf 1302559) (lf 128653061865496) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 123710025113761) (lf 3178761)) (node (node (lf 125906229436579) (lf 16107962480) (lf 125906229436579) (lf 125906229436579)) (lf 1441187619047669808) (lf 1071983720075411622) (lf 3547567))) (node (node (node (lf 94568470151300) (lf 3359103) (lf 94568470151300) (lf 94568470151300)) (lf 1433647) (lf 7449862223) (lf 140203773452463)) (node (node (lf 118209782161559) (lf 15301927012) (lf 118209782161559) (lf 118209782161559)) (lf 12416622757) (lf 136904298930391) (lf 2089211)) (node (node (lf 14966841503) (lf 100067638165556) (lf 14966841503) (lf 14966841503)) (lf 7084382990303170461848) (lf 6913024035) (lf 3277077)) (node (node (lf 88858040197222780681601030) (lf 139654083887216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 61030211084363) (lf 3342673))) (node (node (node (lf 927837191354318982) (lf 10201636888) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 16174948559) (lf 13577312605488242360368)) (node (node (lf 84628054252200188107210760) (lf 12080783412) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015642841239) (lf 1126021967331803290) (lf 1153061709118554302)) (node (node (lf 8265006124671624741008) (lf 126456051843126) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105565197271196) (lf 59930162520101) (lf 3309863)) (node (lf 1384489) (lf 15369543875) (lf 1941613) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (lf 26940786663433) (lf 12027664488512300269574) (lf 7584194661)) (node (node (lf 663569) (lf 12214255621) (lf 663569) (lf 663569)) (lf 35737416622121) (lf 712787) (lf 141303419363537)) (node (node (lf 101715094462601) (lf 14362001425) (lf 101715094462601) (lf 101715094462601)) (lf 855785096552431766) (lf 69825364418591) (lf 141304358969569)) (node (node (lf 2886000675) (lf 117660629778496) (lf 2886000675) (lf 2886000675)) (lf 69823350956079) (lf 59930162274341) (lf 3522857))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (lf 792726454291169416) (lf 14564335815) (lf 69826572574823)) (node (node (lf 1220629) (lf 16107044869) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 729157) (lf 2007251)) (node (node (lf 10671579283) (lf 17046683665) (lf 10671579283) (lf 10671579283)) (lf 31339638497305) (lf 140202699612319) (lf 3219847)) (node (node (lf 29140078370853) (lf 139652339056726) (lf 29140078370853) (lf 29140078370853)) (lf 12819292335) (lf 61029808365607) (lf 3506487))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315267629) (lf 129207314768067) (lf 140203907735783)) (node (node (lf 47832447000599) (lf 12214255623) (lf 47832447000599) (lf 47832447000599)) (lf 1466515) (lf 999917878962176198) (lf 206716306915384)) (node (node (lf 6375596055) (lf 100066832859176) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 1153045214564909216) (lf 3244301)) (node (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575609) (lf 66527500755045) (lf 3227973))) (node (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (lf 4228243499) (lf 16040730831) (lf 9372026984762097385646)) (node (node (lf 7895918115861830975622) (lf 16107044871) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30239992635415) (lf 16711950553) (lf 2089087)) (node (node (lf 1297071879269629968) (lf 125356405981236) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 1466523) (lf 15369789635) (lf 3424537)) (node (lf 100617059377319) (lf 13624713411) (lf 131407546245323) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 89464347826477860678582308) (lf 15503777987) (lf 13429734148749317144620)) (node (node (lf 1712273) (lf 14362001413) (lf 1712273) (lf 1712273)) (lf 62126769446957) (lf 5839151123) (lf 1153054011731837136)) (node (node (lf 6789122479188201341064) (lf 1835025) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813353) (lf 123710025195727) (lf 141304358772929)) (node (node (lf 11476967587) (lf 126456722931776) (lf 11476967587) (lf 11476967587)) (lf 11732417495893667069982) (lf 13134568224772871192612) (lf 3309867))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 972891882010476680) (lf 69826572574767)) (node (node (lf 3556974613) (lf 17046683653) (lf 3556974613) (lf 3556974613)) (lf 3557187619) (lf 1531272257321074708) (lf 2056371)) (node (node (lf 981871590655615122) (lf 100065759117336) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 9371954918371161129118) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 15705260138) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17114325151) (lf 13208337187768711561254) (lf 3309887))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (lf 1417387) (lf 5436465223) (lf 140203907735727)) (node (node (lf 84023517438318590189256710) (lf 14362001415) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 999917328870719638) (lf 140754200461528)) (node (node (lf 12819112095) (lf 15033761832) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 1859683) (lf 3162383)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 17248559289) (lf 66527500754985) (lf 3162443))) (node (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 14966972615) (lf 62129856913457)) (node (node (lf 18143619768341) (lf 17046683655) (lf 18143619768341) (lf 18143619768341)) (lf 11437233557518980268054) (lf 122610245066955) (lf 210015244501054)) (node (node (lf 123708011454623) (lf 136351522422836) (lf 123708011454623) (lf 123708011454623)) (lf 1581237) (lf 15504007331) (lf 3277089)) (node (lf 127005338427555) (lf 14161600707) (lf 129207851638955) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (lf 89464347826477860678565896) (lf 118211393151171) (lf 132507057823917)) (node (node (lf 3422740499) (lf 1835013) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 14698569923) (lf 1153054011731607728)) (node (node (lf 7969822190145161576584) (lf 15435874321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558553) (lf 140202833862871) (lf 141303419248833)) (node (node (lf 12013854883) (lf 139650862661696) (lf 12013854883) (lf 12013854883)) (lf 12953575599) (lf 1099008066820260004) (lf 3424565))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (lf 15772000427) (lf 118761216049288) (lf 69826438324303)) (node (node (lf 99516339626131) (lf 1105937) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 12617996333166656897094) (lf 1126034062429536434)) (node (node (lf 10805813397) (lf 15033630744) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 141302345490649) (lf 3514795)) (node (node (lf 99517145063587) (lf 15302656100) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 131407143297191) (lf 3440961))) (node (node (node (lf 1286277) (lf 3441021) (lf 1286277) (lf 1286277)) (lf 1417381) (lf 6375989323) (lf 140203773485263)) (node (node (lf 118207768879251) (lf 1835015) (lf 118207768879251) (lf 118207768879251)) (lf 11363446580124630417428) (lf 66526426882073) (lf 140754200232120)) (node (node (lf 14966579355) (lf 131952670539816) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 6778806307) (lf 3293455)) (node (node (lf 56628540153895) (lf 136355146301546) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933327044768) (lf 66528037642281) (lf 3490127))) (node (node (node (lf 1433759) (lf 1089553) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 1712209) (lf 13577312605488510992432)) (node (node (lf 48932092846103) (lf 11274616849) (lf 48932092846103) (lf 48932092846103)) (lf 101717107957927) (lf 1126021967331868874) (lf 141304358756543)) (node (node (lf 7084274890716363292816) (lf 14631223350) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1482909) (lf 1876069) (lf 3162407)) (node (lf 8486285992611741450374) (lf 1613893) (lf 9224444023324234301610) (lf 3211615)))) (node (node (node (node (lf 873787397950718084) (lf 3178861) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168319113) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 14161191059) (lf 15435874309) (lf 14161191059) (lf 14161191059)) (lf 132503030833321) (lf 5973368853) (lf 679987)) (node (node (lf 10671595675) (lf 16107044881) (lf 10671595675) (lf 10671595675)) (lf 66524279136281) (lf 122610245099727) (lf 1157561459784024256)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 1099008066820014244) (lf 3359031))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (lf 15771984035) (lf 181426532761675) (lf 132507192090855)) (node (node (lf 810733705035423876) (lf 11274616839) (lf 810733705035423876) (lf 810733705035423876)) (lf 1499315) (lf 122610110881991) (lf 136355885383860)) (node (node (lf 2214846487) (lf 131951596797976) (lf 2214846487) (lf 2214846487)) (lf 106115288719513) (lf 141302345490593) (lf 3211529)) (node (node (lf 125905692598437) (lf 16644833400) (lf 125905692598437) (lf 125905692598437)) (lf 1441187619047669792) (lf 127008761233574) (lf 3359043))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (lf 3288719399) (lf 100949364644900102929465414) (lf 9372026984762366017742)) (node (node (lf 100615985488019) (lf 15435874311) (lf 100615985488019) (lf 100615985488019)) (lf 9002839869819446395028) (lf 123709622509721) (lf 16846250203)) (node (node (lf 8191210140627843104918) (lf 105565196386356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594008) (lf 7181459523) (lf 3162391)) (node (node (lf 88859811084653856798556166) (lf 139654620758136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644342851) (lf 13355938164705535475786) (lf 3375445))) (node (node (node (lf 1187857) (lf 11274616837) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 132506252353743) (lf 13577312604388730732592)) (node (node (lf 84628054252200188107194376) (lf 12214255633) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642742935) (lf 1126020317460381850) (lf 1153061709118423230)) (node (node (lf 1335331) (lf 128655075131446) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 55531981545509) (lf 3375401)) (node (lf 26940786663461) (lf 125357547602052) (lf 62129722712165) (lf 3375461))))) (node (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (lf 57727649128487) (lf 12027736546106338197510) (lf 62129722662957)) (node (node (lf 1187977) (lf 12214902838) (lf 1187977) (lf 1187977)) (lf 62126769446959) (lf 680003) (lf 141303419347153)) (node (node (lf 119309428007063) (lf 14362484822) (lf 119309428007063) (lf 119309428007063)) (lf 855784546461073558) (lf 1576312102153994270) (lf 141304358969537)) (node (node (lf 3422871587) (lf 14631305280) (lf 3422871587) (lf 3422871587)) (lf 69823350956063) (lf 13134568226422340206660) (lf 3162411))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (lf 828755251310133384) (lf 14027382921) (lf 62129856897103)) (node (node (lf 29138736029715) (lf 16107217008) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 729109) (lf 2007219)) (node (node (lf 120407194820755) (lf 17046839422) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 140202699579599) (lf 3227907)) (node (node (lf 55528357437477) (lf 1835226) (lf 55528357437477) (lf 55528357437477)) (lf 12819292319) (lf 61029808136231) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315234853) (lf 119860593516738) (lf 132507192058063)) (node (node (lf 47832446984211) (lf 12214919222) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 999917878962176150) (lf 1693419987324829752)) (node (node (lf 6375858207) (lf 105564391079976) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 1153045214564843680) (lf 3260685)) (node (node (lf 8412526037914533249156) (lf 136354743648356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953575585) (lf 57731273498665) (lf 3342661))) (node (node (node (lf 9961593105864873607174) (lf 3539327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 13893198023) (lf 9372022478413690945710)) (node (node (lf 7896026205551489900678) (lf 16107233392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307581975) (lf 15101272217) (lf 69826438225983)) (node (node (lf 123705863954589) (lf 126455917625396) (lf 123705863954589) (lf 123705863954589)) (lf 1400987) (lf 15369789603) (lf 3490073)) (node (lf 127005338443943) (lf 14161584323) (lf 131407546245291) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 89464347790445215167578120) (lf 14430101703) (lf 132507057873125)) (node (node (lf 1204243) (lf 14362386518) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 14698602707) (lf 1153054011731837104)) (node (node (lf 7969714099905612644488) (lf 1835153) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 140202833862875) (lf 141303956250849)) (node (node (lf 12013838499) (lf 128655746220096) (lf 12013838499) (lf 12013838499)) (lf 11732696719620923834398) (lf 130307497681093) (lf 3211569))) (node (node (node (lf 1613957) (lf 3539313) (lf 1613957) (lf 1613957)) (lf 1342097980676988962) (lf 114362498449544) (lf 69826438324327)) (node (node (lf 10182836929063844724740) (lf 17046741118) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3557187603) (lf 1761367) (lf 1859795)) (node (node (lf 10805813403) (lf 105563317338136) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 9371954918370892693662) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 16107913328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833775) (lf 13208364209916567142438) (lf 3350935))) (node (node (node (lf 147337511043076) (lf 3375485) (lf 147337511043076) (lf 147337511043076)) (lf 11879686309) (lf 6376005711) (lf 140203773485287)) (node (node (lf 84023517546408279781031942) (lf 14362402902) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339638464533) (lf 1777753) (lf 140754200461496)) (node (node (lf 14966595743) (lf 125355600674856) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 6913040483) (lf 3211535)) (node (node (lf 56627600613411) (lf 136354877866086) (lf 56627600613411) (lf 56627600613411)) (lf 17248559281) (lf 66528037642341) (lf 3195211))) (node (node (node (lf 1302663) (lf 1106053) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 16040714439) (lf 62129722695761)) (node (node (lf 13745439023113) (lf 17046757502) (lf 13745439023113) (lf 13745439023113)) (lf 11437260579666835849238) (lf 122610245066907) (lf 1720444884026638398)) (node (node (lf 123705863938201) (lf 139650057355316) (lf 123705863938201) (lf 123705863938201)) (lf 1581229) (lf 15772442819) (lf 3178789)) (node (lf 127005875298467) (lf 15235342531) (lf 9224444023324234498250) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (lf 101716168335525) (lf 127007486173379) (lf 131957302050988)) (node (node (lf 82814444134824463330082835) (lf 1835141) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 14698569875) (lf 1153054011597390000)) (node (node (lf 7969822190145161560200) (lf 15436226662) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023607) (lf 123710025162911) (lf 1157564758855909568)) (node (node (lf 15235080355) (lf 14631485526) (lf 15235080355) (lf 15235080355)) (lf 12953575583) (lf 1062975421309026468) (lf 3473717))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (lf 11745452195) (lf 1663051) (lf 69826438324271)) (node (node (lf 99516339658901) (lf 1187975) (lf 99516339658901) (lf 99516339658901)) (lf 1482931) (lf 12617996333166656897046) (lf 16712114405)) (node (node (lf 1319069) (lf 125354526933016) (lf 1319069) (lf 1319069)) (lf 101717107974297) (lf 123710025179297) (lf 3547567)) (node (node (lf 125905424130211) (lf 15436873830) (lf 125905424130211) (lf 125905424130211)) (lf 35738356162593) (lf 130857387704518) (lf 3473729))) (node (node (node (lf 1417349) (lf 3473789) (lf 1417349) (lf 1417349)) (lf 15906218149) (lf 6375989319) (lf 140203773485231)) (node (node (lf 100615985504407) (lf 1835143) (lf 100615985504407) (lf 100615985504407)) (lf 1387137825643986964) (lf 8120901657) (lf 17114816747)) (node (node (lf 12819095703) (lf 136350717116456) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 7181492323) (lf 3326223)) (node (node (lf 56628540137507) (lf 139653681234026) (lf 56628540137507) (lf 56628540137507)) (lf 1597507) (lf 13282196226605860028456) (lf 3178833))) (node (node (node (lf 1695903) (lf 1187973) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 184723389923344) (lf 111225344864161882050265136)) (node (node (lf 84628054252200188107210772) (lf 11275477032) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015777091751) (lf 999919527894007962) (lf 140203773386943)) (node (node (lf 8264866511433774596240) (lf 15033876534) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12953493677) (lf 57731139264549) (lf 3211559)) (node (lf 8486322024707362447494) (lf 6778560579) (lf 9224435015574619766954) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 101716705222793) (lf 14027382981) (lf 62129856929895)) (node (node (lf 10403111059) (lf 15436128358) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 680005) (lf 203416228479026)) (node (node (lf 120407194837147) (lf 16107315312) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 140202699612375) (lf 3162371)) (node (node (lf 29139809902627) (lf 128657222615126) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117047) (lf 1892455) (lf 3408183))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 120410416439491) (lf 140203907735787)) (node (node (lf 1237015) (lf 11275395112) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 122610110881943) (lf 2039929)) (node (node (lf 4228128799) (lf 136349643374616) (lf 4228128799) (lf 4228128799)) (lf 136902151184567) (lf 141302345375905) (lf 3227913)) (node (node (lf 125906229469349) (lf 17047486590) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047604256) (lf 130857387475110) (lf 3391811))) (node (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (lf 4228259887) (lf 14027448523) (lf 9372026984762366017710)) (node (node (lf 118209782145171) (lf 15436144742) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 16711885015) (lf 2056427)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 9150449853405299277976) (lf 7181459491) (lf 3227927)) (node (lf 96218610196643) (lf 5033746499) (lf 13355938164705535475754) (lf 3391829))) (node (node (node (lf 139273) (lf 11275378728) (lf 139273) (lf 139273)) (lf 16040583343) (lf 16175079633) (lf 141303419363565)) (node (node (lf 88520954929289) (lf 12215001142) (lf 88520954929289) (lf 88520954929289)) (lf 855785096552530086) (lf 9224371956382669815962) (lf 1153061708313116862)) (node (node (lf 2617548835) (lf 131953610063926) (lf 2617548835) (lf 2617548835)) (lf 35738356211759) (lf 59930430971973) (lf 3408169)) (node (lf 22542605918217) (lf 1630279) (lf 7584194667) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a42076c88d01ea133c05f8025004603b44448aad16122204399888501e60b9c5384733867e2c4a079c4cf017e03d45568aeb0f0503b644680f5099e02fc438800110d203b444280f3161e220444a8ab3115a1ccc1be8143070a033c3af82bd0e520c1c3a8806714ea112c554873910b62abc44e8af18c721ba2557c87310d6007c0f881ef155d1cce578873311392bc626786cd0d4a2bfa3c0c8430f011cce2678b13068621f439986a50d6e131c44c85010b8e29ec3768a830ff903ce0768885111a03d405f800110d203cc0a180cf0ebe1ca43a88aa306fa2b1c44084cf10e221a41c2806714ea1ce442d8aa915e21ba2557caaf00f52bc631588a50e1e2252554c5011656131a53ac025004629d2079c0f315e622b2079cb2d0672133c35c86d281db223407980ed06fa0e0c45686db0dfa145444a40ed817e03b455988ac81db03d426780bf0e661a940764733899e1b32079c88d01ea03cc05f873307062a8e57888ac8e67133c012802315ee22b45518703113a2294399887d151a22041de8b0b05b11cce0128021155207543994af795ee2cb644088950e1e2b3c4524af7899e2cb443e88950e1e229414783c10f621ce442d8af6965b133c5464ae795ce2b1a595c48f11212ca6194832f14db29b44404a7b804e009453d4b27873e2a6a58fcb1f164b2b5c4444b238a9e16b258fc30906422c7c4404ad787262b5a590c1e90b712c7e35c86ce962b2c544404b1d8ffe1dfa58dc6590df12c6620985b6962f07a454a4b15804a008c01080fd05b22c1c3b14b1390e621ac36886a50d4e131c26483030602056c2368b1184f601ea554c5c715521adc44c4b0f86722c3635c86d096172c1c3d9445188a21ba2538ca71099e009401086cd0daa1a9435b83550992226443e84130422171c44e4b098d720d2c3684b0790a61e4a582c4ad09062244581c50b098d2bae5758b0189ae22a2575c4cf039a296c36a889d06aa2baa551c4cf15452bfe20984c88fff214c3ff47838f061b3257ec0fd15f7211c3b3c7fb0ecd2ab626b8aac95f327f43128a8694cf299c3754aad912a1c4c4544aa3955a22523c1c6b915462202399c211051e1e0c39983c095ef2ac4376889d0a022aaa57ac62f0b611e763ce885d0f6103b635c84c71102140407686ec9567133c559889490831cc44204af389ae22a4578c70511292bbe1de8aed9082210c3da4aeb83aa21f2574c85b0e721ec41de4ae786fa0ef2572c6ed08b61baa571c6ab098d2b8654286ec95bf12d422c86e895bb18ac3744adb85420f5256cc20b10f92b5e15e8300959b0ce435c8acc959f009401182d90f221e4c567879495ab1c14456870f114a2b4456947338e661eda569c02700462b22568c7dd0fbe1f84567c7390e5e1cc442d87b310aa1bac1dd866b0dc52b3627286d09597211440685aa959312142564ac7856a0ce41804ac58e661e0a561c51d088613fa560c3550d9d2afe26f86d4957b0cec1824abb8c8a1bea55cc83f156f214c4284ab589b61c4c3664ab38a2a131c35286cc95631c3c375862511492abe5018517098d2ab628a8aab8826132a554c5cb114a2a9e3818aa589be1b32551c02500460aac16a82e9154328743c84a9f8e5e202254ec501098d2a6e15a8333060129e653c878294ef0d0c53b479b8e6e1e6a54cc2a104512a5e16a87930e5e20fc3624a95856a0cd41814a938e6a1f92548c58b100712b43f1c803105a1f8a547c8530fbd2a3635c834f0da52a2e5178796951318943648a878dd62a1641e8a8390ba216a540c5a914ab295441e4a7f9082210c4144a7d8a3e133253dc54f0b1529e6416884494ef0af41814a758f220b623bcc83b0ef129ce19f86ce94e31dfc537c72f0f260b62536c36d111129ae20184b508b616a2534c7ed14cf210c4304a658696298e38886ce94c3104c2de4a3994721e4a52fc2b506720c0a52ec70f0d99296e20984df0b7a1abc2644a5985560c340ea82d514af16b43c88a5590ba201a529c54f0b1103b6155885b10c21ce439887910f621e8416983bd01da0baa528c595149f185402d4a4188de2902526c65b08de01ea525c23d0bf1292631e85f8948f1ae435a4a458aa218042ee4a438aa2180437185dd102b213c42e8814948309fc03d4a3f8e061be251ec61f136d1df6403885d0ef90d96359836509f128ee3ff8a3990a620fa51ac0c9018e28d251bc7a3101b20b44064a3583ae0764507ca0f001128ce1d685290e0128c609584f8945f1ccc4014a2d818a0baa515c5690d69288600481ab144128a62f8825900b5289e13d819a8e9f1d3c3a1c04f0e4b1c943a14a258c3e16aa38fc71f0011288e0048a21809e1c7c4258740943f20f450ec85d0f392866033847714321d3250dc7cd1433212c3eb4a178d6227e250ac6050dc5284e20984c49423102421f83f2941f019c391884d0e9d28363a7806694171cc442a4a0987d20f942f74a078d821b142e48317132128161a0811494071244249801c9403078c2de49ff81b613224fec5c90d8527ee20989f983d216f24fbc2bd0d6927d62e786c293e7278436249f1862e1b124f7c5c90d8127b64b385c912d527ae191897093d325c4196894493cf27944b8832312b52796188831712b9278e4f189c7139e170c4ec49e393c627042e489c493c717142e789cc93c326f44efc4d11331) (ReplayFast.packedGroup 6 0x1ba260bc4df182b1adc3694c1388161312608c51f0e01209635b86ce900f20944034c0f8e2a303623f8694981719d4604c6e3156e209a603c36b026628a23e4c84b0f91301636e85f09807153c31285aa980307a417f4bff8ba22dd25fec1ef060d2fee20885bc97f30e2c5fbc5050dd92d9e2b68b6697eb0e9c5204bf394720b425dac3cd17692fc638186cc97df17143618a550b592fb616e813901712fae1ce80d706012fa636d89b297cf00bc2cc483390661a7a5f2c1b70b292c4601f8b1097c719341d586fa97c30a64326869497bf1e6c1694bdd876214a437e4a8b83522a2c5ca4bdb82ae13325ecc4f909f60fc42244bd78a9e15444e5474d90961d32545ca8b05a12f561f284488ec3019c065875310461d823f1c7e30b152f4e05f84b897a30ea41834bcf855628b25e6c5c30b0d03ce046808b0c7a03ca3f0c8430fc1200642188008ecb210c3b24bcb877a1e741754bc9851e0f025e3c6e10d692f1642a87a105d51e9e3dd87a69787006404f87b88bdb17b41b54bc18ac22efa3c9c83f10a61e4c1558b30977f0ad435d86b4977b20343f74a85950a1ba25ddc9170c5e246a5dccb8d0dd12ede0f185b8976b0f2417f4bb38c3a1baa5d8c563175f1b7c35a482b905a20aa5d6c11711e52eae2fe8baa8933005c00d8498975715442c44a3585d628d417447518ea2019a540ca810d812ea61d486fc974f0e6437e4b3f86622cfc47b4ba5803204ac3dc4815902a177a5d1c8f71656245a5d0c05300a20dea59ec2ab16792e7e42c879b05a1209642e8824973b19942f74b9b8c3e155c2d44b9985560b4a5cbc2ab05a12e560d48a529727104c26f8432972302b416a4b8f83aa16aa54fc1d50d3e16ac54f88328f43210c3d04b8d90c2202e421880a971708f42fb4b8981b60cf408a4b8781b604525c2c4d7065e1b122b9c017003215ca5c1c5610d692e060d482d896ff0a3c1094b7d811a021c21a4b7b940620f25bcc0c5096d2dce5b982d296ef0adc35a4b75851e19d25b6c60116d92dce501879096e318843744b6f869e1b3a5b6cb430b112bae5758588967f022c0438309063a2cfa5b5ca3b0b112da60f785c096cf07bc2de4b65889213d23dcc44909fd1cde39b87b896c7112427e4b618c5e16a2401c8030b191cbe3978b5d12452d7e36d86fa96bb13944874b4394162cda59ec36d11f5282e50588008e5f133c5a1872f107e2cf25adc5c50d812d6631785aa967b0674045808716aa2cf447b4b578c3a16aa5aac5d30d812d4e0fe83ba96a3121c2448a22969f0e0c533c2e914ce1e825a6c5510bfa173c2c34723909a1c8a5a5c08d010e104c217474f8e9e019a5a4c2ab05d52d1e21d85e096872d0c48d4b458c5e1fa25a1c851166d2b260568ac88e831d040274b33811a022c2e78b329683160c2564b3f845207a447f4b3d84560c243624b3b83d22c5259cc3290d892cde30086e2966b20fc390c72f10a21b8a38fc7210e3d2cce34b891e966302b41694b2f87ea10ba561c6dd091e2b0a3e6c84b0f992cb61f283fc96570cec594c1e904512c960f685bc963f19240f685b8962b0cec17f4aaf88362aba589c01b083216dc2de864903e52c3e3248694961b227c44d8b098ac21662582c4c7084a1332581c3a10c9a1bfa580c4e70a912bde20885b695e721cc435865b0cb201ea575ca3b0d812b9e2688ad295b31a5c139868c95ab20fc3604ad183c20c0a567c25104552b364308ac790821b02558c513081e132a557c6470b6d2aa60248114954722843008898952f2a3c41f4a7b8092044a3f4c3830dd51ce639c87e9096929d631f8a3e94e32a2c16c4a6d87061bb2534ca6909691fb642187ec940721743f4485b86a21ae43f9c4eb0da51f7e1a88b0c81db1f7c44e40cf819e22a459480ec8fbf29ec44c472d80ce0e343a988230f5503b607680cf11521cb4362883f0e5e1f7c56947e58db61bf2396c0ed019e22a43968329004a008c3c1c6c514de20fa3abc02500460aac54b472d94da033c454832f111a03b405f86c5107e1cbc3ef872d1129114622784508e63212c3f9472d89b21e0a394c7f9076f019c3968756819f033c062888501da02fc1db8309163e0c24394888106422c92394cac714be2b441be832b10fa07a444e88950e0a22b4558885b0e721f7456943b7819e031444280ed017e0edc0128023112a2b34440872915a50ede44288950e261c3c3828889114a22b439883b711022b1c1be8ad4876f0094011802105b22b3c3c9837d076e1cbc3bf82bd06020c1c1a181cd15b11cc638988890046008407e87650e621ed45738b148f0b123c58140cf911a02fc067878509be0c2458986d1110a1ae418788808f0b29c4568887310d6007c18a832106562214440887d158e297c0f281e114061324263846d02b601ea067c88d09be033a39ac69d0959033e05f80ed111a033c01280230d9a225435c878311021ca63f287350f320b62067c88d09be2b44551878502860df444680bf10e200044348383070a221406782bd158e1d7c18388810e521d4453a80670e72112c554885b15e2227455788948f0b1e14568c8890e262252559c6dd0d692ab615582d48f0b22343c28a7189b622523c2caa3111a03b405f88950e1e22945688783804e008c58240ed89a603b2399c12b06d503b60768b0081eb1cdc3c240f38c1e)) (q (ReplayFast.packedGroup 6 0x26e265fc3f50b3132f62b18594953b1e7c42f82eb0dda02fc54e4cbb81561d043a2871f0e7e073c0228210997312144d24cb781b62bfe2708afe996b07bc20d8ca0996701fc041821498eb0984134820c819b0bac6158c7501991b46443887b09d61b42658c625131932be4e28621138532b62a8899e995713ac3664ca989be10d2653c4870aba1d62119c57104663012652c485096d328e242875899430054008803e993f15842ca4c9d8c761d3a64dc46917a9326612a81c2992f18f42db4c95936e18944dd44a385aa1a64251858a9927121c244871e9923245446e874e991f036c2634c8d83a6073c5074a85950a1b0a645c3270d8932262cc859304ae070a643c28f0775321606d8300990707545ac4c8188d6111a63fc023004a0b5239cc739107931f639b886698f7155c31787bb10be1ba263cc5610b6d1b46368833f068a24ba485c90b002a004400987f698ef0fe400487c698eb1d7c3a84c73880e00243e54c7198e20cb4191894298e3251c193895c98df31bc18d832712b531be4a183111289118e231846d086531b662c83ef099131ae11e8c0698d320e44258813108620d44f88ab9166d319e4be860112f131960aa812c98c701b4034852c98c327242e9895898bf09e413e819a98bb07b42e04c5b847a30bc2f84c59808200f42644c5788da10725acc55716b131564eb86011391314e30f85dc98a32f5c300858697cf15442c348db91b6274c30089c4974b00b45f34b1380ea14ba545c02d00560b72544c2b90d6928f6039806f0a5d23be0ac80e491d715ac2db48e7947a26e2471c5d10baa271a46fc8df128a0c5449448df86560c4c49648db8bfe18144e148d7926603144ba48d3888e17e2467c0df0601232e12485f0918f18144b248c3808200fc2e048b5831a22d245fc5d50d8522ee16e8255038922de0d482d0916b092c0e1479d8f3a0eea449c1a714a521be2e38a8a90d715ac589485d8b922a22429c6e117490076453801c909b223c426484b9116212a421c887108520ee44b883a907322ac41c4837915e20da41ac8a3106920ce4418832906321ec4184823913e208a409c89b10251fee43f87fa8fef224c3fb407b90ee01ea3f8c8770fe11f5643a87d4807700a401d403190da00c23d7c01f0f5d012e014804a808b01fc022404780fe011a022c0330089011e019804680f721bc03d4015802a01ea009c01300f50046008807a803b239c00e484d919e0072425c8cb0039210e463801c9077235c00e483991d6007241bc8ef003920d6471801c9067230c00e483191760072411c8df0039204e46d801c8ff722fc00e47f791a600723f8c8b700391f5645a801c80e301c400e406f80de0072020c041003900fe01f801c807700ec00e4031806200723d7c86b003901ce039801c807b00f400e404f8f5e013a004c7af0011019e3fb80668fa71fdc3e9474790461d1a395c8230e551c9e41d87268f9f20ec409477190761dc23afc83b0ebd1cfe41d873e8f8321343e74789909a1e223c3c84b0f0d1dd642587748ebb212c3ae475990861d623ddc85310650f8642983e08eab21743aa474b90ba1d2a04bc7bb012d11763fd845c8ea71fec3a947bf8ff61fc234fc8390d3d1ef641b869e8eb320d434f475590621a7a22ec7d508b90f863df83e08ea71f041f0474b8f7a0f8204bc759012d019e3aa80668e8f1d4c033404f8e96013a3a2c745009d1cae3a3804e80131cac00447278e4e0022525c5710dbe292a603c6df180d2c4e00a8b1293e727cc4de4bc3892e2f0a5d2c49717492fbe2a78bee95eb155c57a4c4f86b204c2601c5c318052fd60208bf497fb0afc5fe4c2586b230922cec6b70b392fae19e8bea972b171c5ca4c4d8d722dba581c70b16052c7e2b68b1e964b15b4592475786221d5a526c0411499033601a80cc949315a4524429381060a4a0b2c08102c9058e0408162836300940d841ad804a06b20d9c025036506be01281ae819700d406541dd806e07720edc03703b5101601c8404880f00e420343f9804e0fe223bc08508ed312e2b68a00808b008402240478042011a057c023015d0d96356836494eb1b5c53a441d80821072519c6db146512060468480817300ac05c40bb805602ea152c08b05490a8e04582a282eb02240ba417b811205ea025c03b009505de04481769483010452040e3807a038a072c03d01c9039e01e80e683ef00fc0fb41f3807e07ca074c03d01d102f601580bc854f022c15341cb805a072a0bcc08902f107e601f81f883eb00fc0fa43fd805e0ff20e4c02d0391071601681c4838f00b40e341c3805a070a04dc02b01352fa63708be8965b00bc5964c498d4a1312623c4d516f1311615e8c009887106c2e04c41888617ba61fc85110bd30f622185690ca217ba61dc5f90bde08d430d482d809210ca40dc82d103530e620984d9085530de59a86c4986b012408b4c338d422b02618c2d10f2b210c3ca481790a6205a617c61100b51d363a68066985b145437e4c2b84d609a41744c2990a220fa3a4c04f0fee1d22392c5ff0dc51c8e391800885230a4402787250f1d1f1641d87c48f8721343e1413189d61b5204dc09b026202ea613c0490219309602484eb0229308e024843498432dc460fc72110bd21464298851142930760eb855b0b55306e2fd85978b2e1a8c2ce4c198c5e) (q (ReplayFast.packedGroup 6 0x1b1441c4dab974a226a0e8c1d114190bee007800d0016295c41c82b710660bec1888da0979736c42cd42fb801a002c00782b710660bec5e5883f160e0aa435386b1174a226c6d58dc7805200b46e34bcb801e00340058a57107200bc0148bcb1b1f1b1426788971b1b11fc21a4bcb801e00340058a57107200a401683271b912dae2e981a916d61b0a43bc51b00f50bee006800b001e0adc419888b14ae20e419182a905f614de69b883085f70034005800f056e20cc4458dcd115e21dc52b883906461ab402a802b00522f2c17d884d09ba14dc0868d8d1b1e05e229bc6ad097e03646e186f885f72f2c445800f001a002c52b88390d5a0aa402a802b00521b1441e8849143a280c39b8537021a02fc69985010dfa0df417d82eb110d14de356815f077a0df437e85371b192f2e445800f001a002c52b88390d5a01540158029022e044c0a580bf02f22f2c44780e90d8a0bec41e86fd1406373e2808d3297971ab41548c2d1b520df45e5888690ef003c006800b14ae20e43568877005e00ac01484cf09ae134443d884d112e11fc08b8c2d0a2a10b40b58a410df13736007800d0016295c41c8323055234dc43d8da1001e00340058a5710720aa4015802907062f2c26786c5107a212450e873705d60ef405f8dcb82be04325e5c02b0052045c089815f017e2f2a6e4c87f1b8f0a841154dc59a66223a6e1c64d0c9601ea52bca571b21370627c87f69b7f16e413782a29b7b154c2aa871e9b77015c014802d044e08ac13782a69b7335a43fd4dad8c4a302a6d4c02b005233526cccdad0039295e6cc86a7001e00340058a5706121b4c2718da91061295e35386b1174a226c6cc82a9005e00a4007800d0016137c21886d307fe104c411854f1b7202b443d8359068a1fec44381a90b8e075452b82d09b73153c007800d001636e43fd81a90b8e29646d04db99b321ab4359800f001a002c1ac83430fee225c28584f91a9a1e126d5c8b70ff5366635388971b32226c6d588a71b6f1c3c6d7c4e50d9936ae006800b001e0adc4198daf106202b46d582a91b6b18146d9c2d30f2a360a6d7c8970d4e13a46d786cc9b6317ec3714daf801a002c00782b7106636bc1ab888b06b21fec1a28887112e36ac35386b10e0a1c3c457801d174a0e0c44d86051b4d36be44b84e9001600ac0148117022605ac15e80e89b57364418488970d4e36ac43d84e90da536b660488229b57002c006800f1b530c3c6d04b73890a134c0568b7316f1369e0d485d1051e35843da83ba88c300bc014843108c210d26d2c843056a220a6d1c3990e0e1bf26d0c2bd1085367e5f1807a9b3b181400e4d9b87ee288a6ccc6a70d622e926cbc5fb0c0a166c44d4d958eaa213a6c9c02b005205a406b810c9b230adc4414d8f829a1bf26c6c14f02f131ce5018755097212dc15782ad07b2115c6394d8b8c26016a6c4c0590c31361e2008403141d36161b582551af1342e24284d31a15360e42a86e29b03183c3464d7f88fe10ca6bec3e3083935ee23f854a9af304cc1bd4d77835225626bac24d06d535ce155886e9ae319cc53f86c29adf098c0c2822e9adb1aec0df85949ad70a3c2ea867a9ad30c7c0d48d60978b0e0c1558bc50dc5359e5ff8d658ffe209a6b1c2eb1a8a0e043a64d6190021e542c48d5f8d360b426aec90f0026004441d4d5b8d4a1a8427c4d598aaa0ab43ac4a218346288264bc569192d355e30586e29a9f155415687ba981318142a785c30c4a30242d48721101130263028c091a9d355619c82fe9aa700e46a94d4f8c4a30fc374845700721bac6a781470b8618146918a190ce5354e3a18d489aa3282c2c34d4f8c4a170c302826704be300c40386749a9b05440714d4b8ad615b441a4d4988ae351e0a38a0c9a8b0bac13382ec9a8707a41a18226814f029c15782d299b31c4466c4d41809210c2512c557144934fe2e986c29a7b004c00a803c9a7705cc08b4d398c7a16e269bc4d7015a2ce469aca3905a534ce2688ca49a63173c4a74183830606ba697c0ad01f134b605587269a5718143394a7994f2084a694c4ad15261ef2598c3211661349e6938a0c975717445d547298e52141a693ccc70ea92eae0d48baa9a4b145c2898ca09a470214041867a9a4318b43754d1f996606a44884d1d811202342a54d1b82e613745c44d19807200d425c4d178c421baa68ac73b0089344e2ab87ba9a23158458c4d0f98fa1bb2686c327063e264a685c0ad0959284e26c8a1299cf0afc6734d098c121b8a683c2470dc5341630186e29a0713846474d018ab6073c2d5473f8e7e1d1267fc25f042533f63ca82d299f713ac60a448b891612d2145c28b0c1219d267cc7ed097533de305874299eb121425a4cf389be284a230c461090133a667484f499e3183c2c94cef892e0b0435a4ced93aa15444e34ceb8ae21ad2674c15509f9339e0f582fe99cb211440685ae9127182c4494ce391f6004400a8013106533860a1813f01f5337e2a785c70b15337600987fa99b7004c41c47578eae2212505ca0b0dc5336635b8a7299af18bc4e740cf8046008406780f899ab036c0894cd3833e288a668c6b70b29333e24784e3191d2b7e2818ade999b116425a4a698a0629a45784ccb92d618944b34cc992d218844b54cc78aaa154c3914cc58ac2158c4db8cc38c5e26e2660c9bb0c42) (ReplayFast.packedGroup 6 0xe5445583a308c321ec1ab84eb1bd6118429bc7110da90e8e443800d0016003c1ca88ab06da20cc1d188af0d02227c5a88bcb0bf6181430088a7106a1b7c31e85690a6e17c25e5c2ab061e02b46d94b51815a0c3c155800f001a002c1aa8dc71b6a0072340cc09114e1a0443f83551b8d1a062a780ad061e0aac0d485c705aa1e445a88754872b0e546eb4537847618f40f985b8872b221c1d188af005e00a4007800d001600b418885370ff6363c44d8bcb0d461a843528dfb0baa17342cb88a7113e17ec1ca8681086a133c61b4395805a00bc2cb860f07460bcc02a800f001a002c2db85b91a2210440f9826f089201d41ca8275181e14bc1b584f5025937ee443800f001a002c29b87fb1b1e226c017802d0b2e0c446fcc6c31bd320fc55b8db08c6b18d43a64dcd88a211da5e5c311005e00b439d86c3107e2adc6e6889f0ac22f2a6e6c3110e761b0c422880d107e2adc017800f001a002c01681d516b220d42b18bca8e7700bc01685cd1bd1011639d80ad0089363e0d485d317e70c441558bf30d850e2e1c582eb028a1bb229bc887074614dc4574c1b9ba6378a29bc00f001a002c6c7801d112e14dc6fb8831062200bc014800f001a002c0168435086211d41ff8dcd109a104c4118c090c4a172444d8c1b1ae137362428dcd09aa37d26fbc3531a7537d63628df396f612e26e6c0bf018a373443d453786220aac007800d0016139c29b4d8f86220aac014800f001a002c01682a11b8e08941a981cd1062363c41e8a1d05da03146f8c84d1bdf225c6f6c02f005211fc26c84349b1f00bc0148d8e95271ef434f87bb15261e6c41f84ad05aa160c3634deb86ae34ea550caa105a534ee01580291a750e8e1cc83a287b7181461b43c787b610ea1d1cddd07462d7a1e2c02b00520f1c1e2810c94af1b6c38043a394ae1b6c1d14b0d805e00b42e785c9161937a6584889e9bcf149437e4de1825213ec341c5eb06d50e8e1d186830dfa377638688969bb304a427c4a579bb2193432b8de114ad37563618a9f8eaa20f252bc8871bb2193432d827d001e195c03c844911461b6c52b8ddd0c3a226c007800b001a208c00e88871baa2a7c4554ddb89ae20c252bc4831bb6003c006800b090a295a565c1d506362b2c45f4dd980f6192c32a8de11bb1379654588829bc700bc01685969bc3015c017802d0c2e165a6ecc07b08e2376445587071bbf1b6c5d34a9f8b8600a40168a9f10fe0d541134dd980f61954451800f001a002c325801d1136196441181f908d611c430e8dd9110e37546eec2ab1bad37662418dd91bb7003c006800b09ea1fda6ecc00f001a002c36c87f69baf0db44414dd58bfa170c2ab8029005a1d643aa8a9f105220f443f867513fa0a0c1848220953f187c2ab8a9e9b8b02fc06d8dc49b9b00ac014817309ce043a6e4c8491b571cdc1dd4da5851a0eea52bc84d0a3e1fda179c00b001e003415e8887056e20cc52b883906220bca6d0c50f0df9367e32d807a869307941cd830485e70d2441f8ab70dc6003c006800b05e6007435386b11b2f00bc0168d968693003c006800b05e6007452b88390d4e1ac44fa8daa85e70d244248737107a2874541883f160e2adc17988970e2a222c6d08d9f115e003c006800b055221d4436801f056e0af441988870dc60e0c17582e905a20ef43758ae5027a09a4123874e86930bcc44b871511163684007800d0016295c41c86c508fe0d226d0c00f001a002c52b883906460c5c6d24c2b871230ac3754d9f85e61fa63848896868f08ec2f842f58a1e1fda179c2f5115e0bcc35686fb0df2056c17d85231b3d0bee005800d001e1fda17ac00f001a002c6d0800f0016003417986b105f60d1c44587e9107a287417a85b91046212439b8309055200a4016838305d2075443f82251b230a0c1dd42f586120aa40e682f5110e2e961c182e88fd30bcc17d8309001e00340058a5710721a9c35886c31b922e9444d85c509a2227c58c884c85e70bec18482f31b920d242bcc47f112d0bce1a3888b05e622bc30e883d15060af43f4888685e7187417d8309001e00340058a5710721ab415486b30d4e1ac443a886d005e007c01686450c9a192c31f882300f6228c2ab813b0af2166c44d85c50d86211441e880d143a16ac2d483ff0d061bf41be82f302ae221c2668c1d03b20bac44780c71b0d1a0e007800d001614943fb45798c7e228c007800b001a1914411855714ae20e430e86a70d6200a401685fb0d021a0c5d2889b0b8a0d24363883f108a1ffc4068a530b56073411287fb035236421a4c02f0052133c21a43479b9a0bec184800f001a002c52b883905521a9c358802f005a1b1441f883d151e2adc5838dd50b36226c1a4834710fd0d2644d800f001a002c52b883906121b1441e883f160e2a3c1548dd70eaa30dc2aa855306120aa443a886d003e182c2bd85790e820b44256871f110602a41a4887a9baf003c006800b14ae20e42e986c5107e1ffc5a8c69910ea21b400f849f0b0e162c30581a116a13756007800d0016295c41c83091ba717ec61b4347861221d4436800f001a007c005834706a620cc4188d57015a1d0416a81a319261d542be84ac9ba312ac16a4dcd801e00340058a57107200bc0158029099e135c268887b109a225c23f842d02e6043c26185489b93003c006800b14ae)))) (q (q (ReplayFast.packedGroup 6 0x20e46f7888f09a2306c007800d0016166c35b88390d7620cc19183271096378c43f4e13867a37da3c2c0db09ba1e126f8c4d10d89336613d81f4961b02b407b4177900e19ea081c10301ca136c0bb459b961a166c4558df1072a015c02a8cd906f537e613e81f498170a3c6054df1872a0bcc015802d06720b72586c057005e00b42cb85990ac6185a3f4c7071b751cee3718681956e1eca2cdc02f005a1fa444f85610b3617ec007800d00161a043fd88b70e76379250cc1cd060d1fa6007800d00161a043fd88b70e7600bc0168b0d11161fa400e828f0d862114424882b101a1cdc6f885fb0b3615342b188a30c3e19ec2d485ab089a074c43a886d07860eec09f8a189be3003c006800b0d021fec39d88b70d86212439b884510562c3444587e9003a0a3c1ca82df10ea21b433a83c3077618943138629027e1d1c3d583908fd3003c006800b0d021fec45b873b005e00b43f48df90b35379659a86c28fd3003c006800b0fd213446f847e98ac6228c2a68b0d1116167c007800d00161a043fd88b70e7621d4436801f0d92211441e880d15061fa4457862f0dd61ba45b08387070a115c3a68c370c061d023f4cde50fd21aa41ca82f3001a1bec37e8dc30c9a0564703c1f5060d37961d483949b2f0e5417982ff060e036c1af4b0d801e003400586810ff622dc017802d161a374c2cb4b0d961a13444474b0d899e0e5426b887b067a36a245bc2f306120c9c6f24681872a003c006800b116e212c19d8d971bc6007458686c1108a20ac3404df781b62b5a6f1c3950676371a340c00f001600343408823005e00a401685970b3208ac2fd85630506228c30f86749b2f0e5419d800f001a002c2678c471b52376a623c4cf001e0034005888f107613546fb887a916f0034005800f116e20cc1ca83231836311c1a08dda988f0034005800f116e20cc1918c1b099e00bc014802d188e378c115868b0869311e006800b001e22dc419868110460c8c00e8d9715172cd44fe48b7872a0bcc015802d066a0b723efc2670fbd221e0c38e068fbf09741dd4681805e00b45844395801e00340058e13107222dc44387df099e2a2c3408883072a222c014802d0d8a20f44248a1d0e6e0eec1418e1d111e311c70d822b039a0d3470a4c47872a222c54588b7001e00340058e1310721f7c26786c510921cdc1de8e1d111e20f41dd8e17048a280c3fd8285188e21ec2738896988f1214443800f001a002c70988390fbe133c1ca888b10ea21b400f80c502c2311c25c84570e9d38763ef84d9112d0ace15984890f75386e014802d0449385e007800d0016384c41c87df099e2a2c61b4c698122288a45bcc69114e0e544458887070622bc36d88b7112d31a6007800d0016384c1ca888b110e1f7c267868111060e0c457837d1c2e1a9435d8c6905eb0bd444b4e17801e00340058e1310721f7c2678a8b1b2e30da6f0c6db05e6195432b8de100f5365e007800d0016365a709c7df1c1b139444b47df912e002c006800f0d02220c3ef86b91c2620e23efc00b001a003c340888305e600ac01682dd1c2e00743ef8d970dc51f7e1ca888b110e1f7c457838315161a04441885510b2210439b8e0d077622ac147834f10fd385e7098a5d1155384e443839511161f7c4578383151621d4436801f1c1a20fc41e8849156e2a0c39b8e0b8dc61bac57286ed077a0eec1308141048a1d3a3efc00b001a003c340888315160e5402a86db112e382c3fb850f0fbe20e470688490e6e386c70988a7116f1c2445b4e138016003400786811106225c70587f7151601541ca850f0fbe20e470688490e6e386c3718e170c0a1aec44d47df8db61c143ef8e129c37003c34088830dc617ec28786db15160e54445802f005a386c1de889b02be1aec2cd85430d5e158c27a845f0891386e545839511161b8c1de860502be229c38485449c2b20c406282ee9c17225c545885510b2210439b8e0d115638547054e1989e217d217ac6db001e003400582f50e02195432b87f71bb201ea70bc00f001a002c70b8d978bfe18146cb88350ac6226a70bc00f001a002c70a883915162cd470642f5801e003400582f49c2b221c1ca888b070622bc36d8705116d21de28c88769c27151437e814d02e938462698b7895171a0444183951116221c1798309062e2a2c35c88aa9c1f21d4436801f0b5a16ac22c874e9c1b0bcc015802d0d02220c70782dd072a222c007800d00161b0c706887f069a2e144184e0f8d761b0c44d85cf112e31944534e0d8ba61cec44d4e0b8d02220c1ca888b05e600ac007800d001600b435c82dd069e1fec1dd828f14ba229a704c1a505a1381e0bf82d084870b4412183ba9c0b079c2df40978156025a701c23b06d5380622b85a89b3f19646cf4dff84ea17c26fec23b0bf137ee13f83b2916f0bcc02a800b06fa1bf437d85190a36143c45b4deb84760eac1b54b5387060aac185886110ce1e543d0873705a22d4c1744db585560c2c1c080c905d5334e0d28cd29b1f1c2437c4aef95de1b126c6c1630779319601780291b192f2e3768ae50e512d4602b805506f522de632807b04f20daa340c39500ae0154163837a874737b44534395872a22ac1d1889b112e1c4c35b8dae87470034005800f072a22ac1b68833110e0aac1d188050f361a043fd830d116d1a065a884608747) (ReplayFast.packedGroup 6 0x21d4436801f015a011465d8245042936e6080889b035221d4436801f05aa38240568cba9b27040444d854f072a003c006800b039a07942d58c030c3a187c45788350dae1c0428081591b8a01ec29388ee90ef225c006800b001e0f14419888b0202226c43b88af1b261c3c00e8dbb1a9217443fd4d93912e139436a4d498202226c007800d001630243028a15113e215417a8db890ef1c141ca82f307521b6c5af82ff0dfa09f443b46d191de1bf2230c3870e9d0efe083810111360e5417986c916b6174c44f8c0110fd0886080889b0e0e30244574107820e21543f68841044222ac1df86d11bc611826a1cd4307290efe006800b001e0c2408388551082088445583c510660e5440587ed0202226c1798831064a0c8443f884b05ea371c1df8823003a22bc60181cd07260bfa6a1c4e31b511186006800b001e0c241e28833072a0154015802911160c7c43f8dc908c11b46184839505e60c0405f80db1a92223a230c029005a089a1dfc39506120e7c006800b001e0f144198831064a350c43f4107801a002c0078309020e22ac1e28833072a0bcc1df88af08c2212c1cf870706021b44418832510fe30cc6e581590df91b461ca830905e60034007800b08c2212c1cf82ff0e0e0b7c0758d931b96367c37d86a10da1367e0068d9f1bf1372e1ca830905e60034007800b08c2212c1cf82ff0e0e30cc0f286fd0df611c403d4461801a002c0078309078a20cc18f832110fe21ec3f48c4e877f0034005800f0612041c45583c510660e5402a802b005200b41df846111160c7c190887f10f6089c6e4c2fd021a044c0a684e902f111866f183bf801a002c0078309020e22ac1e28833077e11843fd43bf872a041c455830905e60bfc18081011136003c006800b1802079441183bf1b83302400e43bf801a002c0078309078a20cc080889b072a371c4458321077e21ec35186a101ae01ec37185fb0c0220d43fb84430c8217ba6a4c485005e00a425c889707fe13942184d4385e60c241ca8301017e350c44787e9194a1b3c28086a10df91fa638187e89a870e5418482f305fe0794180800d0016003c1e2883301b60384418807b0642149c425870718661bf2230c31f064a118442543c585e600ac01686b905b90efe367870f112d0bd61ca8029005a350a083c10704430c24080889b072a00a40168b5b113e0f140808b551135041e44b883d14060c24007800d0016088445382f510460efc083884a877f040444d85c5114e0c24196832f10fe0efc43d48b781b6137426443bf8202226c2a788490e6e2114406839505e600bc014802d0456089c1418299039a16b41ff83bf0602035c03d847d085d0efe1ca802b00520df417e8dcb077d0bd61848395005200b417a888b065a0f1643f81e9044d0bd6184839505ea0e6c1ce807b0c8e0f146e3887e878b0e541cd839d00f60c2445b83310d4621ec6a482fd07890bd61ca830905e6003c006800b1b910886184839505e6003c006800b0cd20bd444f82211b82372660087fb064e375a6e0c6691bc608826a4c39505e60c0c2e080bf07fe106c447859b890a12e2110c309072a0bcc02b8029005a222c196887f03d230046f7822085eb040444d8309072a0bcc015800f001a002c016859b11160c8c44182dd0d4a2cdc6048835115e0ea417a459b8612003c006800b020f041c41883291bad0406007800d0016166c35d86b7106620e4080830906460ca4425887b1a37225c083c4e71a750406007800d0016166c35b8839072a00a408084d709a221ec44b884d1a3637044454101801e003400587f7001a002c007859b0d461a8435286b710720404362883f156e041c60dc443186e17ec42ec4f508e217ba083c00f001a002c60d801d0e4a228a080c59b001e003400586b71072306c00e86c5107e2adc08388af1a1220f45418845101a04040e6839510ea21b400f87431b9201ec12d81f110461724312885d0b5e35243744dc98016003c006859b0fee225c35286a10a2237626e0c59b0d76015c02a8d97876a0dea0b2c6550a461c02083c00b001a003c44b87f70a1e3782080cdc9001e0034005859b0d6e20e460d839505e60c1c17f80bf061238540b2888f09a237c441e8a03194a14046e0889701ca0cf408381010e2e15120b2c00b001a003c2cd8e15115e37241ca82f305fe0c2418380bf0d6e20e460d801d0d7620cc2ba8875003e036c41880ad09ae1b1441f883d108e2adc5838a830ece342407b87450e861dc43b58e1702ca0ed469b8d971c370b6415681fb035d385e09f81410dd93856007800d001638543fb851f1bc3166c6e486a10e021a9400784f508d637842244e15801e0034005859b0d6e20e460d801d1b920e5417982ff0612385441189fd107a280c422882b060e02fc350802f0052223c24284d11bea32941ff85010e0218746e080e5067a041c1a0888b085a1fec23a8d6a9b83003c006800b0b361a9435081511b8138562cd8dc9072a0bcc17f8309060e02fc007800d00161adc41c86a31c2a223c24284d11bea0ffc2de4e158b3637241798395060e1a8435180e11b3e170426187009b930df4007800d0016166c35b88391836007435d88331bc6222c1918e150ff60a3c6e488be9c2b015c6f78395005200b46dd82f7044937be13882a69bc70e4c1ca4c1b8b36003c006800b0d6e)) (q (ReplayFast.packedGroup 6 0x36fc2bc869080ab174c364401f80aa007a077c15101c9015602b8055058e365a00fc00b001e0034080889b072a011444f802d020e21b400f884b067e0cec41c87fb0ba606a4364883f108a20f43ff8ab7160e2b1416c82d10d361a742c4858b166e181441a88a70ad218f458c85b9111e073463980ef0421068601780290826137c218407b83560b62022c07b072a00b4022833516a1030605f8306808b225c007800d00161fdc080889b001e003400587fb0b8e153c0168107072a03041a28337107220cc5ad8b6b03520112060c2f3111e1214080889b001e003400587fb0b8e01ec445854f005a041c1ca883105f60ce441c8b5b108a20f4562880d140629ac06081ff0b56069c06183a307b606842ed820c8747187431d8629115e229c36c850f1b1d069e080889b020e01ec445800f001a002c3fd85c7005a0e5417d833910722d6c4228ac5106207fc0d382f3111e153c40685ab0c3a20f450188490e6e329428083a31c1e18ec31488af114e1b646c741a78512069c10645db90ea21b400f8289050a1d3a1d1c161028e0ef20ffc0c105e6223c24281011136003c006800b0ff6171c2a78b5b108a203441e8a0314d6212439b88470ece2b1441f8a8f0ffe01ec445810703a6073c1ed8ca503fe05840a3820581f608141e041ff83a6073c080889b0b8e21d4436801f141a361c05483a303fe33dc52943db90ea21b400f86d081830bcc44784850202226c007800d00161fec2e3854f16b62114406883d140629ac41f87ff108e041c43a886d003e12e45f785a9018603040e98c8d141a0fdc3a987c10b0e176c21e43a38202226c24284ad07ee171c2a7887510da007c07c80c3018232341088213034e0a1470742fb80f600b41af84e5020e01ec445800f001a002c3fd8833106202b41df88270202226c2e38c65003a0a3c6e5802f005210d2179c10111360bcc457889718120e8a022c83f108a1ffc5838ac519be0efc1fb804507b636e2179c2fb0dc20e54007800d00161fec2cf83a90a3e0bcc37e87010c3a370c00e889700f6222c080889b001e0034005870510722d6c302884510562ffa1dfc101113606a4537407b801e0034005807b0fed0bce1ca82f3001a01d40708e0680f7003c006800b005a0e5419f8839066620cc080889b06761fec2a7810716d6180403d86df10690d8605682d880f7002c007800d077e21342478107005a0e54199883306761fec080889b067e20e42a78b6b0fd222bc2fd82f31812180445388350726228c03d823b0c860d8470c836a80f70e54005800f001a00b419d8393077e21342cf82f303ea01ec070830686c30e541c9823b0c860a6c140869305f22c1203dc3950016003c006802d066620cc19d87fb0202226c19f883916b620fc08383930a9e2dac422880d0fd222bc1da833d1062211c3b3883d15062adc2cf82f303ea01ec183844b017e0d8470b8b0c91470f3401647e98fd2040444d86d711451fa61ca839f0202226c007800d0016181430088a7106a1c2c31f86fa877f040444d800f001a002c0168395067e20e42a783331066041c19d87fb16d606a45ad8845101a2b142e2833d095e0efc45787f7072a0e7c080889b001e003400586d90fd2149437e870b1b391fa61ca839f001e003400587fb0202226c2a782f301ca0c1c0e68d9f0b56083437d866b0e16229a368c0c30182361a1dfc1011136003c006800b005a0e5419f883916b620f454183b5067a20c419d883f02060efc5018845101a2adc1b080c319490efe080889b001e0034005802d072a0cfc41c8b5b107a2a0c422880d107e2adc19d83b50a0614141b0c1011136003c006800b1072153c3fd85c5072a0b7c43a886d077e0d842d586eb03a61cb21dfc1011aae226a1b0c87510da007c64e41038a062bc2016c361072a0bcc01688af073e0c0417f81031bba1b6c37d86fd02b2367a152c481085d040e179839506c200b4457839f0602002c08188ab0fd2313c55f8c330da1040e007800b001a0bcc1b08395005a22bc1cf8c011046371c00e82ff06020efc422883d101a280c080889b0b8a364a016c361020e003c006800b02060a9441c86c5108a203401642a58202226c007800d00160bd46e38d988207040444d8361072a0bcc02b800f001a002c601801d1812227c6f088ab07262b5c17f81f1054a040c38988969bc3003c006800b0202226c601801d0c0a041c61b4c03801e00340058c030ff5346e6f081f49807346c4228361072a0e4c1df8c031155346e1b08d1b158a0d84083810111360e54179800f001a002c1c98ad705fe073460188390ba60db441981a9041a225c1418ded0e2a03940b683d49807383429b402d8202226c1ca8029001e0034005802d044e371c0f481cd003a300c4114de184fa37fa081c05500161b541ea814b0205375e31786ea90ef0a0c34843db90da007c15782ad0e3d0d8608381011136003c006800b10ee20e41b083db0039372e23a86050cf937260e68bee9b8b11d42174cbb87fe2fba60dc47d0d190d86007800d001621dc41c81011136041c1b08c37114718044514361801e002c00682f3005600b402b805506f60b7435186a10d4a21dc41c8107072a00bc01486c5186e20f42fd8a03112e1fdc23f8ded183610bc44783ff083a121425c863d017e17c41b08300808b040444d83f70352) (q (ReplayFast.packedGroup 6 0x121469b88fb0fe200bc05f8adf124e1c2448f8b8b18ca12d42278d6b11ee2a540e681e9122e17242d74c658806113448b8d6b162e23da5c5c45b19992b7e5018a8315bd1fc648388f31a6e23ec1da848509a61b1441f87bb0d7e1fc44938b8b0e2d318e24b812b18b71b8427c4c59916601f41c2838714192e2e48388f309a61b1441e8a83108a203441f8a8f090a014c459808d011601f44398c371ba61a4430e86eb020e0e143a88a0d0e86182c301891312361aec6b680f30b2623dc48b83f50b9a34042ac84ad01521c9a3f8c90700d201ac036890b0e12247c4798d3711f6121426986c5107e1eec41e8a1d17161fc448d8bbb8bfe30da3f8c50f0db21c0415a80530c9e245c2a78913177e125c24a87f1047a0dac2798dd30bed2e2e1be83a9145a23fa5b6c3850c761baa59fc6c50d822cfc2e48916947728ec4854907920e0234044806b00d201b4485850b16bb13642a14b4b889e116c3394b33870628b2582c44509e92bae14783c29477023404485430a162c14483473585ba02641df441d865234dc056873487df0fbc20e472f848a0eea349c6c11476162a2c7c16107791626300858880a7163c044808d1716163c35786a900d601a403680530ac6159422484f5121517b608480bc80a7014c2b785710fe2163c035806900da242c35786a91461014e02989130a9a246c3978b6c80a7244c5ae8923011a022c04385cf0b8a247c48b80530d2216cc62c842e8b1f2d74491854d00d201b45be8c5b099e163c48985ed0ad2014c48d872f0c022bac59985350a5e31645a545ed96ba248c5be892718b6133c2c789130a021ac435786a9011a022c48b8c0916b6247c41f883d156e2a0c37486ed0c3a18bc1be891b0ae215bc3f88db10d2614d42f68c628b1f2d7449189270a020234045806b00da15842b18bbb122e199c374886110821b042e4891f0b1e1a425ddc5610ac62eea62dc90f16ba248c582890700d601a4036850b1215163e04680870aca163c2178435097a315a029c0530ad2158430c4b7d80d601a40368c2f121d2d765ae8b7c9867215c59b4b7d98662df462cc3e907f917b609585ed09f930ce2b1856118660234045808700d601b462c891f0e06199c348858f086931662b1891b1866023404485ff121e150c38285011842249a623c12b09f930ce35186cc985f143c4854c0789a2300e2428df4960b13445824bed822e045404c80e8975b36c43484b05960a245c0468089010e10cc21a83ff07ea12145f687eb0f7e2a3c42384ad0d8a02941848b3f17592fb6242808d011212d42808b8b8a86243a5a8c58b0d360b52586c4d10d812c162cf84af011a021c0368abf886635f421a4a0994120ff254bc3430d9d29be2fe85dc94a30c0c66c8300949f1b7c5c54a27944e0b7251ec37306ea016a514c6bb0572159c16e8595144f04e412c805a944315c42f28257144e0f6a461c2c3058a210a457c25f1a4122ae0f385b8914f23fc0098011002a210a451c5650ace210a44fc6eb15ca385c1308a0c913711fc38a854a912f21e44788748911f16e42db840d03de0102159c2b305621c9a410c04f10421832445c57b1abd220e4fa8a3b169920c64798013002a0044418487f85560c2c174487b8d660bfc181815701c921d616e809d077d122e1ec848a8017002c692486d801634f23fbc00b1b151fa60058cb48f83002c65047538016316a368c00b18d501c600580708d93002c51e406f801601ba01ec00b007901ce0058072807f002c01f45db80163162020c00b008116ee00588c28af3002c636453b8016293a1edc00b180d0f160058c2e877f002c5f643a38016294202dc00b00b50e560058a2885f70c346b942f584a20a9a0ffc00b0d6200fc02085c903fd0bce30e85c08443181452942118baa173c3fd81bf1025068600581a083ff16f441141a7889e351a0d0c61d0c4a230c41141078a0a0e1c377410187ee288202bc5690c7a16ea022c47f085d00be25c8457096d00ae19d8393188900a6005803f007a0aa41558bd11085007e0d182ad05a9003e54b84ac801b0384180400b872a003c006800b003e00bc441802906720cdc6ed8838805300bc441801f099e0e540158029001e003400583c51072135c268887b19aa2132017c01f099e00bc184804510f6225c69d888b063e21fc6328dba808b0114269888e808b01144558309099e003c006800b1a8620c4190889710961c4c36a40458612133c1ca802b0052003c006800b06460c9c194884b10fe21ec66a8c46805f007c2678395005e00ac014800f001a002c022883909ae134443d8897109a036c0878057113e104c265853b0859015e080889b001e003400580451072007c26b887b072a133c268884d1b520d043fd85d303521b0c41f87ff077e12a466f4045803e133c1ca800f001a002c44b804510fe0bd41a1882318ca00746dd82210da9011600f84cf008a1b54080889b001e003400587130e0a1c3c44588af003a17446a440458202226c0d4801f072a003c006800b068a20c426980ad109a06844118a71094a337a016c6df0ad2194c1a3401f872a00b400f887b066e0cf45a8401f801600340078107005a0e5400f8883067220e4080889b066a1fec2e986c9107e2adc59b88350dc6011444f8569072a00b400f8883066a0ccc080889b00ae17ec30288a70c7a) (ReplayFast.packedGroup 6 0x444364d978a9e365a6ccc54f1799365e2d485c70b8625526c9c6a50d4213d222fc4f508be12026c7cb2d09e9362e09b817894f7079417f417b82f205ec09a8a7a9b0f014435386a304760f6a6bec13906f535ce1a1836b032607d26a6c3af1a99358e2938d558caa1be26a6c6570df52a862078c48945b2a845164d4b87fa10c26a4c7050d4230b402886a50d42136c28a84c70df231246a3c15714811b2e02886a70d4a0ec41d7890f0026005400885db10da1b2c1814d43809208aa69ec049045134ee13e87c09a6f038426347c180a21f02628c3291a6d2dce1558b72979f176462848cf861e2f3a110c5c30441197e16088ce8cbb197403c865e85671a6c159441d89ae107269ac31f1b4d04060128100959717345654d258072361a690c32f1a6d2f161858bc496d70c9c5b54b73861e2dca648c89d192129be2a88a6e9a3b0c7c7044b618aae2d822bcc6af0af1299635c8a649127171c4494cf78c9222aa0b2c6dd02c9337e36f8dea834f02140d34cd98d6e32aa62ec56d18b92f8e36d8be2949f15c45274c3d8dba30f21a4c33b0691335635b86cc999b027c6a64cb58ad2352a650c0510026004400a8822993b01440098011002a212a57bcaf718e503be04f80ee98e701440088015002616ea632c159060d2c464ab81e9139d243e0288b108f83004c3e0405180a2243a61fc34519f530be1fa859697930ccc1cf82fe8183030425c4b9786162e5a5d1c2c30d692b1e563867297430b1435a4ac7958e20a247fc2bd11fd2e2e15a80db066e0c0a5bec28907752cfe15a83bf0e6a005c5284b3d89c210d2599c0ad061e0b4a597c38310fd2bbe1ac86d294fb036c5934a3b847a17c2493c48f14f9248e6b48d82923f078417f491b9a6a1b0a48bc3810779244e30282fa90eb1acc43a490787fa10d2481c2ab05d923fe1d482fe91f719142dc48f78c761bac133887291e7104c64b48b3848a0f0a439c54f0b5512de1a280e485630ad46aa408d891e27da044c32d1a7d01b660f86ea80d71c6c36640538bfe302a028c05309ce0142034c6ed028612da028c051120601ac034806d1a3a1c4c51d892280a3014c2738051124601ac034806d14750146044805309d20ac4493808d0a86140442d806b00d201b46718051068a0d6447f88f7010f2d4c53640518112021c0288117022a026405d47f1868a1b4a158c053011a02245be820589ce150a078c31705dd022e304828d0ce901f61cf86fc80a701f404680890a8e014c493806b00d201b4617405380fa0234045808900a6247c2a3850101e21ba430e869481e3241c046808900fa151c2808d1d090a23cc26988610fc21fb442084b7096a0ffc272848511e6134c046808712461b140788b2f0959014e483807d090a23cc269808d011208144918b3f107a2a0c50182b100a61ba425a861d0c4a0ffc2db8916856314042a3420580fa139468e40f3987e1bb203ec907090a23cc26980f312461c14389870f124e240c48f82b111fe1eb403e88fa83a3125435a407d87060c540628053116601f44398205156e1b8c2fd86050c12244c3a18d6d11ee0a3c1dd87b50f621e843f68adf05de31ac0e8420587060c5406287630f3e1ecc3f5885f05de0eec5bc84b9005e1bac3ef828d0c4a08123d6c315015a0aac5508b32856303cc49182b10e262e82158c0f312461ae419c84e50da50a1e2728c1481e7241c47984d301e60cbc18e890311fe1c54632891f17461b02079c907090a23cc26980f3050e23fa102c07d116621cc3a08d6305621d243bd87431aa628341778161040a07721c8c62d07121baa143c6c5107a280c062802f09722de450e807d10e630dc14389030e2a2cf448f8d45145a18246a942878d8a212439b883d150601f44398287048a013c3a187f9072214240b0838115dd0e46459807d0706227c1de4287916601f41dd837f07060e041db87f90a1103ce48388f309a61b144248737107a280c242807d10e6319448187f101e6018c0328adf1716249c384891f18b2013c3a487450f8e1eb414383bb05be0e42143c69b09a61b14422880d00a60a3c47b8c370c0a19c41438c7307fe3272143c0530bfe19c448d85a9122e193c59040f3920e23cc26986c518ca240c4248737108e1d9c41e8a03108a20ac242807d10e603cc384891f18b21d0c39e82870186058425b80fb028e2f240234c598c1230da143c6e500a622cc03e87d90fea283423b8509050e12d41ff8c591ad619ec47b85c9193b27e448b4c5984d60eea079c90711e6134c3628c651206212439b883d14062a0c24288b300fa249c63580f318b228343758c8d84c20eea079c6bf120e249c47984d3090a1b1441e8a0318d6319438b89030fe2212439b883f160e014c459808d011601f4035806910e601b43e18743186e374c122860b0c06091c1dd891312360e1407987510d22245c30e8c730b9a23dc6b6836119c531ce34d8845101a20fc5478485116621cc2d485ab0802061c636c3f90e4e024c2564c65907a280c41f8ab7120e121447984d3116601f443987150e1a247c4938adf174631943168c6b141a34243a14c6b8186141425b4c65907a2a0c41f8ab70dd21414684883d1506211441588b300fa21cc02787430fb628346e688af0cf52e8e04580870b9217545d147f1920e23cc26986c5107a280c422880d1056))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea05ec139017939de6a38b3a9ceb056c238827f1ce7004400a88369ce311c40ad827f002539be1ce890f056a0ccc1cd8d9d060539b632986511b3939ae32386491b3939a634a868d04a60a8a733c7710e89399615a83351801398e20c841b00220102730c13702e9213600a80110026213272fc1f10fd21332608c6d918210a9e1148227049e0a9a1dfc2b5066a29ea0e2c56d0ad600f205cc3bf017201640e24e5d8b7207c457b4e5b83e20ebc70a86a90b713966415867c94af0ea452b4e1f8a22387a72bc64305321a4231ac6370c6937ce26884851be62c3272acbe30df6192c6ce4c6983d20c0a3b7c4d716710dde1bc837700b5090e09c805a83fb13e4091805a83bb1f7c1dd82d1048607f40ee876f035d16961c185a50ab231a2705c7b510aa21847054b0b87762c2c1684e53868a0d0c0254051866a0ad4028487b90f6078401f4c6986160aac375886110ce1e543d0873705d20bac12182d3110e31a2728c1b70b312ee63178bb916b108e611c80129c9f196c37d436f86e20dbc02d4e4d8d561abc2f8861b84b2186a40ac551166e180440a4e4b8d5e284a513ca27129e17344e04a278b8a174c4a8405180a2289a514c0511451002e028800a90db014443647f780a21fda3f4c0510fd11d4e02887528da30144368401380a2004a008c0510021005602880148a77014429d4bf580a22fd21edc05107b50f1602883c4949b014452643a380a20e8a025c051009529060288a40872b01441ca4e49852a25b435d89c6953f121454f8df09c8f191c20885be9c8b01443e08011002a004c02085be9c87153c2e28586970f0d045c34e41864627f22c4c5510b1138fe099812c9c7b0d046424e3b8642029a71cc5650ace20e266dc051002a336a71bc6dd0bdd38d637d8d3b060d38ce02881bf0d76289c6b64e3193b60e0c4c84e2f8d360bb2716c97703aa26da552c70f154928f60288a3c9c570144217842b09d6012a714c4c5099a1384071405b80a2016a66ec051002a33726a3c051060616f46a385b89c4f1ac42de88eb1c4b09f40f94e2386aa14da710c01b088208fa70fc05100b6047c27c4e1d81be0c1a70cc1b718bd20ce16282c31065385632d87009c1f119c27a4e0d8bfe25a2704c2350be1381e2e289669bff09c43484df9881e13126f6c62f12d137ae60489649bc70c744ad4de18542303a3b7c7750edd377628c8ddb8c961be26e9c47f0a8130d6028821f009528861ac8c348de705440ab836a852b1ae4379829512d21a943508a209b7303440374a219b72258451084f89b9b0eb437e4dcb983e1ba26e3cc0912d5092612482a2962b079458a42958d72258c35c829512d61bcc6e1c70f08fe13942a04dbf89b61312619c1f10b711bce35c8dbe852b176435c86a30cd21bcc61984711b861974331807504fa16f4209895f052a14ba6e1cc330d72370a619c6f30d4230cc6e387050dfa09fc35c86a50d4236e44b0846b09f2054c6714dc78bb21bcc334865d1b8e11bc20684491b71371e2ec86f30cd2197435185bd04fa198c2358db898671ae44b146f38d6e1ae44b286a10de6259c604896f1b8e30cc37c4dc78de61ae435b896512ce30244b78dc392c61ae46a4829512bd1bce37986b90d462c644af829512c536fe4b1829512c2142c4af4dbb82b61a8c2dc85b708da243a619c70512c51bce35c86a10d4630cc4b787010de616da619c6b90d6e25943108c33148a10dc6dcc6b90d4a1a8427a896098671ae435b8c3312c92886028812b024604a435386a308861114671805b106608e45108c0504aa317a619c81b1865308642f8bbd956e2cda510c051088a048c095805b144201c214ac6b90d422ef414a896f0e0a146428d86fb0756338a14acbbd0d7230844b386b712ca30244b5870f08fe1a5414a8dbb1b72338a6ddc50d12c136e635c86b712ca30844b38c0912d61c3c23f814f09ca152a14ac6b90d6e2594604896b053609c414a868d1b0e1ae435b8d8906f530865de86b90d46308438785b90b6e11b46dc851119c609bc6064db98d722582610c6b9177a25ac610896912c21ae4280850d0a22338c6dc884f15061bb41be8d869b731ae435b8965142a25aa6c9c6a70d4607b40cd4c218d721adc4b286050a0230825dec5010d721adc30e8471177a364c4b786e910be2adc4b0851119c619243298d9f91b61b8a6c9c4710a36196c6714bbd8a021ae435b896512ce364c5de896f0a1e25825dec6b912ce1adc4b2854f0c3a1a843518c0912d61ba438788611002202c2d483ff09ca11fc36a842b08662ef41fa8b2d0b0e2f3c2fd89690d2e190c2fb8249043e0a8a6c9c501090a170c2e3896b128613943878c4f0daa24ac1a1835509a6256c4ae8b790fda21846c98a6d12dd364e238851b0c9a338a5dec485067e0d5c1aa895b1256250c0ea84d316f22ef42d54c4984b20722379c6a30b72104413d83ad0f811b2e185831f12891a0e35b86b90d4e1a9435086a31892131c4d38d8f08be364c23383eb086a1a0c3808157121e1b2c6ce82770de6035402485db0336072c12b8d9f08911bce35086a5098e333427c46838d421a9462484c71b52269c6c983eb08ce1a9c3798db900ea05443418660918f231c4b54db99b3a195c2244da980a21bf46a386f89b4f119c1f584469b3f1a8435187010be2055c13b8d9d80a2) (ReplayFast.packedGroup 6 0x15c416186d09fa3382c230c38508c13f3e31c84030b513f360e682fe9f970e9c1d28cda9f3f15bc2228f9e99bb020404183c098eb004466e425f84a20a8a07bc09501ed083663a86eb04be099c1064fc986ee24027e3c08301020f0a7e2c039006e16b2140c6e10501308661086e89f87020404183c312013f0638a8173160105d670b83bc8293052409781749f7f11fc26c85409f7b35bc2f04f9b83521622522c8171f3629127ddc0df081601027dcc0770a222f627dbc4370bb93ed640d88629e0f3c1c60240d381a600f27d9c5590b513c265a584571052202c5b04d1b9a363ecc0f58f089f5f05147d74fb38326346a7d8c327066224aa67fc1d319fd3ebe0a080fa9f5b1bb43748e310c4a3d827bdcf7b13b93eae2248c469f53048c1bd4f919f223b5a7d3c7a110fd3e962918dda9f47192c37f4e81874e3a0251bc1d519060aac51b8ba485030b0c1b582810252004a7d0ca4f047a066c2218c0504fa19923e9c7d30f193e7e20583f29f3b12540fe4f9b886e13d2508ca1100e50f462a083d10a85336e0088cda9f331acc1b548c3857a230a7cbc643047630127cac4f71f27190c6c34e378886190471b4f91887e01ca7c7c43f00293e3612a837a9f1715942b3803c9f13125400a812909fd3e1e5f58f3c9f0b18044c54f83808200f42654f818a3a148400a4f7f88e2198a7bec50d0a2200527bdc9810706264a4f4c9e9062e0c6c4a34f79931e29b44be485d892a33a442e8f2500293dde3818be29eeb3c5c3748eb910bd3dce09c80a29ebb0b0c7ae4f7193aa2d0c4e34f6f92fa0e0c4c74f6d82520daa7b5cb2d188d3da6161856d1d923d9e0f680129ecb0b0c7b1c07100e601bc7764e319c6225fa7b0c98d070625ea7afc8170bbd2f3e35986af179d2bae4e9898f15d6254a7aec23d06d53d6e4c58601131d2f3e00981df1d912d0e5a18bce9eb3004c0f58ec89eaf04a428881349eab3b4411f4f5390aa202c5124f518e4a27327a7c62112fd3b2676480129d83143c7604f4d8dc2293c0398e371e973c943324f499e6e0392589c07916253d1e038807300de37027a2c1f105fd3d0e31285ae971f250c5c7895a973b1b74792885d1739368636c87051b413d0606b8d9c9e7f123c28584f49e7b1f046ce83049e7717fc33a4f39892e3cca04fc09f00793836706896a9e6f056479b424d849a066a79bc1510269217636e844310b92af601e803f15793cd64b78323132932c665889909e671acc18387c11e5600fa122c67b048a19ca798c99912c62b2449a4efd9dfa268c269893e9e5f18fc37f4f2d98fe2202795c6b31e5307ac1834c5d8d66317c76841ad9cce06b22ddcc7318ba16ea793c09900793c962f782790bed3c8e1888329125937060088ca1002637047394f2183be066a749c2c11d2521b64368edf83ca0bfc18383411dbd3c663538f189e3f25e4604897e846730244c84127823e049c119805a9e3b132435a80df0ae200f2119c23300dd3c6e18082ff007a07ac6ce4f1983e20c1a436c01110da1f041834f179e2e189431089ca9e2f273431789d29e2b14342394f1386c613fa788c6b51e1f0b1416185da995b32b44cd4f0d8a3e3b1452086f89d8b147c7624f0b8dc213dc11a8f09980a17dc783c4430cc93c161b484fe9e0725f42ff897e9e03187c6054eff85720aec2ed4ee5866a3b9277ec4d709a224c246fcc7111be264a77dca3d19c53be64bf895513222d4c4b549139226276a77bc3170d853b862478ee082a7054c037849709f13b3e4e389dd1d9e273a5c6cb8d1bad3bd60088469188f1b8424b8c46811b1b8404641dd910e0772779cec7090a3baa778c4cd098a138c6664eef89a22132776c66318e53326664896e9dd717fc4cf4879856a1cd418140cf819e21e2774c9d70bfe276a773c98f1bae2632772c2b505b937b66f689669dc7260c188896e9dc3147400a80110bb53b7e04f80e49dbb176c3644edb8022007276cc1d5144927ae4f589810616264a4f5c9e513d53b5e2918ed589ea3b4e24a849700e53b4624a849700e13b3e60489d89d9b307c37642fb939225bc4c1895913a2315417d4ecb858609ec764c237033513ee1d583ad002513de13f82770be104d627b86ab09f5003e00786c08177044c08a813501753b1e24289a09c5b38b44a64ec5891e131266bccd713a93b0e4e1862f13813b063848540922725644e489d112de244c4c14ebf8ada1ad275ecbd71386155c4e04acd959a1bb275dc99909a624d275cc8db0e4106860d086250c4232d44114dc19b82204a2fac27b076517ce2fa86a90be51d4e36f87529d6f13444df850b13492c1636e8495160928c624b8a309d6b074c31985aa9d67145c2898e73802639ca758c2971d5f0e6c1ea4b0188fe2c02754c64f1d513ab655b87249d5715a43278b189d531b5c3804ea78ac216e2752c4130b7d3a8e2b6856b10853a862b08af69d3f2eac2fe8d669d3b055415e8e9b86d6093411f4e99929a17544dd4e97858200440f88e1c9d2b00fc1834e93857e01ba748c0db09ba2b8c2658c2d0df20ec45204e8f81b60cf41824e8d83ca0c1a745c1e506093a262068a169d0f035c1824e8588320102741c2bd05fd3a061d280129cff106c5fa83a5074e391273ace711ce939f669d85bc93f315844fc45ed814604e42f64e7b81c20e741834e798272)) (q (ReplayFast.packedGroup 6 0x121403c8077136e225446a890d1312153c7ea8977057a3bd440a8c21137218bc3008b371486215421b8801172a253428083430dc241ac09a809b024605e4510887a902b1b84221864103a2292c039415592c6419c40a8b130a5e05540ac815b0a023f62802c2c51aea35f40514d73857a0c046b983069fb326fc4cc89b5136e12142a78c211d66225446a890d13123f544bb82bd06020c1c1a181f4902b258c4cc892320ce26fc4da89b7090a1b842a7889511aa24344c48fd512ee0af440a89b903a2318c41d823d1d020dac36881291fb1205615e86e10c5e180459b881510aa213c116880115062e54375894d06fa0dac094886c9fab0aac1c1830b206507462b781d09247419c7ea8923137e11a428086a50d461b848399005024613f2839c9b7136a308661089b89fab419c49186a50d463f544df89b7136a1b84352906b937213d4317843714853f5637084431faa4012491d0670d4e1a9437089230a5e2c4c0aa815902b60dac6ba84fd06f604e4051906a92470a5435386a520da41cc6ae83a51f2a356c43689b7136a26244dc894d0c02171c49150738d4a41b414a8d5d1f2a2664242907320eb0aac4bb4f958d4a3e5430881fca0e73af43aa884f20e31b8c837c9b50c0226e217dc99513060c2c15589c913a2256417d886f0bf63e52836c6e11bb141ae8348449003608fa834c445047a01ba833c6e120c73ddc3818fa520c641962928d5ca0c71c0c7bb86fd09f60eb4008801510753f867f0899aa0c308cc4c54cf1837e28a4115822704de07e2537c56319e110ee21d8a6ea0bf0d04745505d86aa1b522d2c5a5174935ee2728d7aa0b72654598894095b31c3c23f8ad8a0b3262c59889368a6f0d5c275853696f325045bc8982a0af1c0c32686faa0ab12841695053864224b2828c5630c1e13da5f8c4eb17e1413e273816b0a894136273847f10593b063a087450e3e1dc405582d305ae0c7c0d74a5388fe139c76046078c0e06ac5294a2d855628b27b2c2c51ec93b862908ee09d3b056c74e4f958d423e527cec6e11f393b662e58ed89cb7196c72d4097855e025a811c6692045353636b8d4c9c3b0b0470e504b8c9e1b5c38286f90a1e15a428c86fb02b6243c2e08c73209309dc6d385f88b4b00dc2d2489f8106227a3cec30b0f3929a62018a68a03f0ccc80f4ff18b863fc251bc31f146d3d963588f649dbf01d476f4dc1802a370272ac6db1ca9393611e8e4c9d3b01d474e46839a921a0a823c5c511ed40462889010a0071b6c8014a119da628427c4c6e11f11054e0ad81529e1b1b647864f39892a3ce27acc2bf1eb13b261618ec89d6b155c75a41fd8dbe07f2822c6dd1c3d389e00d8e26812f122404b4c138d66304a544c6bb15113fd632b8ff4a047167c8114f9f892a3e7a7c8c6d91f213b5e36c8ed69deb3bd46314b698ada2da2758c33b1d6140ee2e286c69d2314547484e198ace38626b1c6d71ac51fa60f887e88ea715c43a94315876a0c527aec50b20753ace36f8f5c93d70b1c4f54c5d8d5e317273ac5151d65388603c8e208def1bdc73a4833856e20ca223c3e5088d350e1a98d428fbf18a43ef85aaa087189c5064e378c1e38da81fc4df098d3eee26f84c71f761312271c4e30da5320e64189b6945306ec5144a2d815a0c3c5164a2189d6288265fc4e9207d2b2605684d30fc21e545648cbf05b11fc627487f0a08306745cb503f86b21b5218ad035062a24aa798cebb1e6132fe0ce8cbea07b0d6467d4a598b8e296281dc48f09b6131c6df86d90e0a36a281cc71309d20d5c36a4dd38e1e374a81bc58505ad40d6185830f125d36566ca8a149fcf26d44db8fe7137d40ce3ac8e0aa0630c840568cfd99fa382a817c2730ccd320e4da89bf12c625344dc89770b8e320a816c96512862ffc4ae4b3f86722cfa815c9d70bfa2ffc6b28a5280a72614029899e8f3b1e7443f50299b3a004405d50278022204a812c9c50c4a2722544c5671511408e78b861f13ad3b6e0098eda9e4f3c9c45d500180224002810c18b007d407e15a8e6f1e35328e65189a29dcb06fc772501d931e0c5c4be501b92ca153c4b3501993a6254c6b5898ea02f0cdc072466180ee01d43305015836e066a809c4dd01c540463fb85e52021310636c86551881404608f8134a01f05bc2a14c538aae314a806c8a71dee3272805c14d02ae04527d2c6d91f49402636c8a3100dd38de2b18e36a00f28f44b65005878a38da801c2bd0752395471a5001802600544094fff8d8220fc55b8b3713693ff620087269ff70ebc37d4ff982e2151a7fbc35307a93fd61d586d100e121762b7844510b93fce06a803c9e0b1b6437a8f049fe32034415862910e6097433a4ae995d2375a7f7c54f14a604042c34a35862e0e0451a4fed84ea064c0fc4feb825601ca7f4c98d0646259a43dc48f10f51cf63a087430e621cf428480471f5d3f9e60489ba90f7125424b887a9fcb08f40cd4fe38ae2066a77fc3231255304e6098efe9fc330244d04fdf86760e4c1824f958d463e52126c2c30499320e155854f03520c3464184a31011357600a8d5c89471ffc58384a30f752e862b98ba09fbb1e1c6b74fdb9ade2d1a55ec33b123e197c55e491f857e247a7ecc64300253f5e09b85469fab048c27f4c218c5e30827e9c6dd02560b145188ac306d6148411d80108da3) (q (ReplayFast.packedGroup 6 0x137c54683590092362c612811701aa39e25e1c4df091e2f0c55084c5098e0d64836840b01aa36742ed829903be34f2813c02909be2a342718e9f1ff93c3e30089688cbf00a468e84df151a197c53b8f0f1ff93e562478f951542131c8368d9c9e1f137c546848f06b201247878f95154241b48144f0f8092147429090291f260a644878d3c94ef137c1a18a771e1e29ec5508f7981c2367232fc02909be2a34271865f1ff93bc62478ef109fd2a76155838306162a7458390550f7533ae1618cea9e1f29dc247903e94ef0d0c53d8ee1068629ec53b4f059ef23d843764e2d891e13142638f05081e38b25f8c4df0d6e2fc45d883fb1e1d3ff644a88d5121a26244bb893512c60e0c15590309ef330647bc44e386b2138a240c48108653fd61a78cf09fb31f041534e9f86861b4a716cccd0f712f0e370848f098e2a845e18e2c94ef147429084bf0f8229da59fc9d1132a27244ed895913ae408c2e18e9f205625bc0ce8b3e9f6f272c4b489d3172a254a7d9c579032e0c1a1f4c43107d2352a770c51d0a42004c7704a7b857a0e9453d4b8d971a2d827b9c95913ae408c74f4b4992b625f44b8897f1d3e251251bc30b169120ce095848f14a2037c05e4823858a0b0c41a8833118600743fd88371096208c2e58a369e0b123c26284c707d63c0666684fe9a3b34747f34ed9874a0e9c6e04d1b847a1b8468d8a4f0be23a0c221827f0cc93aee12b81ca9c5b123c263906d01c502f605e80a29bcf09cc1144dcd874a0e9c3e08302999f048c12cc25906f52b4606d8ad0958709540e54a51857a333c06d8345190a14747408a508cbf1b8415e808d068607442b88d2d0cbe04ac06f83a71586359e48783029a5b00f401f83029a3b1c6c0148cfb89be33525cec5630dc22e7466284fc80530dbc0144cc582461fda635c35719f531061fb82b2985f1b846e64bd39382262c4a789c317a3172c7804ba58752247a403c80713a128fe40a801309f63b5a451c5fb185d21ee2e58c0a82ab159c2b288a3003a20d43fd884b02aa208a408c0590c2d055630f85ff02a9201e4ca89db13ae260c4ac8ee9204605562e58ed9100e2dd2014ca3d133226dc0aa86b70dc200a430e8963102226fc43d89bb1eee1c0c51f8fa520c921ee4c4890d11aa225430e86e1040218a431388e70dc6158c42a884f0f2a1e8443d8977057a0ea467781d10da220ea43dc48505560c2c6da875505a61d442ac855b1a59204630e86b70dc218943178cc5137626e43078e370b2a3e5c2f785f11aba092c094906900b6125c162906d02b23dca279c7c1002a367445388c317a100a6014898887bb1b847bb87031f4a30846f38c9c82f317e47698f04805300a4430885502aa1b840bc89bf0dc608046354179921a235444a86b70dc2041c37486eb020614041be8383070a25dc50682bd14621b8c2fd87430482180c7ce89b910762ec452784f31d6500a64c4896302f200a440587ed090a055440885cb129a0f7420085590b621d640e682ab12ee29dc6b38bd2902300a440587a102aa029c4df8811129a34045d28575187e21ea5d2c94d063e25dc7168ba490f7243446a88950f2a1f847988c7707f20abc3e38d1d009d204640580a707bb26fc48688d5112a1e8424283dd0b4a25da1eec8d5112a1f8424286b70aea30fc43d8f310a9a1d6415682af18ed029e2008fb28053258c0bc81550f2a1adc10086e310ae206c05385cb129a40f449a832115922cc42a685650ace158c0148c471f6e26e2053c201014e302c4a642018bf617fc4dc8563102a310466f8d5c814f40f446a889510161e543f08575126a3cc41908b31014e08041568c76840310041ee85a882f3258c75d817902aa204440587a10f2a121435b889511aa24344df894d0b4a0c7c4bb8c3f126a02b40538ac916620b642b182ad034a08044dc87451ffa2bd2408cebb02f205543d08485112a235448689bf0b4a25dc1a18c1509d60d0c60a84cf11aa22540fd87ed0f2a1f8435b85750d7e24d4798887b0642029c59885650ace0ab42eb883b1022318c38f850109153aee3708c6ba0c626ea0bcc96302f23f643d0848502aa1adc44a88d5121a26fc4a6831f0b4a25dc61f890d11aa225440587ed0f2a121475d893514d202b46358ac905b215340d287430b56074c5064bf18d6e29ba0bcc6e11fea055435b817917e226ea804c12306d505e60aa86b7137624d47bb870306423e945648d5d0d5e05e27ecc96302aa40f47ec45a585560c2c2d28fd49fb33f640aa880b0fda1e543f084850d6e3aec569890d137e24d463583210f5a029c5988ac912ee1a6c15685650ace16a42d58d251076073412d8ef501ba29da7ecc1550dc23f647fac96b1eee1c0c7d28ce31b9b14946e64fd9a07a1e5435b89bb126a1c0c5988a9720e921ee370887a974b0aac5d2487b93ee0d0c43d4d67899e3aec1ac8c14972b359c5ca45738ae633ba0aac15512c5337e1d68ed682ab05544da4815902a0b140958cde9daf04a47598ed6979b0eac27d83ad002a409a0aac155136e26ec3028bcd1b053b5e03a852512464022610c3ab075a32725e6c6051002153c5e682211332235448684850eb20abc0804a2189d62bba491c4451f112056370865704763fd42b784450bf11956221865514963b5a0bcc52520d905564b189991246419c4df8155136a) (ReplayFast.packedGroup 6 0x299c2b88c5f0da10fa62728049197e0d6455f853f17d90936014824d01d213941f483391b82143423c8e610a8512de23c84091f1e3c521f4c02901d20bd46e0850d0886318c1f48f471d66333c52743e980521434582424d82aa03a40148b43049a07dc4898dc71dba12141f483ef9d7a236c78b8d9710c2218c77c875910560aac81643e985ea37042868c6307d20b0c11e857114ce066a1f4c50d160a3d1a126c02909ca2bba0aac0e90dc200a42728e9f02aa01d43f8804b049a0fa42b980e487d301d403c802909ca1b8479c89f707de0fa2126c07500f20af4370823b03a20dac0958d1d19d601c20aac4e50dc21fc40438dc10a1a11e463180e51ae605242a140e980521394074861700961b34126807900ea3d5455f853918c63c7c0aa424d8c2e03a401484b70a7a07dc19c8f290a1a318c126453d8dc2021c29e8a310a1a004229ec0870dc2139465480e51ae63ce40a484ef08f2150a043c511010d12de30b80e900521b842b182f50a7a27dc15e8497190612dc53381230fee3e8230bc0e90052139474f8fe100ea039c5ce80bd8c2e125c162812b0179185e30b8bd38aca159c038461780ea01e430b807103be06dc764461787f6164c5e986169c2312147084f519ea2272a5cec6e104763ff47688b9d0e6601c25cec44517393ff61618e190da13f8601484e51d3e03a429e83391e5214346318fb910223eca7dcc5650ace01ca7d9cbe5104520464088258904728441fd80728a7b0bd479483678a1a208a17ac5110d0503a601486e1187e03a417a853d00f23d540aa8019058a04ac6ba836b08920d9a0aac6e102aa3ee4161823706d6299c09182590b293d5603c86e10ac608ec7aa827d1f663ee4399c2c50e653ee664483fb00e13d5611d856307b60b147aa4fb38586299c7644f558476158c36885f919120f94038453d987e07dc17a853d0a1a318c126882388863312126c155049a16642c988111f1909361fd882300e6299c2ca824d0c2d299e37088b50d9740247c6453d802a004c6718e73194200444538c75193a1b2c00e8383055607543128a6685eb1444341833881d330fc01484e5009232fc1ac82f500ea2fb429e8c6301d202ea17ac2a703f206dc17a822a86cf1b8411b83671eaa13f21e9c70f0a8e0f4c367429f8d2a1a3414f86189f3f03bc1b54f999336262c44c88d9122225942428fd49f2f04a43708c631eae3ee427c90690d5e17c27c2cc671ede0e0c7c24d899b1209627cac6e104623e6427c4f8b80ea01e437082791a760dac11281231f193c6e4d289831e3625ba7c0c2710d293d264d2898312de2dcc4a04f338c1e158c7cb423198c608dc1188f9d00e13ca664e884d1ce6229c41887ad19c53c7e3708c631952039479c4f1b945a2502770c48512e53b767f0899c96670aac5994ed7927224f46048936998b2c1463185631e9a331409a4dc79ec238c41c18dc6896f0af41b58237032635cc25b8e829d2b41844c64dc79812262a6d4c6e1057a07446758a311e8d365e78b86ea9acf3c5c0364d1d8d663c6c799834501dd320e24a8ed3190532a65d182bd13ee15947c58e94990700f47994bd38b32095c2c94bc38cc204a437084f91c9a054a5a1c9831e3e25ea531c2c51761248e564892c8d0719840948c631d6601ba330c07500ee248a19cc1290dc23ee2043c12900ea1b8415e83a71ae60dac63180d71e9241a47dc40298052123c043851f0db2368c34184df1d8a131c1ff840f081636a4381845f0cc236741d588151822318c30e859d05862e8c6c788db0672038c2718a3314c626344e6895113962ffc522882694c7365c4048bbd137128ce46d8bd313890ce626f83391d3e012c65446838052021c28f86d9091e1a0c836870309be3c3437e46838a3e137c341436389fe0d8c608466180ee28cc1d68ed70cc1296623584f494a3259c4b78dc712c90f3636683cd0da517b6162812b0bd920ce45088e112321d3a32fc89911b224443a7459d808200f4266430f861e2e421aac35514c5021e1b780868673036c1a28d6719090bee14c81e50451021e68e80290cbe0ce414a86b90d6e1674419851d0a420bec28080869067167419c86b70d7200a426f865f1a3a3e54641459d86721adc35c86a71a3a00a426f865f091e29440258a591686140477083a510662f0c205843107ea41cc4e8895913ae16744e44e79936e30644dc4bc39a96176c2618f2896871adc35c86a309be123c7dd8aa120da2b0c7ac4a5997863b847ca4339947a0ce22cec5c716850ce619c8d1d0052137c369865f06b6296464184df0dc2123c5f8851d0b3a2e8c2ed85651b170fec6444ba38ace2e8a2cec48f058a04ac06a80a3016214ec7c68c4717aa16725f8c4c7098a03542058f8b1746176a52cc02909be347436983390cbe0d6c370848f17e233ac6c585011cf2176c162812b01aa1ad426480a30a9a0ffc052808713a225644b78983139206a452c4e798dc215bc2228f810c8637f26c5c48f1b1e131c7cf8ff2867300a426f86d30cbe1b8424782bd011a0ce47298d8b1cf20fa45d0840f081601047408fb309862d9273cc2bd09be123c2b285671066176a6c5c2bd0052137c370848f19d607447dd88331db90bee17d8e7297870e947c94087931225dc4a6808712c5197e4df80291a3a137c546865f204e29dc5e185211ffa)))) (q (q (ReplayFast.packedGroup 6 0x21c0cc81f7947a0d6a0cccc630ac21adc78f888f00ea1a0c33140878e36336435b8a9716de318c01485610d6e1b840438bd902523ca41f781e7174613d42de83eb00e1021e6318683160a3ca47fe807080b311ac23385b6805300a402c8f5d0e0a143c6d086d91b460eac1d68197052a1ae435b808707ba3e9453a84fb09e600548008011194202f441a82ab0616039c300886f18e9021e02c81970d721a94014850f1b421b6438286f91b463d742728199075a0eac6ce8011010e02ec05e419988d63c4a0cbc05900521c146d74155862a414a05ec3ad07560df467184f3109a28b44184087875a0eac1be8ce309f6308427980150022328463a81f7003901661b78029010e142c26d8dd3010e00a426d80bd0a162a8435284c703a236740cb8dbf08161adc35c82950d421a8c0aa837d0bea09c402c8e2d049a0d6469e405983fa3c2c02c825882ab2d0c28586a5098e07446ce8c630332167432e8ebd046e09440ef8a33100e2a740aa41d18252356a0cbc6b90d4e1a943518fbb14ee03847408a671eb1021e1b780bd0d6e1ae401480870e1e065c286851103a2139423f86d5157e087c1ad810b1af5087e119821e83a300a40cb850d010e1c3c272847f0daa394c55f4197810e370c01440e78e1e32fa043c0bd0d6e1ae414a8029010e140428685111b82039c0e881fb032e2d0c1f482ab06ce15ca0e8cf7509c5065e1a18a7a81cf1adc288850d1b821ae435386a50d421a8c0cb823b01ce0dac09184f104b20742043c0bd0d6e0a541408ebd010e2d0c15583671972276c6ca89c886cf2d0c75e8edd090a1d646e388611b2d021e140865d010e00a405e86b71db21a9435084f6810f00a405e80870d6e0a0432e86a71ab6318c1b384b689ef383c23c84e50d6e3c54596842a896f0a5435b84e30d721a9435084b689c727444ed89951ee6272225bcf1711b613d421b8a3302aa290c7db4367868621b476f891f096e3d1a140c0bd0d6e1ae40ccc6a70d46356c6318123160a09647c68fa11e8d02ee02483590175065e1d286a71b0e08ec69d8365060e0bfc1a288ee81cf186c07340bd805202f455a8029017a2a9451e8029017a142c370848f09b6131c6df836714a2103c20584f70cba2e8402082c30d6a06640cb86f31b3a09441be83a501c6138c126425185861b84140836b04a23ea227bc0bf0dc2123c6758da91e8e2d0c7e980d5206a0aac1be82eb0f3e2c1c5998ed720b50d9e370848f0a1636fc26d8ba317e2102c7dd8e2d14c601021b2c6e10e6502f61b7802909ca297405e421f843e362434b43399bf63e041d94233989e087c79486430d29074662386e110ba3d32079c5570bbd03a62e58b7481cf1b8427b8f0b208a0eca05eca3d005203a41be81d1017a039c11980f3049b093448940f3805203a40e880e7046602f41be86e11686244c76e848501e60ce41b2806d199632c437182ab10aa1e543d08759172e14f42a781a912a10d962fd84f70a9a3e640aa8605123a23944528fd512d50ce628083b300ee19945e140e7817a0744074837d0a7e3c6a05ec1d101d20df401480bd0672039c6cb886110be3be43d08ab71ea21b8c7818e0d0bfe3bcc45088e1123216944c7433993a2276c4ca898312de25640fbc28f03aa1e72073c56306fa1b840fb84f70bf6184c76686e30a022154427885903fa1e5454187371da21bac1438ecb199632c4184819d01cd07de2b1837d0dc20ecc0fb80770a22198433283650bf6184c70f8cc502a61acc2f4828703361b8c184819d10aa213c42c879515061cdc3758ccb1962039e5cb83bb12fe0a3c4a240bd80520744074823306ce0ce41d980e701790d9e01480e906fa074411986e10ac60d9c27b85fb0fee048c1f784f90a023b347a443ef80ea01e476881b7179d0d9e2b1802901d20df40e882330dc20ecc03b85110cc219941b285fb0c26387c7ab81530d6617a40db828703360c240e68f1b0dc6215442787a115061bac6658cb110fe248c4b943658a223e5a119c4e500920d6480583b300f20fa20e8c0e906fa00a427283a7074a3a7c1b283671b8214340e8824d167d07461d383a51b820af41be86e103a236a422182330d5e125c76982f71e9a08f475d819a86cf00a41b284e51d3e03a41d283a706fa0d9c1f789d113b626544ac8ee9204621ea1f7c04b1b2e0fbc77a86070a1a11e4219854308ce052409a4607802a181a1f7c85f156e21843f08e0d07de11e421a83f50c2e17fc4d08d0b1279185e4cf8d0b12750fbe00a801300220074392883486cf0af4370856303a233bc1f785fb06ce39cc303cca10026327463a801d034221ea1f7c5630b2a3d3445a8f0686cb1fc4014424d91b6359a119cda908861abc7698a4b1a3618742fd806d13a2276c4ca89c912de2e544ac415584662632074c0e902aa09341f78b430c0e244c76b8dc71dba1214079850106ca236c78b8d9710c2218c77c87a11056233c816460781d205541f78b4303f614fc2b9c9d1134a22b449289db132a27244b789410b860c5430284d316662dcc3cb8799145e20ac3b3860716961cf229fcedd16863b5c6e38a2d12d637ac4b343ef849a01d403c815501d200a45a183e91226371c76e848501e614041b283ee81e72d0c6e38fad10c23be43d080f30a7b262c4e0889911b224442d2896486cb318c582836500e2) (ReplayFast.packedGroup 6 0x16f430e81f309fa326c10b89bf0dd2217c55b9070896f1b842fa83ef02a6177c25b84f100220bd41b244b782a6066400c801507c612dc67b864907a61c3c1288d890d1d0f764d08ec7096907f60fe80870dc200a41ee86b309de14fc2ce807502b60dac75981930cc616e22cec013046e177c1b5453f87ba17d401443dd83fa021c370802907de0f74161853f00ea04a40ad8eb30cc607b229fc2c30dc2177c0098f69046e1b2a25bc52f1d0a06621eec3dd03fa021c01484b70a7e14bc0cc85df1fa63a1229fc4b700521b841f78087025214ce27184f1088a33a2271c15902b6401225bc3dd03fa021c0148281096e01d458982f50bbe0d9474244b780521b840fe80871dda04a40ad83e91eca3a6a1f4c3eb19d10f7601481fd010e14440cc85df07d20f7422fc6e10ca608ec2fc8365088a01021f4c5111efa004427843dd805207f404385110bbe066477682f506ca0f721e9c27304de16e21b3c5330a721b3217ac27504f216e20fec029010e054e238846d0b6d021e04381530d4636dc01481530ad215b42b581fd10a601c403786631c8907f6014845f02a7021c370802902a607f4387864708fa016434a84f50a8e150409a86a509d20f4c0a441fd86de07f212cc9a512de260c467894083fb0bd43528259003600a4043815303fa2fec0f1818b06ce28f4408859486cf139420884790da6352c2a1810b00950bd6014808702a61b8412c82c31d7e1adc00d8bfb03c60ff423c84b684b300a437081531da6016427a421f84b241620fec6e10c0e110c76a4153810e1b8401481530e1e07f417a801b163e004c094821f0f710bd601481530bea021c0fe885309c507f638786e10c7a08740fe821f8d4a36ba10ec2350c2217c20a9c0870a7e1a940a987131b5d054e29f86a50052021c1f48153050213943698661147a236c18482c3002e08745618f6900ea198c0f685b9111e0df40e6821f0dc6332417a885510b21e8439b83670c2e276a1b3c3670c42167443f8990843b0b0c0f185b90cc609cc62f85bb043a3e2a330c08709ca28f440885950b263e3420f81370a8514fe1f4815300361b845b243e982a600a4140885307bb103402042f5995e2722128c6b71911054e014808702a6094411e82c305ea1a9424785df074e0e5c1ee861d07d228f401485df029a055c1be84e50da60c2429f821f843e25bc33f8964843f198433f89db132a087c4ac467f8dd6217c4288ef88cc3262c4e489790c36253a29fc1e3184a066c0ce8f1b0dd6218442f8795156e1b8c46382d104b20aac302897e87d300a412885df029a1a9480884e50b2a164c0c58543083e16f21eec2510bbe053435285b70b7239340c58b0909ca107c2a142518d06094217ac1530dc200a40fe82f51bb2177a17ac68307ba095c7b44153805217d40fe81530dc2177c63183dd09e2184c22280150ca630ea0a9c0870dc219840a982f4843f181469a40878052021c631853c810f00a410f83e9163e021c03b853e810f021c01485df025219fc399c6e117b119fe1f4821f0052021c1be86e1147a18f411e86070b7217c42ef8e81039a17ec1cb86e312ee21543d0898910fe258a30dcb530dd50fa6014821f0dc217d41f4864700b216dc27f84171fd50fa6043802920da177a10bcb090b26085c33f86ce843f00a410f83e908bf15ac2b68c6300e50fa610f808706fa0fa430d845f0052123c352807900ee2fec0f1836d08222bdc30e84651c560fd4399835786ae1fca399c9bf0dd621843f08f308c0f110c303445f87d20b0c10f86e100523afc35b8d8f08be00a45fd81e3096d186e1f4821f00f201dc0438029076607bc5fd46078ca2292a1f4c21f0052016410f8ed30dc213d210fc6e10052087c2b4885307d1087e04386070052177c10f906c8c2f26546438958843f00a42ef83971d021c6c35286cd091e28f4275821f1311181e04380290bbe41b42fac495092e13c22efc199121e29042dc45bb84fe198a2cecf4f16910d9e1b3897c89ef17747da86ea810f021c63180290a7a13dc2b9c07700f214fe3238af68a7b15ac2b6883a89ef00a437084f705862c7c0f680130c7a04a45ec44f798c600a4278849509c513c601f80410b79138e37084f509f204a40cc83eb008112de2088e2a87d300a4357856b0ada15841f443ef856e291a043c36f010d08c600a80130b39021e37080290462021c2b5856d146201ca043c23100f201dc04386e10052104457b846518c612dc00d83ee896f3b4c6c78a1087df312c1fe8e2a86cf25a44c789d31ede254c147879c84b325941558978846300a41b38d5b02461a9435c906d18c61a8c12c8eed050208c420680411f1a364a1b3c0870dc200a463183670d5e15ac2b683e99b1e117c020803b085d0f766318683005a0054009804104990d9e631871b0dc200a412c86cf050210347b28f630d6a07b43318c5d1f2a048c16d8f8c850316f42db827d0cc5096663180290d062c14126804104a31b443298012849b39f42dd4233998226fa0f6c6e10b7207b40c98f6d1c89087e4df899912c625dc3d6893483ef0d0c62241998b7a34ec2db40878dc200a435b8561010e123c0468ba30d6a0b142ce8e850b7a16dc7788e2703ce11ac2228662810f00a42b086b70e36318c367808717f6104466c8823189607bc0fb40878d6e00a438d86cf19b2)) (q (ReplayFast.packedGroup 6 0x2534631845f8fe23e42125c9e103fa26e436c83550c8a1c041d682011d423ffa0fec6d90e3a0d5437c8b1b040230bc0fe801108bd08fe125823e945b16c417484010565288e4db897712c6155c50dc2ab153d247e0f48ea68b3700e401a859b1199239e3a6871f018e00ba0fec5610022004c0fe48e38f762b5241dc039006a37cc46647f18ada078c5fd46618cc227643f889c48cc3238c698895688bf196430e8cdb193a293400a801309e6400422f8317106a00742fe88830b9e20ec6b84201817a26f410083ab0cc2193460889988cc30eac100807500f20d5436c899918221bf469d871d0cc2239a29ec6d913c6271429e86c091cf247c36c83ab06aa0ce440a825b112a24344dd843b12ee26e447385570dfa2b2c38e83b506da258c18889fd107e211455b882b1a120a4479d491f8db20d5419c89b6840326f41aa86d90756286c48f8201087726dc2e489ba8403247c40a843b095e2784360883f156e26ec10086e2887712bc4f089e3087626ea50dc64d0e0128466fa82e50b5910ee360883d14062114406883f102e1ffc75e89b5087626e2491c2b505fe405c183491f86aa149636c83388a4715840cc43558a4a148c1aa8d5c92271b14188836d19c520ee1fa8dc48e07338c54a8c7486ab20541aa45ed806a1d821e4c5690791147e42089f0896f0c247458c7086ab0dbc1aa44258d9227ba1aac6d90bda19341aa802920ae1c0c13d82711b761b342df8425161d0d564de851f133228f42f6851f13c214942918355107637c418489e7200620dc25b43558a02147c4f08355090a20fc41e8a8f14062b4c67a8d19121a2adc24289b71372258c20086e31a26180c15788ef855a288a467c6bb16ed0d562f68523163e0d5400c8faa8bdb02f44de89bb119e17b42e489b68bdb26e428f89e10d921b0221dc485169a0fdc4db88e714d610ec2f68a1b08ed233e32d83ab0e3a2d7a463cd33133122ae51386c2911f0784183473d8e7a13fa437cb5b167224da42ec049044920ee63886c4906f0d0402482fa902723e468f88f4902318044e5480780922afa3f8c5d312a90d761ae82228f3b27ac4f3896c8f333c8c6f1892a8e7b119c1f587b88e670d4c5544707881a0fca37ac04b085d1b2e4b4872512d50e861d086570dfd049e66f8cda823f2c1427c811f078a049a364cab90e4919fe2b381b90b29198615e8bb484af0eac37e422b853a08ac12b86908c2f0d3471945ed8bfa2b1a2cec36f0e3914fe36c84f518c601642b68f908a7b291441f453393aa18044e344fb83ce3a9a277c40d0855138e1d78700897b0c7c49444b78a46149437a8f3d03ca0c1417f82c111dd117e008801500750fbe7ec8d3b1bcd0f3636c852316350f2632988aa86cb07a41a18d4718010a9602c83eb033102e605c88ba807f010401f807109e216fc2b48662817b00a403580bd0a4a0eb4754821f8252149403b8732817b01ac01480bd0e063ddc7d286451c8902f605e806b0dc200a438383991b46393c6d085231ab907b610f8964817b01ac1528523005207b405e8019002220547d5435186a21fca0f6c56d0586004c27d865b03d902f603582a50a4602f40148d5d06ab196c038840d11d50a9603586e100520ce463182a486730eac70a42a580520a942b6806b0026196457b42a5817a01ac370802903fa15ac2b08041007601cc1fe82a483fb13c40fe85df1c2a00520fec659082e16da05ec06b0dc200a4382850f1b422c6c1d584fb002a004400e806b1b421b84014850f0e0a2c6c61083ab09f600548258011106a17fc37c861d1eba13c435186af0ac21b3c3668bcd09d2291405e8827069e2ffc63a406b8dc200a404381fd0ad615b42b4806b0252056c1f4406b87de01ac01481fd0ada15ac04383390a3a14f400883a51d2d0ce65898ef50d910bde0f885be80d700a403581fd0ada1abc351808706720bdc388835514ca1b3c3668365079212fc2f643c98a5e2c4c0f98e4686cb15b42b581c50d9200fc52d42f7867200a40fe85690ada15ac35886e10a7a04ac17b80791f550ce61b78029010e01ac0fe86a306ce1c3c2868339079200441b2826d161d0f26014808703fa15842b6856b0a0232d475188371026212c1c186011d9901ae01481fd0ad215b42b586b10dc201ac1e48393067e3d14696812b1d350f26035802903fa15a42b6856b0d46021c1e4851d08be12f41e643c987de01ac01481fd0ad215b42b586b10d46021c370852f16261b242368471025616fc74d81f307922b0217bc3b31d3501ae0fe86a3010e0fbc17b846d0a5e12f403542f787de00a40fe85690ada15ac35886a3010e1b8422f807908e201cc2df812b1d360ecc17b871b0d9d117e22f890f0b7616fa22fc45f1c8a16fc038827506c9117e7bf827906ca01c21f7c029010e07f435183670a1a15842b4856d0ad613941f78fab00810fbe219842b1ed600ea1f4c07500de0b1474d4217963e004a0fec36f010e1404370802903fa054c10b801b05862c7c00985110252056c1b58eb303da063430e83e90d4a26fc374885f156e41c437185fb193d0fa63708b62842f00a404381fd02a61b842fa83ef042e18f464b821d00b6048c29985df08be391210bc0290dc207f42fa83ef010e12dc09484e309e20fa43708029010e07f425b80750252056c74d86a71d3a17d428885010b6e) (q (ReplayFast.packedGroup 6 0x7340f08a310c3a21cc76980730fa2270a29ec99f09a207f438489d313de20f45018a1d108a2034415883f0b921c344c7891911c22284225850f0db231643a180630fb225f452b8a310c3a11ac54585fb11b63ee427a86a508ee3ecc80c406389a212143a2806305661a6c2008a1081cb117c0fe870d0e120394268899d130a26842e485ff15160c2418b897311fe07347a9872481cb117c0fe870901ca267421289a081cb117c0fe870d0e1203944c884251319039622f811903fa1c2428786d901ca1f141848323062e0cb44b5897f12aa295c5d28a310c3a3b4c039853d0fa3159446747c588be07f438480e5139a155c45288e5123a0464225848500ee014c37286c5153e20fc41e8a8f14063bd47c8817d177a30dc30187450e821f1439883dd080231b21eec3dd1bea051428440e583fa1c2408c845f00ee143c36c8bbb06120c8c18b832d0d960ea415e830114620394392885510822c344f789e313da25447dc86168d9717fc4bd8b3513dd117e08c805303fa143c32c8a5708be087c32c807703fa1c3438484d112e626144d083171d42266c252888288bf07f428781190cb2295c38686cb13d2014c03b8ef508bd1b2e029811900ee19640fe87090d8a20fc55b8ea11b3d15463ff85cf17ce31042a84373909a004400a801309e6327465084d1003a1ebc0188835140e0c5c2ab85c90c3e20fc4228a8118b220341b9421f89a2267a08cc053043e046212dc12904b504660fe870d0e1221340088015002613cc64e84d1106a046400e4525948211ac786892709fe13741d48ccc89c7295c2358f3e86e7155c2d584010806121440b87bb05661e2c3e88fda867306ec2ca425b83fa143c36c8bd884af12143928557109e28cc3aa41198bfe0c5c61b405380a607f428786d904ad014e02981fd02321c244ec89d50bfe143c36c83ab06721c9460889cf10ae18742ab881b0bba10dc79f4141891e07f428786d909f1046608c83af00a61b640fe850f09c609f470e861d1c2a1e14247870d0e1223fc1848141123a274c4c888a5127a2e1426b8c37107e14f43008603160e2f4c5df874512d60d7c3b8825a828307f438480530232143c36c83af1c2a138c30e827d11fe0c2415e8e1d0f0a123c3868141131e272c2e489fd107e211455b8b071056022c49d891911420c243718d9f0c0a2f4c3a28bbf0ee225a41af825b98a202b470d41418bfe1c9461b8855099e2104762840b13fa1b0c45f804113c638644a8411980a6123c0fe870d0e1201d428786d907560ce45188c110c3a025c1ff81191142238448c89d312fa263c80e89cb13fa172441f884502822c1c415854d0d363af45eb85590ab6022c4678ec112d104660fe87090e1a143c36c833900ea014c1d58a31012e0ffc608861d091e04644c889cd12fe155c0a089e30b9a2f4c4aa88cf07563044139848f03fa143c36c896b0556314449e84dd17e21a9c0248f8a828316a452a8ef6823307f428786d900ea014c518809707fe04642e48b9b1d5a202208cc1fd0e121c3428786d90672014c1d58a31182209f4139848f12f6263408c872506e621547ce884100e23bdc54489e28233263418b89671ea20aac628885512721e544208b97117e067442e8950812f123c0fe850f124e404c26240538db207f4287885309c609f413c861d075e1494386870900ea0af451888ff060e0dac4918309017e04640918edf06f6090402989d5139e27644c989570bfe21ea029c097134226744a485c900a5025e12d84d1090a37c46fa883f108a20f44248039151e2adc4068a030e6e2b9c3658f51194a025c20088ef1232274c57589530b9205046808d2491df2adc3928d13123a23ba429c52510a6273c4ea81fd0e1227642ab89810e4a21546518a338556401a511c8550e49214e29281fd0e1a1c2451189a1133e26144b9899d0b92214a511ca230db207f42878a310a4a1c3438484d114662f4c51a89e70d8a20fc55b8a4312fa1c944bf4a4383fa1c24386852509a21b64511850f0c3a28cc5188bd3146a279c362883d1406166c41f8a8f15ce2874422880d10562adc2428f51148624644e9898f12d217241558db5014e3074045871c948713444f386c5107e2adc7a884851a2630dc1558e0c946b233c76881bb18b928ce4f184d10d823ae441f4063890a134454f85590ab61c740318a34944707f41d586d90a1e1c02429c5ff062e3792292c1fd0a1e14923dcc1691fed18563268ffa83fb02f40fe43638f7e12e21aac1290f71080630a869083fb08040fe848f06aa1b641b18a5914ad0d8e100807703fa123c1aa86d906c628c47144363840207f424783550db211bc2338362840307f4247820106aa08c466f88529437135c49a4231802208c2429c1fd091e08041aa8853043e08c2303c70b1e5d16760ea821282cb0b7c1d481650d0613ca0fec1fd0caa16741d682011ab9167636c835503fa1c0437e863f0b3905e636c8ea90c9e15a41d686f918e6110c303817883f3350c0c581f88aa315442e788e291cf0c4450d41fd86de07f238ec7450e821c9c47380c71a8907f60fe89bc84971aec77241fd83fa0b7c10083550db2295c1d486fd0e3a192c10f84f283fb26644bb81fd13120c5c4dc8a3d144507f636c835503fa191438083ad0402092c750864504021b641aa8701075a39141aa89b50ba6) (ReplayFast.packedGroup 6 0x36743e08cdb03fe007410886b301763e0c28084d71aba20c473a81a10dd22a144308309108204541818173201908460098011002a133c2ed80bb9dde336a01fc4cf002600540088041007600fc65080bb19b6172410840bb807e32842678013002a0044020803b1b3a07fc00e85c30b9640043fd86b7090210cc74f8ff5017620c4269884d06ce3e0a0ffc4cf002600540088041007607fa01fc4cf00260054008804100761f042df85791072093435186cd007e1a14219403f802a00440098041049a1a8c366803b007e1c14240457980221f040098d9d002a01042678eef0af216f2108c14103ff10cc23f8d5c82331b140ff8119193907fe3608309002a004c008803b0f8207fc65089ef0b9a050454c87fa83ff0c2400a8013002200ec6ce87c10d921fec54c8227003a08440ff8ce3062231a442146c9802a004c0088c8b0636338c80f88428233005400980110d8a27c419683230232210a309c6131c110b961728df08cab13645554465856a38ca1a5c4c302b20662158c153033205642644099856a0d2c35c82b1153607bc04c428188262e4c58c8465050118fe2b08c790c6738942de461195fe2c6406c8e6a89e327e420c81e90ac22fec48f8e1d09e20afc5fe8e191ef1181e55f84630a8115761a18c148a7f1c4c272905c8a5f242402989248a5735846c14525817a25d2287cc970c7a13ce36f8da70bdd02e67238d9c813322ec04c80b889c712144cc446b9972014c159445f935218044d6444992ea0e0c4c343d387a62c3a217c5150a8110966ba8d7c880f25bc5cc898287bb06a42e886051ac10f361ec8404878f1a943538c8f06060c0428b8513121d0ed66de855d0c190d9635386a306c90e8602c844887330edc3e58485194a12d43b08005080d0a5e2b08b2113f20e7452041c9881a0fec21740d180920d4c14b82a11532350c3e0825500920ddc15083531532350c0f1816900b607240689021081a0fec21783990f72055c09c810c87331a1463c40d186a602c406841f986a601240fc822886e714ac029852e85cb2dec69942b3890a265a14bc1e7052e08a20dac1b503c2089a068c0d102d2309a12dc6ad0d5230040f48d4684af15842c9423188ca11c42a441fd898e0364118417980d626ca09ec1010959049e3d08e0a811704fc09e82ea80c713444c24053817a014c32a806300a62054093406380a61954029808b02f207f4287806304ae0e64303425783fa143c1d08cdf0281059630888cb0d1d018e029808b03fa143c36c881502ca018c31f86f882f3014c33481fd0a1e20540b2836f00c5022e02986550115025e23c8c228117014c04b808a8283005476d41199b3a1f0438140e59ada23e204bc1fd0a1e20540b2408b83fa1c34384805300c707f4287881502f228fc66f80151b3a00446508c9d114e1f543d78031003a0104493884d09a20c5c62c806280a7022c02980e5012e3e944ec409780a6022c03b81fd0a1e1b6404b848f185a149437c4097811607f428786d9175203944c080e513aa014c04583cd04ae268a045c0530116117c045814100a601dc0958096811703944ea81fd0e1227642ff870d1326096c4e7861f011621ec4ab408b81ca275402981fd0e12276438689931346096c4e782b30bfe187c17289810232215c40d80f3031208b442a8c5310020aa4225850f0db228c404589c71c72208c0f09014811720ac2e18d991fe2022c1e387d3045d0b9607289d503fa1c244ec89a304b6095e12b89ce8567155c24287591445096e0fe80530a1e1b6432c87010752014c32c80e51302096c2b687f10b72073451980e503fa1c344c9898112ae0c4c36c850f00a61964380837d05d21e7c55b811884b7014c0fe850f1da614fa08cc0e503fa2754384872513b1014e072805304b6336a072c0e500a607f428786d9185e2ea408c848f185a1be41188a411e1a11ac49384dd1e01046607281fd0a1e1b641598119174e263a08cc2b301ca014c6178119079a267c26886d903fa143c5d4897d062e3e944e98c591396274c4cf891911c22284031c5c909a227c441e8a03143a2114406883f062e018a159c2b300a6039421282e51f4a0dbc4c842e58566014c0728c2f109a13cc64e84d105ca20fc48942e581ca014c61784e3109a121465084f31a260aac77d42b380a6039421284e30db207f42878ba9185e1b941b9844b1f4a26844bf84d113e220fc422883d101a287450182b2825f04bc02d42b3923a239445289a11d8e27344bf84d11a26155c18b86c9056610041ee8df50ff2032417183b70c660b921b9c3b503fa328442684f3002a004400983730aae121426883170faa1ebc01889f1153e20fc36482b3080237d40628a5310611b2661b85518c061d12172c4d1090a0acc516840105ca37d2212c4e30aa20dbc4c2898d09a210922a8c1fd0a1e138c36c8ba90d9214f418b897309a21b2a29ecdf113fa2672271cc2f03fa143c36c83cd0df21bf442684f3002a0044009864515e60e6424284d10faa00c400e884b13e217fc18b883f18b21d142a88bcd0ac2177a072c0e50282123c0fe80530a1e04ac094823108be025e207809688bf07f428786d909c5046600a8011002620d2072c1fd0e1a1c2428786d90232117c07289d3133e272c4c784d10b9227bc422880d0a7a0c2480e8323065a23fc52b896912a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10921ccc6dd08523b4427e4143937a014c04385010bf6050c76689be828728f42fd86e310aa21044b1860f147a021c28080530bf6050c4df86e3109e2a0c374839908761b0a1ccc32306de32c20a1c37d0a020e643718855109e1fb454186e90c3a050a1ccc0531d6e1b1464583091dc631144ac41438dd20d9c4dd890d0c56167c3b788d51a2227844f98999118e0c440a1839888533acc7388a4a884b1b742fd84450bd20b141b5837d1d9905561628bb0810f28f43fb81230dba014c2fd8087084a3acc1b784f9026a123c2218e8113ca1fdc09184251d6604d42218e8100a6183c043836f0e2e04dc6ad8a3d0bf6158c7eb8545099e10a42738e510b32237c0ce8c3712da264c4c082ab02a927964f089bd12ee279461b4a47890a134456f4a4590921cdc41f8b0710823f443a688b30ed200c40b142c585860b12277c3fb09dd290e009865115ed290626c8ab0946328c44ed43c781b60f1a51fc2b7175d28d667c8860945b1b7c4fb4127824e21fa189c313055628b247fc6db11fe0ea438286fd16be146c28c8d3a94670d5c38d406b946201aa098c345026128c602989ae838b2bfc26f80d581aa0712516c1a91862382a2efc3a70bbe2fec0a982fd1cbd01ae03589ae944726dc66189be94371c042df4315862a24b44ad832112e1285e4ae838312dd0d56370835489bf137c58c41558dc605545cf4a1186860d943694a07883223aa4f4c3ad0025274e00980d90995249e28a86f889270c7c50a83dd10a908e624784930fe208e47388e3f1d65248e3048dac897b248c49784bd1255248e49183250642251a491c95d0656250a3fcc5271bb508e63f886ab04721fe2489c11d06d523be052824a862b0c5481a895c8ecb1d9407d48d782b23952469c07700ea199a06ec0a300dd00f606e803c89bf137c2098cf308e20d2a465c48f15650f3e34883cf0d19230e4a98601129d229e1b78c7091070a6c757487b82e6139c2a548758ab61eec0c385ac8c6718cc2db48739ac635345ee801290bb136c0ff42bb85720aec03740b5816a01ba429c51910a5216e24c8ba290a7146c00942c5858a01ba426c46d0f7b0564009436386c61ef2425c1e9180231a40ab8d471cd615b40f485bf1c8e004c14c82fb0446109c624869090870d0474346818d020f0a41cc01b002e40842ca46418c82190c009414d8fe22e0a0a5c14d02960c1a41ac7b51b4a1d0a418c6eb10be2adc4d78823942a26a240ac8d7130e2f144ba47fb8ca2310a3fcc6af0922123c46947f18926124403747d586762b5a3e9c6df074a380a3e8ca1718d11f2e24c8ebe861f0aac1874425960a318c037409b813610923e2c6e10ac638dc3078f330bde17c40098c6320d11f0638a8ff88f7330142f9cda70be51ebe38486ab1bb90a9e153807507dd1d862b584190d171314289834b89920d2c26246898296150a343c4d71279198e50d89bc8beb1584287c1530331125e352887482cf059c4d444958ca2194c00943758b722fec331421b892e12540374219882613320b3c5cf135d047e0ad8bda80e718844ec40719cde3992037c06f00e601c4009410d937e2774086870313061c544ca83170d0a086c2b48cf703c6047c2fd83c50d0e18f457b816703c630dc2678543001613444d2411f8c7a15a4348853908fa004c10c85f50dba047a10dc689053a18f42b4821b0dbe17c42f7823d0ec1086e14c8013187a08662b4850e821b1c0c4c1863d0ad227743d782a10532265418b810d00262abc23e89a50d1a17ec59a8df0821b18f42b485b90e061ebc1508299053a078c10c821b13ba260c4ca8317039a1b7c3dc89f1107e20f45838a1d0f820f14345816706ea04344d2800b0a8d04364c1896f080e240c05280bf018a04344a047c18c7a15a43e047b98c7a15a43dc87c18ec217ba3dcc4cf078a1a2c0b3854a8ec31d8464b47af8c7a30323b0c5691b4e17d48228da68e6705cc27387328e0707a434247018c92191c00946d988fe151a365c00b09991b264ad894318de07545f746858ad234e21aec85d06b9176e19b8c848b871c2428a86fe82f721046f8414f8092323c06d8b87029e05ea2bcc91f09e207a44fc8a4102ae0c0c20c8e928a5b1b5c02990488a5314a42938012876300d401b890311890d9e374826b0dd909361a98ada8423004c28c8d5483ff1c14366411989aa1b1205dc3b1002501062e98f9a803b2bc431c84570b5d005641e8a1d03aa0c6c422880d0b9a16ac34d82ed05d2050c2ac85af1a022b1406280c71a4a1c7c68a8cfe8027004405d8e7280230dbc64e8015002600446ce87c102320072018c741048e0d8200ec01d1082010466d836f193a004c00a80110faa1ebc0188efb03430c8c705411986fa0e0c42188c3060d00760208cdb003a04620cbc2ab18a105063758dab10cd010602080bb80a6242a020c06b121500fe2728d7e80770e0c18582ab19f9007600e84cf00260054008803b007e213426988310082216c8144041803a004c00a8011007e21342698831068a0d6401d8041099e352c35b863f032e242a01fc015099e0044009801d0bb61a9401f8141154a00542678011002600742ed848f0d4a3e0c553852c807f005426780110026010401d8669090200542678011002600742ed8f830d4a010401d86cd0a7210ca00ec03f099e005400980110076) (ReplayFast.packedGroup 6 0x2cc0698112950f145c69b42698b5a09a42d44a07870e05d20b4c33b09c20124214883717121fc40b48c8f08c6004a475c715054216fa408c6031832375c6a98b608d97011475e82fd1f8a2a8c5548a9d1d6a270a2dfc47f0d2d0bf6408804588be011417e450f88fe1a32022c8db20de011462a83e98c8a0dce38486db17c6066642986f8808b236c1b9813b0e020dbc7ad80451f0a319c18b819910ce1cdc83785fb08fe3644348437395460dbc7ad80451f0a319c18b819910ce1cdc66e872f0e861dac430884113e2133c83788db06e62a6c26a8d8c86e711fc24883fd18710a4e14983c0833306641b780451f0a1bac30e8f5b18ce29b4280906f05ee134454d42f79c962c620ccc36f1eb601146338f850dd60c5c4f888490e6e32340228c6706de3d6c53685011f0a2b948378aa914aa2a6c22f848f142504c628985170025027e5b48a0701be027a08fc1e90b7d027e2df81f10d95011646d85fb023e011403b80790c8e11ec348906f0a1e097a022c11f11b6027c206804520de00fc098804a808b236c206856b033201140a8906f08fe139c2158bd51eae117a022c8db081a23ac3228c550a660dcc54d86490c3a047c54c80eb0232012c22f883d15061ba48378501008a2f547c4409f91b6027c1f4870105ee004a1f4cb67074e0fa4370845e81870e9c180409f8242027c08f88db0bf6030c837847f150e0cf4555830703e216d412f86909557236c23f85fb074e1c046ff8012950f048404f8dcd060104c63878130818741bc46d847f023e012c0a883ff02420dcc54d8a990bf62b0c2998a870d1a1a4438a870905063d6c62a811910921cdc26a84851bea028c061850315520e141dd4a87813e0dcc54d811f1532236c30e86450b6a3154183837d150e046204fc3731536047c54c88db013e0ffc208840d155605440258ac10a6641bc561c4e508fe241a560c0bf09aa300a555c0d7042e034a04fc11f013e035c02588db20de01145968f3708bd0bf605e8532813f236c5b387010b6e16fc47586a90d6207c417e809f1d350dce46d841316ce0dcc0708aaa86e7104c5b387f109921364837411f91b617ec0f4812d06e62b0454d80e113f6104c18386af023d2b0646d8ac30c8a315430e85fb06e604ec560833b1eb60d0c299834102a20c2408c883d15061bac37483850a062aa2561c5fb11b60dcc09681e9164215b42b5803d074e0c1a1b9cac106760d0c0f48e4700261c0414c86910d1e3a9423f871906e6396a560c1e91c8e04b46008c6902ae004c380827105f6381421386909573148428e8012902320444e04ab398aa014c22f4ab18052117a287c7150e02306c2874aab8e02281c06f450f8e02004c14d868e81ab280426484c501b203542874a018d5e28043f84aa9954e270c3058832954f180c300865e954b139c44d4a9d8c02182c48c874f139501a628280689537267c300899a95332a7454c8a9b11b6230c54b83270a6e14ca550c39b073a004a54ec3771537230c54e8a9b13152a764618601131e2a6e18f8a3d152d2a66461815106563d6c4618151064a0db454bcf0f12c9054649d8601126d006642986fe802f00640a880168033027c0a88018952b2bc431c8e009517351c17f4a8986220aac1c54a7b87060682126c1730e2a09321e3c341078d1a2e20986a50d461a2a53bc57d1ba1070e0c581c294eb140c56e4a5d8d6e2972533c1a30946353a532c173067a0f52130c45b04c21d32531c7f117160ed40f2800a94b7145c06c865494b31d0423086350dd51d3e823874e94ab0e1c5fb4a538c5a0e143754a4d864628ce61489f485e7140426182f30dd1285e6e48306852f0a5c59d4a05868213840a749f3855e02ac16a44a38d321a7425149e790a61bf242ecd4910b91a2e26c868a93cb00f408d80dc8fa71b844d843b589ba323a093c30b024d000e00183b48ec3048478e46cb8fe21b2a15dc2bb1e4d14b632b852c86c30c841b044b7896e279a214c2bf15a10fa609283e885730ae4214449189221d822edc2bd0fa50b0615a85da825b3a24090c2bf025901be090806e8237046c0374125824a01ba06fc0df00dd02c6058806e816702cc037412b825601ba04ec09d00dd04b6160806e81430284037408f811e01ba00cc0190259005e00b812c81c7005c0714955856a0ea42ed48df881e138426548c789ae02b4007473982be150a2aec9fd0d8617344aa454580922812108c0870c1e17ec07489a70422139429f855d00d626cc4d58625130e1b8c4278a830dd60e0c29240e98a8a03a4043860f135626bc04385fb0e72172c4a547398c4a1ce4605894a8e7317a419f89868bd30a1c4d345e586de261a2a2c211010e26ca074c36f0422021c0748449136513f650b895a81d3183c108806b010e17ec07489b28423021c10889a689db029405f8112884b047475942118dae1c1421283ad07560842214c1bb0335109638286d70dfa1bec32b885281d326ac31286eb10c620ac4a580e9130d0e665198caa828711342d74139836e3c82051c48509a21ce46f84087817a021c2808a3d0fee048c029860f0ac6050c28585110a1a004c11d839909da11142f282c507b61f4c09c890f084a276c4ee896f134a3b8c4c1842900de028c05f82e488533b240ce81b717e617544ac4425810e050c288850d0fee048c00983990a02)) (q (ReplayFast.packedGroup 6 0x2412340c63f12020c944789039121918fe18f85f78e763f1a2f1c06100be01742fd8aa70ac23342291c3310a462bec363452380fe020419880fc8423020c0428210872b031407d4371947a020c030805f00ba02140268395123a0dc432f86050ba219f447c8395123a013402e805f00c20dc432f81a90ba218142b4808300fe20a43c08d691a3e083c4808309061a073447e8bfb15423a0a1b8c52311f215a404180810bc6248435b85950bf61fdc1b889010dc60c7c34045e3872a247447c85690bc5179e0f988be8bc70c9c2ea88bf079e21140e6882b0b72187469143cf810601fc19385d514f222fa1cac3950a4623e40fd806100be017402683cf0bc6197a1e7c63d0ad2183c2cb8c97083e0f3c0ab45e38d0a073429b8ac5108a0ee42e0c921017a242228dc36f12010ee61938d3e872b18f447c856900c2017c02e804d0a36197c2e083950a6e073434243958106020456287b70dbe0f6c1ca837d06e2240418f83b88b831ab464b8a4907d60b1229bc1a9010601fc105831f064e0c9448089210a6e23c2291c1fb116a067447c8569010601fc040836f12020c7c1e187b50f021e541058b9705a2073447e82a90dbe16e42de8bf51b09146e30785690bed126651e88f888e70cb4193844792020ddc47c439995da3f1a1cbc5690b8239b4181435b8dd61ba40a3835b11a22424506435b8a06265a142c2850b9e276a1a8cd01039e2c8c22c8404833f14441cb8682800700943a4881f0e82067c64980ab0f76000c669411189ce044214bc8e91152283a03ec33d073e2c0c03e86ff0d5a192c7c34287848e399c0c142118c0a08420c1c57b03050a063f88cb681df0d0407742518baa276a016c02d0025090e096829684231b040f9ca7f0cf9065651485650165064e7a28f410601055626e87f1150d054e12a824281d3112437540999542026202cc36f00b228f40aa8c1706b6054c2b180e909be104c5b387f082a7055402c804b02a600a44d789870a3626aa0aac059147a12f435b8155017a25844cb89af130e146c35f885512662b242b089aa82ab02f42b1815505be016451e86b702f228b415e86df0932042c64485fb04221fdc1fd806f011e02842ed8a4302760e9c1b585e7026e31e40ae83ff0a0212f44b082b3183e1ba41b386e310aa1fb40c988f1126224f425d862b0bd9064e564899682ab28f402c835b104a0a1c38d410b8ac61654085859282a71584140409d9e9617ba02cca3d06a2158c35b87b90732027423c815300b210443288472813b1adc3dc8c3f03260e641a88563032a103404e85b904a2055435585630d6e02f442d84471bfa07ca04ec7b9187e0d440c986b707320654206856309d6194c009816b017a055424c809d191236e4211810e832b158c35b863f0b7a31e429181951072178c80887ca83270d442b18cfb0e36064c2098a5b0ca239f23dcc35101d3158c35b80e9005216542c986df021722d41fd810a8bef18f43dc8c968b1f15a4516454b881a241a085c5f1190217da01fc54b0b1e139438786d508fe35ec2a0810b02d605bc231803f00260f8c56c853b07f9152e2c784e50e1e1b5423f84350216152a30dc07900ea14c22c7c47f09ca012c01f843507c60ff42728a5c86a330fc635852502f201ac1198c3f0d6e40f41a8861b017a163c4c3461b92fa263c7b789690c36254a2c7c5ff070601b2119c2330b1e07fc0bc423384661c1602989a68d7f1c944d645998ac235b2128c5990316094231bc6af0fe216dc2dc841b1ecd163e05e858e8c671394546458f935e18844d644db89b602f44d342858aea1afc63085c5021a27420efc07903be3b22124cd071abd050618f8285070a18dc0a041c5870e163a0c9cb190d5e07120abc2f504921a42071c4130ac216f43198193032a03643828a13099a33340718157134e1b841b547058ac218cc59285f51572145c4d340d995fe138406c85f5098918a642986068a3726b428d894a868b10a453141ff89ca0d1435b81fe8a3717fc5e843ad8c52410a1a2c4e503fe146c1d688530cae196c75e864d10ba014c372829508d6236c37188550eb20aac1a28974875b146c27287050fca09fc1d6801308f215023f2c7050fc9146e38285198db62d7c37c83ab10a50d1638286db075223fc5d48b5f185a0d1428d88530a3209e436d82bd1f3e38d2455c0ad126521de2b580de8dfb0734365c3931d05181e4f486fc8a6711fc27286970daa30d430342fd82a20a4e29980451561054655988db20de11fc45588490e6e20f45418845101a0dbc7ad82fd008a3af42fd815111862a645138a950d960e1c70b86eb0782187443b4151a0de0dbc7ad8293065e2a5c0a8429385fa0dbc7ad88ab107a2a0c5b68845101a20fc40b80451d7a2a8c14985c51386244476186031bae30641c387411552354c3c3878f88aa3ef457a429383f60bf41b78f5b115620f45418b6d108a20340228ebd152a27c417e836f1eb622ac41e8a8316da212439b8aa311b619a466e872f0e862aa43c78e17052527c61c38aa8915701144f88a99115527c646d89f120de11fc267836f1eb62e140a88049086a134454d904d1557102c1fe4a9786de3d6c46d8309062e0c8c6338a9d152d27c61b78f5b170a054402288db0d821b144f88a2706120c8c6338a9720de2a7602481b508fe139c826843507c6) (q (ReplayFast.packedGroup 6 0x1f404c86c310921cdc5428501121a02444788fc71f822402048c05d00be01340308041192203d449085cd00fa02643618845101a02d40538a85010601fc5628213039e211c3b386691162020443884d50a4603ec04884b30e3e16a45b0881d0a9e183461b40b580fa017402f804d00c2010464880f512421734361883d15061bac1be808300fe2114562821303aa23f40e688490e6e241408d88f109ae02d208dce8f1f8502d602e805f009a01840208c91010601fc07a89210b9a1b0c4228ac50426075447e81cd108e1d9c040852301f602b405f88f9056a0c1a04cc07d00ba017c02680610082324407a89210b9a07ec48e86251a4620a4420855c80fb03d4490805d00be013403080411922173403e84730d8501f605a891d124a03d4490883d1406026447c811b06360cb419888fd120223c4593870b01b601f405f8dcf1209046e04c88f910921cdc4228ac5124a017402f804d00c2010464880f512421734041807f042607340ea88fd1f860ad45e4409990921cdc4228ac5016a2474492805d00be01340308041192203d449085cd010601fc1938099042623f40e683a9057a0c1c7e389010e16235c6ef40b5924a017402f804d00c2010464880f5124217340418085023623e419380b5079e179c4fe8911039a075448c88450ac623f436d83a9057a20ac33d867d060e18742fd85f10bde295c11d84690f79046e7e480f51242017402f804d00c20104648832d02170e644fe40f5893203d4272890c81eb046c48e80b51222017402f804d00c2010464885cb01ea06740858829105e1e0439b809911fa3054184833f1f85042e35b891d0106021433e867b0bf632f411940f58236247405a89110d6e0b1c02e805f009a01840208c910b9607ec041808501ea1e04414867d0cf617ec11986250dbe2494029810a81eb32cc18486d2816b017402f804d00c2010464885cb010602140d486050442359433e409980ba017c026806100823244041807f061a1672020c06100be017402683711066026415480b501ea23e40e089010082248431f8fc70bc61ed40ce8c308083070448080b501321a9c020818f193e071e2fd85f6831f03d40fd8099031e3262020c0f511f20134030805f00ba0dc40208832838303d447c804d00c2017c02e83711066070449081c70083010432f41c781ea026435386b103f607440c781c71911074604c86a71612071e1fd82c4838303d447c80b501321acc35386b1009a018402f805d06e220cc0e088f1038e046c48e82330dfe074426f890483a30744389890c83a3020c03f8081010a33542ff8a73099e19dc47e8829018a1d920e3c1c7023707ec08d41c783f624742e8820b1221070604c86a706ad03d615b8098816b126404c80b512420134030805f00ba0dc4419831f120203d4388891d0bfe1a0207ac099016a248418486a70d9d02d6193831b11f20ad447e4099809a017402f8061016a197c04c89210ba607440ce83711066020c03f85890ffa201454180f51966083c184831b065a073447e890105fe07041be839f124a345c723891c8133013402e805f00c202d432f81d1033a0dc441981fb01320a545538681038e174408d891c81330dc4026805d00be018405a865f03a20674419807f010202640e385d1123a2a9c390876305761b3465584cf11e203f4056849885771c4451e89010c7e23e20e3c04d00c2017c02e883319660b9c3bf40998612013402e805f00c202d432f81d1033a0dc441986cf01321dfc3ff8589061207ec2e8891d147a1c443f984bc8133013402e805f00c202d432f80990ba2082448e85370931026618480b503a206740fd808300fe083c0e680990ada15ac0e388bb057602cc52f88f1063223f204cc309016a07ec5fd87f311e20c9418c832b11f223f404c890085cf1ffc2c440b5816a07441aa85610b7a062c484821b178d02d60e8819d03f610442098905016a247410589210baa2c344228ac50381082e02c86e50a5d0706041807f1966083c184831b065a073447e890115420bfa05ac1fb016a248408dc03f121902d62098905090a13440e8840d07fe0674041807f05ce23e40e081bb00b602d41bc8df1108a20f45628a03041612e40e680bf02350de619683791201046e2068ea70e02046c06e821b12110b9e2098905090a13441ff856103a20674041807f064e1cec422883d158a2a0c501820b0972073405f8ea711f6187449286eb06fa0b9c18388fc86ab15840ce804d00c2017c02e83711066020c03f86b70d76248447c83270bce1cec48e8845107a2b14501820b039a0d542de41d1809a018402f805d06e220cc51e88f90d06248419385e7123a010448885610f6e1cec41e8a8314060d542db861d0e02191449286e90a02074448443558d4a1a841ff8411081a104c48284d119ea140448483550e7a085c095473b809a018402f805d06e220cc0208911064e179c39d891c80830c9c0d485d300822c7465947b7809a018402f805d06e220cc3418921147a23e419385e7123a327c2fd8b350e7724343b78df111e2241438dca5b0e0234422f3c083010a17542ff85e68dff018402f805d009a197c68f8b1d17551a0e51e88f9121a0134030805f00ba0dc441985e30c7e24040fd8083010a00fc48e82330cf220a440087e11756244435b8b0920722ad41fa88f11a16) (ReplayFast.packedGroup 6 0x17c030807d0cbe01fc2e7891d0b8a24540728019008223d423f808112021c546f088eb0e0216d42fd816d209a2cd4478820b0d890206026805d00be018403e865f00fe173c48e85c5122a02041f489248103013402e805f00c201f432f807f0b8a245407281cd012223f400c80ef07061ed43d887a110822a0c17786c514da02fc28084b10caa241203fc51b00320e64361407d81ca024400c806100be0174026810b123a01f403f8c910b92020448c856313fa21144158d230c3a189449286d71fda17c2040c10b123a017402f804d00c201fc64885c901ca073404180850c3e05dc512400b8016131a03fc04111ea158403e8d6d11f2006403f8081013223c426b8b39015a2bf204cc09111fa010447a856100fa35b447c82ab01ca078c0e6801902f6241407e890d107a212450e873705da02fc0cf407d8216247407281cd012223f400c804111ea020c04285fb147a23e41558155122a01f43628845107a211c424882b143a1d9c39b867905da187405f8d11120a026448688f1033f1ccc7e1407d81ca010447a8155122a078c26b88f100fa05ee3f880d9882603620aac5fb0216247400c8083010a17240f989fc821700641b78901038e24340e0836f1202010447a809111fa018402f805d009a042c07788f90f6235b42cc8a830ac632445a28832821703940e6809111fa03bc1c18fa70f6903ee1508de104fa07e207ac6af0d4a20e43f840ef812223f400c808301020e0c1e040e5921a039448a808300c2017c02e8085009a03d448e80fb0c3a05ec48880ef0ac2042c41940fd803237c2077c0f5123a03ec07e80e5122a193c2b4892514c2241404888fd003205544808df1070603ba0bdc0190b9e27d453f8d2282ab067c48440fd81ea247407d80e5122a03f424a891881fb03d448e80fb0c3a039448a80190106021407e89110ac2042e5308905021617fc33c410b803205ec41440fd8b9e17f46b840fb81ca245400c808300c2017c02e8085009a3a9c2dc865f0ad2173c4fa8833108a17f472c40f5808223d40728915012223f472380fd124a03ec3808de11d4a2404482838309a203d207dc04111ea039448a868501fa249407d8715120207440aa861d0f663a9c55b81510dc503ee02088f501ca245407e892508fe006403f8081021618740e88901023605b4478820b0d8a20f44238a830ece1ba404c80fb0a022414107c0bf0ca9082e26784d50a92145c48241d1812223f400c838319ba066663e86ea8217039448a847f0d0a3a9c34a868d04a6186207ec47f0e1223ec3228be10d520662072c0fd121a042c480801902aa1ed43d887a110822a0c36180e5038306d449240e58b8a244404888fd008223d41c18b450dd624642d0860f0ac621fc07241b58db61c241b98be30c9618a20aac09111fa0064041808107820df41c189250db61c245f189e6821724744808019021503f600c8083010a03f448e85c913fa2114415867b0c4a14ba07ec04111ea046c478801901fa135c36240fd908e1d9c1b688f9008223d408d88f109ae23c400c807f010202b407e411b85420d4c69e40f5808223d400c808301021b1442388490ece1cdc04c83c111e2034448040ef95da3372037c06f00b5026604888fd003201fc0408394812300641b789010132024205ac2ff01de0c1a04cc07d0132135c4784099921a0dbc4808019008223d41a080db08521fc40aa83b50a02145428989250026417c1be8d0f19b902461cc86c480e311b45504019921a006447e8311062e111a00cc01911e20ca4197844680a3191c038401981220c2402088f500a223e4191890102e6026448e80b50d8221144158d230c3a03d4492870d073e3ac400c40f58c3a010447a86210c4a246448a8569164102d602088f50b9e1724488824312290266184809100a223e41918901008223d41c9824c80a3010447a80510132139c02481b501660f9c1f6843080a3010447a8099014a0d144828485016a003c1fa804d00ba017c030804111ea014432f8a9d04222472028c6bb037e01442cb40b5808223d454e891d0b92173c48a891104b62f0204cc04111ea0d14482806100be0174026824b0cbe139c0248113017e02642e78a9d123902666f9821107fe35fc48e40918612010447a836f12020cbc18b832311e223f447c834500fb1344482404181ea2484239805d00be01340308041192203d449085cd0d86212439b8fc3016a23c402e805f009a01840208c91010601fc07a89210b9a1b0c4228ac50426075447e81cd108e1d9c040807d120a135407d80bf01220ad419983028123017402f804d00c2010464880f51242173448280b511e2135429180ad11f101f603e805d00be013403080411922024431789190c3a020c03f80f51242173404c86c3108a2b1410981d511fa07340fd811b0666204c30785630dbe0af41c986d107b617bc73d830701be08ec0c7c4410025046e02e805f009a01840208c91010601fc07a89210b9a1b0c4228ac50426075437e88fc816b01f407a89210132017402f804d00c2010464885cd0d8620f454180b50dda1404040808310921cdc1e089011f82243205ac05d00be013403080411922020c03f80f51242173403e86c3108a2b1410980910b4e075447e81cd10921cdc1be86e70236028c482409180ba017c02680610082324407a89210b9a)))) (q (q (ReplayFast.packedGroup 6 0x1b5c43986fb118a0df4178408380e223b4472807f119a13842e4800b006e00e40248083108a20345cd85ad0b5e23842a6861d0dae358c37c86fb124e12042968528810701fc46684e100e223b400586c30612020c46280db02ee3a443f884c7029e0d24294407180e2231404388e501f2031a043c071118a021c45c831d01d222f42e6808c81d30c7407e88d9006e00d401c80e911c22bd4407880d0f4e218c4818b45013103a630785631ada03a2043c08711a903be177890307060262043c071118a002c2cf8037006a00e423f80870b9a171445e88d9009203bc08582ef0f461e84406886115ea23843078bb30d19042e1be8383049a2322077c8c506120c4467888c0810f03bc04340f986220c5c04cc099118103be00580370072203457a8b230b5e238446c861d1b01021e42280839dee0202038c08700fe233403880db09c203bc520808301f203f445e88d90a8a05dc0b587f100260ed40aa8501023903be03f88cd00e2036c08586b30fe205dc45e85cd01de237c03f88cd0fe200dc2808bb908d211c452588e082ef0d04214410b80e201fc46684e113fe102c207812101de22f41a08e3d1542053a077c08700e201fc46680f906120cb46428aa11191021e46a8071099e01fc46680db0016290404180ef00262a1c0b585170d6615145808beb117a239404388c881df01c403f88cd099e042c04180db006e00e40aa811d0d8614044228c8f15c620343f880ef15ea3cac472905111c105562e485cd11ca20dc45e411d801600dc5dc8a8511c2187431288e508fe3602085c8d9099e01c407e88d501070c2403f88cd01b6002c520808302d6145c08a8549084e132a041c07f119a036c005801301060b0425b8e8f04de2992041caa1121e23245c5808281fb00e401b8bee80e322e403888bd0662135c07cc5cd001600dc01980390d8e2114562880d042603bc57a8b230b5e0a0c47288e111b21874307868e80e322e403880e99182135c1948033006a2ce442387671a5d01c626b807101d21b12038c8470ece01c4074c32f01330ddc4644071806e00cc01a803917de03e447788d88017002c038809186ee2302005c8c900e2230401488e900fe233401b803900162fbc184832f065a0c5c45c88bd118a0d1446a400b919201c4460802911d201fc466800b06120cbc1968317117222f44628955068a1c62005c08500e2230446c8091118a0ad403f88cd0d7600a44748037007223b438c800b0d8621144068fc515ea153447088cb11a1002e03888c1056a01fc46686bb005223a42e688bd09b206fc19a8345145221e424b873503ca002a048c02911d2232403888c100fe233401b8035007202442e68085117a23b438c838309b203c43d187a10f4e2034430884915ea29b45c288e10a0222e42b18c130c2d024601488e9011b00dc01a86c3108a20f44068a1d1c5e3f12038c091005223a403f88cd011a1a943538099101a211407486c30d820c2419183290622133c46488b9118a3214647807113fd03a604c880d108a203c3d3808d005223a403f88cd0b92173447288bd0ede235445c871509b2232419183c707610266372802911d201fc466803710d200e457a80ef11c2239407e8ab7160e02642e288d901d2232438c810b0b62234430e850b0f89026607e8b07156e00a447480ef11ca00e401b8af510d22c8c7e2810b01322322085c01906461b8c124882081fb00a447480ef11ca01fc466883f01fa1b0c191832906220c9c46488b9118a05a445e40fd907e1e7c01488e901de239401c803715ea238404686a500fe23342e685c5117a2364307876f1172138446a8715209a11fc464840f1cae0c8c0098a870761039618888c4811b00a4474807f119a023446480e506120ca418888b91bee2312077c037007217247a140e5811a232407280e991ca026638a88d4811b00a4474807f119a00dc01c8323013202344708af50c5e203442288630d861bac15e85cd06fa22f471e876f1171039601488e9018f00dc01c85c90c4a33944fe408d807200dc01488e906462fbc46c856300fe233404688d0813300e401b802911d20c8c5f788d9118a0ec43cf87a30f4e2c1c406884915ea390447088e50ac6183c8208594812302144764087806e00cc01c86250b9616bc3be8b7e8053167c01488d0810b014c468407f91a201fc46a408186de232203fc07f11d2014c47684af006e00d401c808111ca13442428df30b3637d42e685c50fde22f446c880d15ea2384043856311d635b4464808386462302040c07f11d212bc2e4883a80ff167c014407d87a62c3c3548271157501ae268897280c300645018d33018e2a0c52386ed06ce0b8c693405f8c5e2e341ef84f680bb08d408e805a809b0dbc2b4805d0b6e18741b2804d192e01ac0bc805f10be2adc030405d809a0d9435c82950d6e05e42b4805d00fe01f434281cd017a0acc4ba898705560c54597879f156e2c1c3dd86e3111607b203ec17900d601f430e85b9039a02f441188550f42261c597852480fb01f4035407f8d4a15a426f40618d6e018203ec05f10be2adc030c0bd1045017e05e80e880bb0d64024840d0822017431e85b5054d0176024835909d60f242b48a4320161ae435386a10b72078c6dc809b022501360ff8704808f28f44b040418032008439f804680331704486804d00ba) (ReplayFast.packedGroup 6 0x39c626893312c202b41a7899709b6388c36a898706860cd21a7c9a703fe05e402c89a9181226bc3878c4d12c2039c2cf84af09ca14fc29986d50bf60d0c40a4335807625d202cc33500b2261c38989a680b301641aa817880b30cd437289a70e1e016435b889114420d3c4b0839706f225d21cbc3430bd10d3e1a785e8872b22441bcc8ab00750d560ff89a6866b1adc6d789a685f3042c170c77903b5097602787c6840715ac38340dd82420be406e40bb875e02ea036caaf0e0230cc009405f8b92017c2ab86251e121ba4430885f1016205c2d4845318a5017e2e4862500be0d545b8806d102e209c19a406d8b920974036814702161de431280f30dc6215442b880b108220ac5ac86c30cea0b840c2820303b50d562e4886310560cd623b867280bf172412e86250fae017c6e5406d8c4a01b202fc5570f9203f40a38505171a017c202425d8aae189412e88631a2e22bc13283551e750976312882b101a19d412e8b5880e708cc03940b38aca159c0594195866a06542324371857a0dc40094377834a2fca1b9c2fd0dc50dc61d38e9a80e701cc4ea4365847a3f8a1abc60301090d567af882686a73fcc26343499aae021219fc30b04221e8412d4333829e0212030c0fd01090066446803b12bd002e00580608007002c00c8002852f006414b428780320a1a198c01910410c7e005801914f50c7600c88108637002c00c8bca8633002c00c83ac862b00640058a4484c3006400582608627002c00c872c861b0064005874e85e300640058312824f002c00c812685df002c00c8a5885db006441a42e78032002c66940158016006400a41a18032002c0d042e3801600646cd413d8032002c09e403b8016006401d4031803200c20d6c01903590afe00580190e390aee00c8550856b00642f642a7801600647604295801631da148c01905210a0600c800b1fa9096e00580190b49094e00c800b1fdd093600580191fa1090e00c800b0e51084e005801908c1084600c800b1c15082e0058dbc83f3002c00c863483e7002c44f41018016006408041a78016069a0f6c0191a49074600c8d52838f002c64941c18016331a066c00b00320332004c00b0011067e005872282ab002c393414f80161c7a08ec00b00322832085c00b00321d4207ec01900161d3207cc00b00320eda077c00b00321d1a033c00b0032019a074c0190e55039600c8748809f0064027409980321d12048c0190e85021600c87408107039c01f408188e214c2038c4e70de901460b984e1113500e62ea85cd139900de2708611082621ac264856d1fe500d626889a0806737c44a488bf134100a60b98aa4801700a4474800b11ba021401c88bd010622e426b805111920cbc36288d5107a211c501876701d200cc4608035118a07a419a82b5162e39940708413011a3a941cb85130e0216ea01ac02911d2021447680511192020c45c84d7065e1b1441e8a1d006e00d404c405180a201c446c405180a2239401488e9010622e426b8039117a002c46e85cf0d8220ec41e8a1d0122231418e80808123104c19d89fb0fa22d9c43b405180a22352038c039117a002c46e8091107a2874501807101d20cec2bc4091801623742b0802911d2020c45c84d7007222f43b786c511820c2418e809080a300a447480831172135c01c88bd00162374072876f0d8a230418e88c500a23782072c039117a002c46e883d140603a40468de101ab145c3804083810600e445e800b11ba20f4501808701d102661c180f080e323140388080810700e445e802911d2002c46e808311ca021c466883b1be2173c46c80991192090c03888c48133002c46e8561061200a44748323062e2304048c465118901c6014807111d1020e00588dd007222f401488e9010e01244668df1010623241bb82a111822cac07240838016237401488e906460c5c46088c503d22c5c41b8e471e8100e601488e90016237404c85d30baa23644728083012200e441e8df111aa1c6c4664039812200a4474808511da00e446480990ba6236400588dd1506280c07484131a2205ec30e8b670dd60e0c4624091805223a401c88c90132175447281fb0016237445c804b170a235441e847f140603a420984d9086500e601488e9010600e445c84d70d8a211c3b38033012100e604c802911d2174c46c85d511ca020c00588dd0ac200d401c80d50d4a184460388cc81ab002c46e81fb013200a447485d311b2175447283771182020c2b080ef0762035415f8d8b024103be00588dd005223a404c85d311b2175447287a50f7e03a4688870114b62352074c02911d22334268859a81ab2fac063c7011cb9020e014808311d1026601488e9107600a4474800b11ba026418d8331064e231445c88c1171607bc1404099805223a436188470ece02644628a3d118200cc45c88d50f0a2342019c02911d200cc01a84d71a5d026601b883d143a0214476803501dd02362098a011425021e20984e101a9020e193832d013100a605e88d0801700a4005408187620242038c3110121002e474800b00e223b40da88d480ff149c7d1400b80e223b447285c9001601fc45c8081065e27f203fc07111da23942e4800b00fe233404188bd0aba0c9c196831b1182232453e88c4801701fc466800b006e00d401c8845107a203450e8b9b0b5a16bc470869b0c3a)) (q (ReplayFast.packedGroup 6 0x265c059894b065a37c2059c261007e26c41918317065e25844ba8933037e02cc1254261807e26c46f88996836726cc5f48709069d06c623881e90ca61ef4183417f8b9a26aa074c03f1362174c2e2894b0e0626aa057c03f1362261c4998b85107e2adc547819d015e1b8c451841c815f261c257803f136224cc5c28845101a0cbc4b086bb0aea19a40ce803f1362224461b85fb048e327c04280e5066226ac3e487730aae06cc0d885cd000e05fc68085ad0c621012049c03f136226bc61b8247112203a43ad80850f9a17ec362883f151e12141d483990aea18042c0857b095a117c47181810126053c05783ad135618f423f868d0e121c544d98261130d0eb641e8a03108a20345358401087a1d2a1d4c24701ca1dcc19881b10302157c54f439987ea067401f89b1186e17ec2c285971351046e0da89b281f700fc4d888910d8a1b0c04389ab0b9226bc23f904d081e0e644d983a9002620dc4ba825b130e03ec08d425b863e1e543d08b99093a096a1d4c4dd0a2e05ac2a1439988fe1c2428a8be1160205ac0094089807e26c41cc86c3066e02244a58049010e0d344d58cf1074717144d44089807e26c43618089117e17344d489af0e3626aa19bc03f1362036c5c582c1066e0d14520894b121e173452d89aa873300fc4d88309065a0c5c4a5834512e90e3e01f89b10c0a173c4cb803f13622cd458642eb807e26c436086c31dee0c24191832f12ea2584499834509a2265a12cc9a900a62722057c0af095903be362883d15be018205bc2ab0d8a20f450e8a83185620fc5838ab70f76092417580b7126237d40e882e4816f1e4c362402f936602dc235802e816f15846888413091e16f413e8ab9099a333462d402f928225bc4c1838f005e03bc3cf402f930625044d280c502f227743cc896f04b202dc017438f8fd603be5838b32805f260c155894102f2277469080c509ae2de40178147071e03bc3d5437f85863f92174c7f109990a963808ea684bb158420987f101c2037c1fd82a507e505660ac8688800b153c591826905f10006002800104b907660ec837f05d10e0644880908117212439b883d143a022a18cc03f136200844a588910bf617fc304860506320e044d68091135226ac2b1877713fa212439b8215073235b44b0439993fa212439b8845101a20fc58385c917e60b446af82ad0fbe076c2d543818632224430480910ed618144d485ff135a158c2fd803f136200844a5859912c20e045f983a312e90e0630289a90bf616644b08563007e26c433883a312ea0aac5cb8c5116162c1c1c087b307310e8e01f89b1112227ec59089970c9e01f44d943199122182404c87710c0a26a42ff89ad0ac617ec01f89b10042269c0ce81b3050e06bc1568a9f132e0c642e485950d1626aa18cc91b0942375210ac66b063208541dd439f956e22443dd82870dc50e5e4488356851713641cb428996fa0a241c28335078509ae2e686c2827f0cb42e681d50d86287c0784021865a22fc14788490e6e0eec196828f117e212439b85d5108a20ac5628021107a280c4d3826b051635ac04884750ed61f641e1815f027e058c1d18a851366135c23b844d19ea0e7c4cb43a38fb2113c23b439f8a2a2d72135c5d5065a22fc422828f158a0084424873704d6085609f83c280430084012821484d709ac1be832d117e20fc55b839f01fa3424042439f934e116c313862b08b2188c4d589b3014626b47548515132d0e660b183c2872f104c5b384910fe2037c26440b785563512059c6bb016e02cc1d14261970a212439b883d15060cbc52a8a4701fa084c1b386eb04c20eea1caca0506f305dc3f8416182c20e1c57443658706049a1acc28d124504560b580d702290d560d4830e8117022c48b434f97c61fe4294860684bb09741fc4193857a064a05ec0bd007d0d0e0f08364866b0cd40b1420b8416162a19ac0ef0ed90cce23b804f0fb50c562b283e50b2504ce3c4811c802f04cc00b424f81560cca119c33b025a07a473b41ff882211ec21941f7844e093c11441c5838a05d64d9803f13620cb436288490e6e0e1c41e8a8302e9071601f89b1065a1b144d9883d1506265c07f850104862db41c289ab0dd6187417b40ff807e26c419686c5136620f4541889106ce011c362883f156e0c543714083916630da03ecdf1107a2a0c52a883f156e12142688adf1082068437183850629016602c847f09ce0d04024904d106e15140b7816b002611bc115805a80b3020c4d880bf01b6265c15984d100b21c544c3807d12960d048268a9d07fe25841918df480fb020c4d8899709a20acc05f847f09ce0cb41728df50a020ffc21980ff0a85016604189b101b6265c05f847f09ce01644a5887b0a82261c280832d05c9016623f84e7209a20dc4268540809b191403e8e68807f0dbc4c3804d129601644d489a7147a2584249803f135d04061b6898681cf18ac08e404d934e14fc4d3804d0c662582026c987134e07fc0738335135605e402c810106b213a43698a11009a112411988308203039c4d780591352269c0ff8a1510b21cdc4278a8310aa1e543f08335135605e449983211c760d8459981c5020225d40fb8d0b14a60df418d40e7934e139419a89ab147a25844d380e703fe05e45088e2312ea0e544c34335934e07fc0bc80591352224460489af0e1e) (q (ReplayFast.packedGroup 6 0x40401f800312ea00444d882bd0112133c26884d7132e24cc1da80db05161fc452084cb13563a041ff8a16811315d44d78101007e000c4ba89b111221b1461b883f0c1605443ff8b07010a03a44458a67038e238c15782e3001e0206166858a80070dbc4c389af0006258408d8383007e26c418b80810d8a212439b883d150620fc55b83bd0dc60eec397838103e5020601f89b109a2265c0d9803f136213444cb836f130e135c499808910921cdc41e8a1d15060c5c00883830dd629b430e82f713562db418d8e17028a0f0409f80f10506252c0e6834d1a79000e1b78987007e26c418b89af0022224400184d1132e06cc1c1831f04b61e844d5820f146d000e1b78987055600fc4d883170d8a30dc41f8b0717322e5c250824700060e7a026c47f0e120132022c5810dc50086080803f1362265c44882b309a203ba00bc101007e26c436180b307450046023810106de261c01f89b1002226cc00b8997112201f2008c1b5007e26c400b899709a2008402289b310a600fc4d889af002e020400881010d8a20fc55b82bd0d7e027c1c789a8813f08ec2b183da804301144ba803f136226bc1b78987062e26cc4298011049620f45018017132e140470880a312660ffc28c8539013e00844a5409f89ce20b2022c03f1362005c4cb81011be2040401f89b106de261c4d78017132e1404448883d15061bb453a84d118b2084a00bc081002214041b781310a2e145428989b3002e26bc022883d15062dc437686e9135a112431280d5057a08e46c38a2b135501164d78101007e26c436188bf13fa079c15b4017820214544d9836f130e0044280801712ea1124536885f10ce2adc39b86e3077617ec141868f0a721a4200bc04506de261c01f89b10a2a26cc09880810022140415e80ff0986036c00b809f12661b7c4d589ad1832047e4308841170903fe01f89b11d1a0c1c4a581f102fd005e02281310102004426184bf002e047c11b89a901be11fc1a24045820200fc4d8851513660dbc4c38131010214043618a85008a20fc41e8449070e2adc54180d501fe1b8c0ad8017047626b40fc8396802f0af400b836a82b714544d9803f136204041b786c3107e2adc37185fb010204c4280804508920af40088e8d060e0c041af81cd03e209d40f584dd13561fc42648bb90be626b207fc081026214544d9836f130e00fc4d881010a022a140228449057a0e1c1df82c1129624cc0ad830703e226ac31c84d701fd056e04081310a2a26cc1b7803f136204042808a85008a1124361883d1506035426184bf0982056c7c98a3f0ade1d820adc9ad0c5e26ac5e081be81ab0af435486df135a18bc4d581f105e60c1a040c50106de261c01f89b106fa056c040807904f6059c0ca89b30a620adc06a4195875602020b3c08107560df44d9850101021bb442f8ab704e2004423f8bac81ab0e944ba8317008b00fc02289b08103056c1be80110a020dbc4c3803f1362214c098890b13660ecc2368081135e03544d4811f02ce252c1968ae11a7d059e1b789871366140457082ea823f00fc4d885d30b8a252c08f89aa81ab0dbc4c38ae10165020601f89b1002214043348101010217540b385c91296247c4d54081807e26c44d9804595c21b0a008c471008a09fc0ad80110ded011601f89b1008a26cc429864d0cb6195c4d789ab135a172408085ff1bc90116022894b06de261c01f89b1065a187428086e9150a21842ea85d30b9a21044d789a913560354059404586de1874280808112ea11243778861108208d402285010c3a0dbc4c3803f13621bbc433873710c221043ca82dd135618f40ee8166808b011404089750a0218741b7898708921bbc43088670e6e217c55b879508e226b40d8819503bb00fc4d8859f062e22442ba8047024f049c15581dc846b00fc4d8836f1dee261a0d8c6e50cba199c1398db10b7d020601f89b10dca11c430e8501057a04043748a8510c2210436284cf036208d418289ab11a6199c2e2808113523a3470c847f0986037c1a2c3fb08550c160f48c650e0106c616e81b113550b76080803f13620dbc4c389fd0b8a26bc4d48643026202ca11ac03f136219747bf816709e2186a022c6f113661874280803f13621ba4430885f10822adc11a81010d860b744d485c5135618f402286e285bb00fc4d881010d8a1b0c1b78987016604c432489ab0b9a252c26b8933011203ee07d8960846b187401f89b10de226cc28086e910c22104238836f130e0b744cb861b010219946f8803f13620c5c196832f04690b7630e803f13621bc44d985010dd22184420836f130e04c413e82b71dee2a144ba8309065e0c1406d8932846b25d44a5823512650ade4d7803f136217240b389ab0ac22982130c48d0f75064e19e8192846b07a4421406f855630aa02ec23b046a01740098e2100dd092e01f89b1020219a44fe824b117e079e4d581e71295092e01f89b1135e27f436189ab1d4e059a0dfc03f13620404361883f13522adc59b89ac812704040494195966e26a2080c24b061200fc4d882b7020209844d486bb037e0db416e8987062e0cbc4ba819512650986125803f13620984125803f13620d3c12589a702020c241a2838f153a26ba080c03f1362252c1968100869f25d418b810084c324cc19781008497258401f89b106461792059c03f1362) (ReplayFast.packedGroup 6 0x222415782ad05920b2c004800f0f8e08841fc439f9d2a26521ccc98500c6121447141678d32059a003c5c7000d0e5e34d8a76871f0bcc2034037996e00da02ec07d00b9000e27a8002870313e4001412b8256000a1bfc43f0005048e0918002825304a400143798a42000a1b8c51100050db6286800286bf142c001435d8886000a1adc51d00050d4622280028437086c001434f891e000a1a6c6e100050cfe36e800282cf1a6c0b34031812600c2188c383067d001e003835080df0c440374037810e00da1a2c6c9036105e60bc811a80bb1b7c02e424f8046093a1a1c12113c901c6038842a866f15a452142e7804a0b9a171c02705c506b601281ac812f139c04b4295804e0a5218cc39b16290b0e161834283272a840c9430b86162e62143c025050d077e03a81de8273159c09c43178ad21fea10ec6df043901f636f807c86271d5c0f8406b80d6072a0c1c24703050a1614280888573159c15c43058d0e0712086c10902190bee21d817e80c7018c0f342f79fd20652179cf3501110bae74c817e85bb27b40d842c1914e07ca138cae703e108a614482bd051231c44ae8329125e0794024830905fe09c4114417782ee1fc445b42bf92ba0ca4497812d18e20a2418480b98092139c08a80b8852f1c0415b40b983d2012405c412f809204ba13bc3a7108504d609a8002825b258c1918988817304b4634812f05f602e20fbc4ff000504be0f4812d165207dc6f78c0080bf036c0bb87f1076a22dc09881e520be0a5c13b827f0d621ab409083eb0bf1014e00189691fd2014c0978f3512d6383402f412f92ba0cbc4958c7105120c2415f89630092413423f84e7157e1434233846f045604d40978542857f1e141ca42b783d23a9c59082b38d62212a14bc0db06820c0a05ec5650ace037a026c0bd00990a2e05e8cd6851302f43ce4283817a198213dc0bd052d09d605e8cec84e702f43e9410d817a0432130c0bd0cc5096e05e835c849702f47e5423f817a328a11ec0bd1ef508ee05e89ea847302f47674235817a3bf2107c0bd1621083605e8d0c83f302f41af41f5817a1c5a0f9c0bd12ad07c605e88a883cf02f44c941dd817a27520e5c0bd1301071605e89d8837f02f435e41b3817a268a0d8c0bd12d9067e05e893e832b02f44e7418f817a271a0c6c0bd13c505fe05e89bc82f302f41ca866282eb15dc6af41678aa6155415f415b8092139c55f415189ce398209fc6c501d303a441f4133817a3dc2092c5c5136d046e05e89e080bb17c402e85ee80ff170c03f864d0025042602980028203063411f40ff826608ba07dcfdd15e903a655b8372803300644c240dd8ae20dfa06ac57103960dfa059cceb01bd02be03b807506e1024e011802505b102260bc89dc80fb15c451d405983da0abc130404d83f617341af8fcd16b1011e06d82bd191e133420c8e7f190a0c1c5fe810901ba04943f4403f8d3215f40074017855e0552001c003134d004613383128007004401f89b106de261c0018a3d12c20c8c361883f156e005a008c0470006004401f89b10baa17244a5808d1355011e080803f1362265c6f8883f156e000c1b78987002f0c643714003935e046c080836f007e000c4ba89871362005c4d6804d095e011c3618845107a2034541828b1356155c5b68dd718322a541c38242808f01340018975008e03fa026c017135a01344d489af06de00fc4d889871122265c059883f107a2adc5418a4714aa3414177404782020dbc01f8987136222442e6894b00b2011c4cb4059809a26a41b7803f135e000c4ba8011130e26c40108933170a135c41f80af160e28f41b0896080430de41da4017809a26a4080836f007e26bc00189751362261c04489ab004221544208b850d86005c49985cd066e03ec4a54021935e000c4ba804d1352183c2b185d9020200fc4d88891004235b44b086e30662091c02c89331156135c3c14021800625d401f89b102020dbc4d7804d135202244d5894b0b9a1b0c15e8987107a2a0c5b688490e6e2114406889101260df41c3807d0c3a19043748d0101aa12bc2688485148e029c010835b05121f0c0cf83f90152003a06ac9970486038450c801c80fb1b7c0018975057a26bc02689a90112183c2b185ef0da2027c0fa830700fa265c06f80e1031d01f601f89b102020dbc4c38891008f01f40234093807e26c4080836f135e000c4ba804d135202244d585cd0d861b7c4c3883d15062db442487371082183c2b1889103421bac5be89610c3a2efc2f8823d0fe2265c52a80208113183c2b1863d09e631e2026c9af02020dbc01f800312ea26c44c3889101d21b1441f8845107a2adc4068a8301aa024c4d98d57148e295404482ef135626b4381804c812706d44d7408994aa0c32026c03f1362252c2e980e906de26bc08086c5107e03542578987156e20f45418845158a022402689b302ea355c0108093041903560018975132e035407fc28b135503562a7803f136217144cb80d5126603a41b78987135e0404362883f156e211c3b3883d15062114406889103661b946ab8349152a2db410980fd038a1bb40208fae81ab02244b08101007e000c4ba801113622e2c1da80db09ba07343f884cb03de0352074c08912c2040401f800312ea00444d884cf09a2135c4cb89331716036c14581cd0996035665d89aa8113))))) (q (q (q (ReplayFast.packedGroup 6 0x13740bb419b87221ba40d386ea81bb06dc0f180dc83171b7c7928a4f0026086c1b88002826f1b7c1ae8a4f026d0626032850681cf18b4073414f8ad219440a741878ea605f42b7835282fb087402d4177826207f20b0ca83148e2fe408e41598a26106c18b84c503c61fc20a9c04916790546024847909ce118c2a1414f86ba17ba09cc05b02460e0209bc21b020b0d7405dc36d000502561b78288811f172c2e481f280ff0b1c19382c080f306cc194893080eb10040a7407197fa0ba2033c245078e05fc03c807100ce13643848a87085e01fc23e80ba80cf01d4044828b02fe0f1c1b78079052601c40ee860306be0ed40cf819503ce023c405809500ce0ae457a406783e2041440d82df00cd0416431810184261baa033c34d000610dc2ab81010bc21e343c58263030a1de403381db0656058204ac1dd078e0dbc0f38075032a01e414985fb02fe01c4301835f076a067c044828b011e202c3ca855703e2025442f881706ae1e1c15c8af5020335bc1a683aa818f155c22b878e812b112c2ba81dd0dd61ba41be8457057a0d3457a8003039a2f541838597017a067435a83611c91023e301855703e2206443083af0dd61ba4032845506ae07442f08787069a35bc117838115ea05f40c4880902562c1c2b28b31119e06c2038c3bd011206cc24285fb02fe0f1c1b78075052601c428081dd0c0615d40ca81e705be07c4372828b18f6054c60c885f102e0d5c15d847f0eea1f3404a808f0a6a143c34b83cf205d02563e781b30aae19a42eb8b591f9e029c0c381db04c62d1a047c1b3032a306443087ed08fe079c16f81f1012a0ffc67a84d3011d02560fd8c1910c2079c3ca848518f6180c16f81f10866012c075808f080228f40d8820d055a093c15782e705b1023e60c83570eba21843f6848518f612ec0828095070e032a038c07503ba05fc1e3836f00f20a4c0f380c70e12040404481f30366180c2ba81950aae07c42fd847f026e0ffc200840300e20ebc1fd823f057604e40aa82af011e06c47248567067104e60be80a0826f07c40ca8603036602240a9855715ea074c0e78137075e08fc08283870272054209bc08903e2180c0a98af5039e1214281813718f602540a8810482a72034405886302060eba0a8c089070e0e14242855703e20d5c07e814f020629a421c885f094a0f8209cc485012a04dc07e8356826f040c2818a34820b375c5c6886110ce202c39b8af5040e08241dd41018bf60d34001810104ca0c540504101869a0e040948003057a0404050837f049621b2080c6a3057a07840db819b06d202d2063c0750bf605fc1b7810908fe143c2a3854111a60542050c34d02560e0203cc293020217ec0bf83c706de01d40ee860308fa112c03c80c70112077435286af032a079c0f885950b2606741f38105014219fc13281bb054606c4348847100b60ebc3ca8361026e067a082c6a50d5e1654082818b0435041635286af0b2a11f43598303020a086c33f81bb06da016c0fc813789ce403a082c1b70435040603a817f078e0dbc2fd81050026092c35986ab0d4a1abc2ca81010de6095416d8136820b0e9435986a50d5e11fc2c983e702a61a44136826f060e0bfc050813909ce036c0828abe82a71acc13c827d060e0bfc050813909ce036c08283d2821f1acc3f882371e5607ac67380db0271031e35587090f5e185405d89e680eb0a4c1b783c702fe17ec0878c9f0b2e1a8435380c700ea0e9c0a9815916ce04a474d4159883e16d4183842102b1054e2b08b2118f2097c1d9410f85260f1c06385fb02fe0f1c1b78293021e095403a8101026e2f040dd821a826f01dc1bd82bd0496244a087c6a104ae09542b0810f07c627e42de8a3d0385043e12a86a104ae031c35686ab08fe054c02d8137068606ec5b3826502ee108421181f902b2043a16dc2db0601031e2b080c6875f21841d742b987fe13642624139857204e40fc406d8ac201b21e9c43308de2afa1e7c47d08e21a321e3c36f078d0f2623e836d0a8d0f1e14981cb147a0a24084823d03ba02242ba81b10556079c0f8860304220d943ca8ca7110e0a9a1dfc36f03cd0ef60da817e876f042404443b3883e1a421d6c3a103ed0b16162834d0026085c17a83ac86eb07a41ba43b18ac233da100c29d040109962b38be481ff099407f43af8426375a1d6c12b06d50eae2f083a9886e000a1d1c34f008e036c78c835b86f20d6c0094399864a067a15fc56d1e210ade0d883090476083415b81f2815302a417142a59dd62682122c1dd0bfe0712114c90f054905de2b681ef151500264ae812d051231c4194892f001205dc4c28221906e00820bbc12d18e20afc4ae8329125e002418484af00924134273847f157e11bc2048c570456139c807805a80132574194892f18e20a2415f812d061200241148177130a0086098802082ef139c0248115002626344c885c9095e05dc1fa822100c637cc276800e844312bc4c689910b921a6434e839882ef11e421a4009857e26341448c71025a2574194892f07fe05dc4c2840109ce01244c885c900c61b042428845105600242d1855b1a8210cc1fa8475001e0914127400993220a24096895d065224bc6388009057e26342e483ff02ee0e62004c2bf131a17241448c71025a2574194892f07fe05dc03186c1107e1ffc4c284850802) (ReplayFast.packedGroup 6 0x25bc49584d700ae0b7c26c847f12ce0a8c80d8965000e07ec03d830903fa1c541508de1062a190203dc4d711c61b04422880d107a2a0c54a9047108e1d9c41f87ff00f60fd421a842b00860ffc591887505f23ebc6708acc80f71a4c72182470301015e15180e90d81001e49584d720360a8c47186c1108a20344b3883d15062a54423876712ca20fc3ff84d9095e220417489431126021418687c90276385c00380570c8201ec05480f705c501ee360883f0ffe390c2fd81bb069e04f419f80b280af0a8c80d86c1108a20344b3883d15062a5441f87ff12ca0bf46f68587079a2a0201fc88112be0b342688b0d14d220fc422883d156e20345418019940601a46ab830c80170fa401f80b7001606c40c7803f0032133c23f80570526072c04481f103e600a4031823d05e1015e00c81bf0242002c0d8818f007e03240f981a900ce09d402b86e310aa20043ca858d09522e0200cc019001606c40c7803f037e0484062807b03e5031623f813e80f7072c04481f1005208f417881e68033002c0d8803f0032025402bc30900f607cc014820c8033002c13a81dd00ce06c40c7803f0366121404481f109ce00640648049039607fc14080d103cd00660d981f301121c843f5885f0052079c0d4848500d205043718855109e20043ca8d5915be16344f983f704f5002e1f4803f016e0314268800b021a015c31e899b134a22340b289490e06378403584a7003105962e981a9077220fc3ff8ab7160e299c6ab89f3010a0b8c10540c5807e031402b81bf09ba0cfc0b240f18d8a20f45018a8300d203ba062c00b00ae06fc090816701e222644e4894f12f2322c42080c502db0c7c4c5416788fe00fc09fc4e7052503c608682c70d8a20fc41e8841018a2adc50e8a031aae030c4d28995130636d407840c380fa261418f897280fb280c50e8a83090a291c0348091049a04740378970801700fc061896500ae00fc0df807d107a0cfc00584dd02c9002e166896f1506280c4af8069110204844ad800b0a0218f42b484e708fe403c0be4121867e18f42b485b70d0a10340f78121043628aa02bc03f00ae04fc05b84d1099e087c4cd89a5195a18045b58949009207fc06880630dc6215442787a1150603240358a8900de0e0c18d416586be0d3c104413f80ae043409f413d86be0d3c263410d835a025414b807e81930d0403d4057807e25bc02b80c389a2257c05bca5b006e1c0431b4057807e01f402a895f059a015a03ec9650d8a2d541848943012a01ee19580b880af25a44b28881107e20f455b8a831406291c034802912ba355c177403f87d200fc02ac35f04bd007e00f8084807f01ec04a803f0362067c04481b303961eb40f380c504ea0c8a01fc05700f6025411a803f113202dc4e4403f80ae01ec03e8095046a00fc4a0810d12b2260c0618054807f015c03d807d012a08d416386c5107e20f455b8b07143a280c6ab80c9015a031409e82ab061e006401f8a9e827b1b1441f8b07151e25c4770813c819324c449680c901e3059c47340c5867e1c5431e856908fe303c0b2829b00b605c43e083c9046d030e51c835480af01ec03e8095046a24ac4af82cd12b603146fa86c507fe20f450e836f12ba13f402b81cd01e102de49b899b12f2121406280b6803f1b1441f8b07151e02b400f81c7095a0e5c193407d812a0cba03dc1bf02da030c0f3818f0362067c0d9807b0bf6019c31e858f00fa086a03dc0ad06421b8c6d98855055a0abc3f087951a1601ec17140c3853e1c0c0fc863d0ad216dc3428c33081a07bc19b8121007a030a14fc23503fa04fa0b6c71502da15a431e8300852f1c54150833b062a0a5a0b6c71508fe0a7c38a870102da0dc436c430188fe15cc2db868518661a54550840d03de0cdc090803d07960c02197c235027d0c9e193832d855a0abc171432b8e2a0a840f482330676378418a85b314350c9e26b80ad15250c8e0d9819f055602b42428bdf0d3d0c560b6839d07a90006000829486270d3c6814303865234ba17fc34f06b6074e0e983810252004a174cfb105810b9e0438936859b12144af400f859a003a172c24f05aa00fe2bb803e85b72c1c5478b91015a2d0210cc0bf0431009e0138023004a2d4444042c786262202138c27111190afe4c489bb136e0bec77b89ef04d625dc0bc894c827b02b471d813d0f0509ae196826a85730c240fe8c7118d2035c14b42b18092413455584348547381c4b242938092152c826427f82520dc41c0427992ce314449c426f92d6314449e4021857a38f41d28020829b104c5b3814c84db079c190820d033e017c0f9426583fa017c63841c193e60702131c34f06be13120acc4d9031a0a0c209856902b228041a5423b83ce0c8411d820d033e04bc0f94011890a1bac03488e70021097e1a78a1284af12140f387e10f2a1d6415581cb025e067c05683211a16160c16c400b890a002a12ac5db002508de1b88012845f0ccc33d40c98a0a032417242258ac2247c278827f06e9087623381348143086c0504017855a005a104c4c5098e106415f8ff28387070c0948640840f079411241fd80120cbc77f412f868204ba0f5c3a702b906b61918008830306040d640bb86fe02ea0e9c35d0005073e15884c48387048c0dd8753025506ee19f83510ade17ba0c3c34f030d06de2b68bb682ef)) (q (ReplayFast.packedGroup 6 0x6c40218d29206e1b8a021c54f059e12ac2c5404188fe06542a7869d055a0abc16482cb0082171c0f980430c16200c1fa836f03ce0c840cf84e70442025c4034043832a171c0f9808908fe153c0f880430bf6019c2bf88eb04da12b40f381b30fba29a41908a830426067c37684e7209a201c0e185010439010e171880280830b2c16482af055a1a742a78a9105c6182c5058252800b002c000818f032a153c0d88043000a182c0d582d10f2e1e445178755093e1632002c0430002002c0c78005032a171c044854f036207c40208045016e079c250803b1b66072c0408066808b06c43aa884f0f221b8c2c082d0808302240ca854f03e206cc11f848514d221843dd87630fd6202403480910082093408e81e70c760d9c375850104ce3f042d8819f096634ba021c001001606540c780050b8e07cc23f854f0362010c30581ab1aae215440087950b1a0b641fa80ad033e139c6114043800206c415581cb055e0ab434e800b032a063c00285c703e60b8c0218221033e02b425687e70fc21e6c42a804505b1010e34e8089032a06cc53482af055a1a740f98089031e07c4171836f03ce010c25687e10499010e23f80ad0086067a002c089032a06c40c78005015206c4059854f036207c405b81e701921224243809902aa299c0d1880910be0b4454a8795049903262a787bb0eb2202442f80c584222a5410940b78e2a0d7c7df40a98362063c05480b38c1606ac29540a9831e06c415782ad000a0b8c0d882ab039604cc040c6df00f30d7c189804e800b06cc2428089032a153c0f88a69007e1fac404885f00d223dc07e8005047e21541a44005890a153c0f882ab055a0abc0f6827b097200141fb82b503521f8c685403f8ffe2a3c55b8a670f76355c15782e3010212b200cc5c50d822114406883d15062a5441f8ab7003100060848000803f048c1e281c2800f127401d4001800213640058007003e272401f8a2708fe0ac403c40018016001c00f89c9007e289c23f89c10002010e27380568003266c268893710de0ca441f883d151e2adc5838a031a16010c2ac855b0001010e49b899b151e342c2688485160e239c3dd8979055a0abc14a83d707b2122c25c8501017e02840f08fdf053e262c161819d06c100fe44c803f133602cc26b893700861b0c42080a880f7136403d40b391321b04420807901530d7c1898fc102da25e203cc34d009f0d3c1af84d908fe3efc2a183810e2a052201fc9c1113212142688b0d107e2a3c55b8b07007e15642ad8079126e010c124804f049e1f1c1fc84ac80f32c3441f8b07156e121419488c700030924000403f890a2c3441e8a0309a22a0c0348845101a27045348899007e01645b6863b002216aa02cc4d1090a238c15782ad11ce2c3441f8059056a37ca01fc4d1090a238c15782ad11ce2c3441e8a03150601a4422880d138229a4463829507ae0f6424580a704d216b42808ec30cbe073417c80a1048207ec06a401f8016007c01f80a90b8a174c03c40a98016001c00f803f008602a44e8854f115a1b0c41f87ff156e299c6ab8085038e1eec15582af13060b8c0108d770b1502a6021800b0d8620fc422883d10821ffc55b8a67101a2a0c50e80ed1aae059403c854f208e2a54072824d061a1dec54481db17de0ffc82689471c26251203cc4e708fe0ac44a8403f800e007c02184e708fe002c01f8a2700af01248268807086a10241fe4043805206b201fc03f115a27444d2854f09a240ec007c83f14ce003a01fc4e708fe1b0c41f8845107a21043ff8ab714ce203454180ed1aae059401f854f152a003c12684d100c6252438a81731bc208c4403403f89ce11fc4a8899d0092291c1e9824d1bc2263200fc007001606fc01f8043012a007c2e28939032e25ea00fc01f115a27444a089830a9e135c05682ab20762a4c41f8489090e128c53381550356026200fc0570d8620fc422883d0ffe2adc4068a83143a03b46ab8a89003e135c49c854f152a0c32021c043115a27444a085c50652135c00f404389b201e451385c51272135c3b788470ece0d3c131813d069a2a1c4fb840b081e02fc06f80130606064414c8043040d01e616f847f00ae07f417488eb1bc217ec30e872110be1ba428083d080af1b0c41f8845107a21043ff8ab714ce203454180ed1aae059400f84d7127224a42a78a95208e225c126877b125e076c5ab8de0807f08d401f88ad13a225042e28329003d00fe11a803f0b8a24e44ce83290232121441f8a8f156e0b6c6858d57065900fe360883f108a20f43ff8ab7101a2a0c50180ed1aae007c19480791272121453480690619007e360883f156e355c533800f0a9e007c49c400f8d8220fc55b8d57010a071c47182af05c6003c349400792ca25bc00582a312ce00fc0df8007012a1b0c41f883d150602a402b84d908fe25bc1af8fc1201e13f4375861d030d015e3ff82a32036259417e8057094a161a054c00b0546406c04a86c3108a20344b3883d15062a54423876712ca20fc55b895b007e220449584d700ae02a40fd80b312ba29b46ab80411f5e0c32059cde911d502a600582a3012a1b0c422880d107e1ffc26c847f12ce406c4b2804b068a2e3c1ff861d085a1b7c1fa8e430bf62822003c4d9000e01ee06d813c800f136449584d700ae001c2418263027a0cfc20580b2800f) (q (ReplayFast.packedGroup 6 0x2db4503894512e60cc42e68a4704920162062c83f151e09c4420883d130a018c4a3897100fa17341bb40b98bb6004c1b8816b01ae07aa05bc47f0c1e04dc72b801306e202bc11a86c50167007c1a6883f10822a3c13880b303420df4759821b03a502ce1a68985125e342c1fa8a6f0d4a074a057c47f02b502b600f834d06be0d3c1c040a588aa090a01bc73915d1006e0bf896306de26244df8895014a000401b86c5186e20fc41e884910822c1c5418737005608445038385003626642718a4701de01b607e80830ed200c40b1401b869e1584056806d06f20d3409480af00360eb201bc11b04c20d3c01b40a582fe26fc1b780b3000215d433489b712c622544c4894d04d602942e6883f108a20f44248977156e2c1c4068a830e6e1b8c5b68a07063a26e419880ad034a09244cc8361152a0162056c01f015902ce0bf89bf03f60dbc4db8963112a262405986c5186e20fc422883d1092210455b8817101a2a0c39b802b03420c7c5b68a0706fa02dc51189b91cf2155c682835705de07443ba845515ea17840c281da816f258c1a686c5107a280c41f8b07156e30dc44a80010aea19a42ec801f06623acc2ed80ad0492091c10d81d31332138c54f89f30a0212d415681ec8167262444a817912ee001e0038310815b0d342ed82fe8153071c0eb8af4814b07541b2409792d23dbc0d0898e8103003c00f807f04a901961c98065082a2af203fc33f0209019615e87d506323de200cc33f0ad207a44fb8019062e125400983a51b0d00b61a6802c80bf066c33d4057867e003c016c14f005900ae4c4897707060842014ca83070629b43758ae5028a12c40664019857a04a40708379074e052c0ae400f869a09fa005c383024d00162b4863d0be211fc0ab40018002001400581090471002e002817f00160254184800503620004007828303d21b2c11d400f8016003c0028001047606c2007c005012a063c00081c5037e285442a88010056025418481b103e63e6c1a686cb057a077451581ef0435002e0848001000a07140058283011206c40c78a1510aa1e540078055036605d412b400f831e0714141885110be285442a87950f3e07c402a81b3090a29d401581cb05560e2c1c88759023a15dc0e0400b800a02240c78001038a18140d881f100161ecc413885f001e079c29581ab0122294c5038018801f002c42f88270f3e0014044818f0002071430281b103e2285442a8029001e072c155838b0722024400c400f800a063c0d88001001e0712014c1ab1ac1006608e80e708a234aa007ca1510aa00ac1ee81f2801700140c7800110a20712002c001000a00640848fe6800b00644da801912c60014007812c800b000400c8963001600142e789ba8017098408d8087112a002a00cc001037e0dbc014889912ca27144c581ad003206344e086c3108a20f4420810904b220ac4068a8304220c7c8128b6d06b201161098091152a114400e87770ab635ac0ed401984b22714022828300ae1dbc6f8801880af262c4e28899107e20f44208ab7150608441b98d090426056453a899a808b262c44c86c3107e20f44208ab71506084418f83731a12084c4bc858f14ea0d3c4cd402980020dbc0148109031a29440d686c3107e211441e88410ffe203454180ed008a29341cf4045956e355c4c889db139a153c0624029821200041b78029035a011414185cf132222944ed8057025e021c4bf80350a3e0c7a02bc5cf127a0c140568c370b021e0a022c1ad000a0114526805500c501162688055134100a61b78029061202540fe80b918e100a60008a3312d5009e03288af045d0066173899a801f0254015807e80030064000817e800b1b1441f8b07156e355c00287ff004e003a002c69b0009006600089b5000200a4096809512c601fc02281090031011613081690235006600089bf00520c24000812d012a258c03f80450652225449a89b702d2153c2718019133101161598232805300044da800112c60dbc0148045021226fa022c895131205944a6817912ee00fe253803a8053042400086c5107e2c1c55b8963007e355c0148f2d000a0494007403f80020dbc362883f160e2adc4b181bf0dc6355c17e88f3007e001454f8998807f1b1441f8a8f11e609c455b8d57108220f434d800f050a0484061400f801e1b12014c6c5107e1a6c34e8125007d002e0b2894c800b15542a982e4800311fc0148095000a133c000800b03620dbc0f3820d064207cc022819e8053042400580050002063c0ca854f005206c425382d30f22126c3aa40438542378438a833b062a088c0f281e11a7604c43f88df8805300040058195031e001401485c703e606c415581cb08fe133c02180458042015a021c235069a01e2014c4a5032a153c6a881b1032a153c25382ab0396133c033860b008600a40f3804514e2162a022c47f011206542a781f1033a06a40f9805f009241341a08227100e0ffc0e6844b0b5a202c126404380ce1b7c15581cb00f208d2020c19f06420efa002c1b5001600040ca81b1031e001418480950082010c2418485036613641af8a8704c604f4647840b081e067c06f80130642339c1cd81e68087025418481b10086153c3aa87910b8e07cc0228d290b060b5a022c0a5015a067c2738049209a088408983ff036602fc1b140438a9e1d543c8884f0ffa) (ReplayFast.packedGroup 6 0x6e4df807506de04b400d4077800a26ea03ac36f072901c636f861280df1b7c1a7835f0271019e62c80f080cb023420985170be9014e68880530c3a1404542405f8ac234442098eab0cb616f429481cd0bf63c0c07a8219120501660bd8d110826138459286590a52274a029c41316ce0974038401f9a120144073801e804b187478b800f8da2027c10d800e8047008c0128aad1109012e02886250dd2051c3d4804a809b039404c8773002e2a7c2ad824f035e0b52020c9fd107e2adc684883d150621144158b0700a5007657c85c90c4a2a140a389fd107e2adc684883d15062114406882b160e0134155838918fe090c02081d50039014e1558c7f00810136442804d00a33424048404d828e1ea43fa81890719012e013838c808722fc4fe8950808317243128391003d003e007807f0025007e048829100bd006e00289df0d8a20fc5478271156e20f45418845105632544cc89bb05f6138c684802701e1001600280950036167c00f80410362079c15b820d06421c040f9820f04ee067a020c005003e025400d82bd0571007e025801b000a025414b82c1003e3ec41cc81b0803f001404a801b0096007c000401b809a06c40028041008601340d8804b000a02541b7820d003607ca026c005009a0dbc0fe404d8086012c002809506de006c638404b809605fa021c005012a013402981b1008608340f381f3064200840cf40438362001404a8051033e0c9402181f280a70014026804f012a01441748043800211fc26c88eb00ca010c2c8842a809f025413281ad00a50136025804d009606c400280951c2608341ca81f2809b06c40208004809700141b7812c800b0424002403f8ac22c844fc834117ea311200fc71502e60cf4441801f00ee064a00fc5610e02004c2dc8c7908fa07bc20b868d01a614ec0588110801b0e9c006401b88fe02bc8268049068211bc115805b02de0542003c2bd150e03841d3888f0fe1001600080070036007c000836f02520dc41a68561001e04d410d83f10742183c06e8004803f01342b0801f0ae6013a00fc47f007e012c0e4801e807f00fc1a68e4706da02ec0f180a0809b01340b5837108fe0812027c2170435013623f84e709de007e2b08573003d00fe1d88012803f158411482c48023291c1264007803600041a6800703e206c4044819506de079c00881b3090a0c440e582bd003e0774033828b0aae1b8c42a8857109e08fc40d8a83055a03cc52a81030dd603fc116837d048235e41b5401f869a158c307801f026e03241258013006f3acc10d800e8023001c1b781e7032a02241a6801b095e0d7c1a780ad03ba019c14585570dc6004442b87b310be206c50386eb0dd217741c280a48023205c1d485dc800f006c0008575000e2744456896f06de265400889a508d613446f88c37107e211441e8849160e20345018737006e275c2ab860305760d5c68988e70ebe1dc439882ad055e005c20080a31bea0514065850906c229ac2e681ae806f17ec1a685750cd217642b1813703160324198835100260904397837100b60df421280a0802326544b7801b00020d7c1a78011107e1b143b7826b099e25044ac847f0626403c826853b081e016c14e81bd0d22096c13e817680230d3c1af834d0702007c4eb8079160e25bc4c1838f0556128468940078036001c44089670022257c16684d11be220f44248a8314061cdc034836f12ba2db40778c370c061cbc4b4837d09fa007c05980808023001c4b3801b06be0dbc4ae80ad1bda25a400886c5170a133c495847f062613f401b40118aae25741a7835f095e220441f8845107a205c4068a8316da1bac3748b4506fa13f41c382bd076a090c026845508ae17742f08af5057606141704007803600041b78059000e004444e89cb131a26742688df1186e20f44208603148e084c0d040118aea19a4008804f0d8a0314267803f0469013e41f8845107a21244208a8f156e2c1c40b880d15061cdc13886e316da281c027862f1a0a30641ab83af0f0e031a027c21f133e0cc40278a47010603ac19a401191122614031898f090a37c42ab862f14d220fc422883d153e2adc4068a8314060ab41578d050022021403a8af4807f11fc057904d06da11bc807820100b5001e1b7834d0036001c4c6889d06be01bc362876f12720c4c01f897a80df2274420831f00f225ea027c93b0662091c1b040078002006c1b78059069a01bc36186c50ede1734054804f09b211fc1a7835f069a0c4c8078007006e0e0c04b8944800f2284003897c8153136423f834f06be0d344978947201e025e8268153081e102c5ea805b03ee06f4094812b0026159c0ef406f80360dbc02c84af069a01e441f8ab710921cdc41e8a83108a203440b8b0710823c1403786e316da281c049831b0486025c373845508ae155c682835701f61782037c83d15063c1441f8ab7143a2114406888912e2263c77382ab00de341468981d10152021202cc36f069a006c00085630c1e007c09b80ad0192004c02c899d113a26346f888410342003c1be80b39d66086a02cc01b00020dbc05685750c1e04dc1a685630192007c33480b7018a016405940c98c860d1a059c60f026e004c1b880b280b303142ec80eb01720162062c6c31be217344a44059907e20f44248841151e2adc5838a830e6e09c4062831f0dc6)))) (q (q (ReplayFast.packedGroup 6 0x154175400d869e0424001836f035a00042b086c3107e2adc37185fb00321c9415e834d002a27dc00981f9001a00b400889d680330dbc0d68005069e042400889da80130024002836f035a26444448109132a00644c280631be220fc41e8841156e342403e401986de000c02a898880130dbc0018005132200642ea8947001204bc628892e80330dbc00c8971035a0014361883f156e26444448051107a28745418845105600040018109132a0e445448161003e26140fd834f01c500661b781ad000a1b0c41f8ab7132222240288d09107a280c54188451056000c084899500322614031848500d2262407880e7115e1bac79d867506fa263c2fd802d025200da00cc36f021226540d68017869e004200ac34f0212000c00280190449004e1a7804707460e941ad4011800600042b085df00a50026002836f1322000c0d680010ac20aa434e82ab12e200242ea8947123e07a44fc803f13f62fd418383ff046a261405f8df480130dbc4448005035a1b0c41f8ab713223424028883d14062a0c422882b0d3a04244ca8009130a018c03480f101ce009a004c2af055a0dbc4448005035a1b0c41f8ab71322342404c815507ae0aa4002836f0d8620fc55b899100021c944c780211311000e084836f001207c40d881e7032a02240158009011200140e281950c4a08e41b781e70362006c0018309041a0c840f9819f04e6012427381150022213c54186eb06fa0af404d811702de016c0de8ace80230dbc00286e30bf609142b1813701720fbc02e40038012022400281c5032a189411c836f03ce07c400d81f5000606cc008801310ae213c4158a8314a6041c53a800701fa1f5c23b80910c120a3433c40138012022400d819506de00140e2862503ce0d3411c81f10dc6342402885fb048a19c43378007026e158c04e886510ce10dc39b83bb0426100c281845c802300240d98089000a07140ca862506de079c0d881f100222154427879510162a0c0538a53020e29d40858017047e0b4c2ad80ab02a90046004836f03ce065400281c501120d640d98625181206c40f880510132001c43087951016029c00b823f0ab60a9a003ca53020e29d408e4003857a00140e2862506de079c0d8800310aa213c42c879510162a0c39b86e90dd6281c280837d0022023c71e84d9033e001c1b08541033a11e4009810f1d1a131405e840b1eb2037a008c00506de071431286e903ce294c0d884af00f6090c0cf8a950d362cc2001c0050dc609141a6835f069e00841a88002801300141b78009051200042ba801512de27444ed88ad132a260c2e48e41055620fc422883d1092022c5f98ab71056203450e87371a121b8c0ec80110132024460e8771023a06bc0ea81431ad500561b780090512001403a8025006226344448971196200744fe8015008100c6012800906de0a2403a80010aea00c444e897b1ec200a6155831f007634843ca87a1108202ac0058a370d8a00a43d8403186de0a2431285c91c820d6457c8a85107e21141c18385156e2c1c415880d110a026404881d10dc61dc40d385a91ad6060c6af401d86de0a2400e898c804b00241b7828900ea00144e688a5132225fc01c83110076210424e86c48013006c002836f00120bcc4b789d113b622b44ca8001149a1724720883f108a212455b8b07101a1cdc68486e30bf63ba415e8563002204dc04c818b06a200844d280a7009a005c68082a680431b7c2b1835f00de0bfc05080710372317a008c0910429002600d800506de004402782f7035a00244af888105ba25ac66582cd09a22c341ac8a69107a2a0c080401185be009401080430a7a0094021836f107e20f44208ab71a1200c444e898d00222672018c83f156e342441e8a83108a20344158b07108218942e48af90dd200c43718b6d0126014412681a70095010e002836f139a22944c88ec7134200d45348df1186e20fc41e884910822c1c5418737049a29545b6806c804b00141b7888105ba259c4ae896b19961b0c1ac8af9070a211441e882b101a2a0c022402186de00940108043107e211441e884910822adc4158a830e6e342403b889d131a25441088a0700a20a3c2ea821301ce114433d4077907e2adc684883d15062114406882b160e18942e48af900ee1b8c049821308a2012e54a8d6b009501de16f80308043009400d836f00ee27f44c68021170a24e203bc1fb004a00042ba801b06de20fc55b8b071a1201dc44e898d004209e404c8939055a1dc40d7836080ef20fc55b8d09107a2a0c422880d160e07ec16f85c915f200c4371809304262a54025c2871abd00c657c85c906de20fc55b8d09107a2a0c422882b1112012a012c01b000a273401286c5060a00842ae4025800a0dbc4c888a5139a00042ba801b107e211441e884910822adc5838817101a2a0c39b82110dc62db4503837d00f60af449e802506c200c437482470f0e03f406383308057072c18884a10075006e0bf8005137e0dbc096801b112a0afc420802a80eb0dbc002896709fa2be44b5403986de001471882111321006e00d89bf136e258c130836f025a1b144238767019e20f45418845101a20fc55b884100ee34242e48989126a3484126869b1529006e00d89bf000a253401c836f025a0014361883f108a210455b882b00ee342444a8989192a35ac542844f0499) (ReplayFast.packedGroup 5 0x4244b7800512d60dbc4ae88810022257c1668df109a220f462c8a8314a603c2008c009000600141b78109000225ac00885d5128615844b7895d13f6344404384fd0c3a24ac08f86ea80230024008895f000a25ac084896f06de2574361883d1506294c44082cd09a2019a008c36f00122574002896b0022250c147810912de1b0c41e8a8314a6212439b84af002613f457286ed0782385c12140138012042400b896e80230014004896b021225bc1b7895d0d8620f45418a53107e2adc4208001110200444af8a5514ea047400984fd05d9004e002836f001225ac084896f14ea25744408003123e18743758d09042500460018009000a0dbc084800112d625bc4ae86c3107a2a0c52984af002a13f43758ae50dda187427d8c79036e398c09d8242801b0af448f81e913f22fd41ff80c080130dbc0d680050012003400c80111462004c2ea8109134a260c2688df111ce30dc41f8b07050e2e5a009c109000a0dbc0d686c3107e2adc37185fb160e0044006800303ea26fc4c18ee9055600b482d8371209d004600c800d00120dbc0d680110026006c3d9883f10be1b1403583830dd619b41dd401b803200340048b0700360064008836f156e06b40068b0700463424362883d1082030a00dc06b094e0c2a009c0130033006c00c800d0012000c1b781ad00021584209801d0d8a22fc26781cf1402256402c8b85125100760018561082616f4002883f107a2adc50e86e30bf603d406c805f005d006e00c8003001a00241b781ad0002158468884130c3a16f40e6801b0baa00744bb8065128900761558b4e80370dbc0d68001000634442b084130b7a09f400c86c3107e0d3402a8ab705fe1c944dc4019801a0004001800512fe006415589db00b209ba00cc6e5001a00241b781ad000215d4001859f000a2294718802912fd003600281090032006c006825112b100361b781ad000a003400d8033108220f400c8009002217544a4887d09a2291c62c824c80370d3415e800d0212000c0008561000a247c0f489f917ea0c1c05a836b05ea0dd442685eb02690046004836f035a001445289a1006a37c461b883f107a21244208b071506291c39b801080330034084836f035a000c00286c3107e2adc37185fb002626fc774802d00ae04a41d380b2802704241b781ad000a1b0c41f8ab70012004c68486e30bf62c1c04988490e6e20f45418845105621040008003140e014412680e7148e11444cc82a51ad6015c4a480dd0435004e002836f001206b4361883f156e1b8c583809310921cdc41e8a831082276c4d08035148e00461088a07049a0e14036400d80060004002800d002a)) (q (ReplayFast.packedGroup 3 0x4740288857105603e43ed82bd000600443748501001e091423b8678801f0af4007849502520574759836b007a086c2f583fb0405004600480050c3a003c039400d800215d4004800b03661b9400281c506de079c0d881f10006167c0e5823d04221e543d081271b6a1ecc3d88ab71506342453a8a5300c1001e0018561001206cc00281c506de079c0f88b210c3a00fc11a8485001a1fac3f68ab710c20144003400b8dca0dbc00481e7036207c4001859f0022072c11e8365042207343ca80010aea3a9c005861d0331004600482730006000415e814d0d1605fa004c003000a0dbc004809518e204bc0fe40098012) (q (ReplayFast.packedGroup 2 0x240e2836f03ce000c0058001001a001c0f98273051e05fc008885f10ce2adc39b86e307760f0c2fd824506fa057c0168371001d00461b7800903ce002c002800d04e60004003817f038a07cc14781b303e2295453a8a53023a014442c873707760f0c1be815f000a0dbc00481c503e2079c5298a5514ea) (ReplayFast.packedGroup 0 0xa3d000a0dbc0018009036208ec00483b7000a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h46 h58 h59 h61 h62 h64 h93 h94 h100 h102 h106 h116 h123 h126
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,Z955,Z1760,(R u62 Z2758 62)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3907,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,(R Z2061 u102 102),Z2888⟩,⟨⟨Z559,Z3989,Z559,Z559⟩,(R Z1371 u123 123),Z2382,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z800 1),Z4074,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1540,Z2554,Z3510⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,(R u100 Z1827 100),Z2808⟩,⟨⟨(R u65 Z409 65),Z3929,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1207,(R u46 (R u42 Z2124 42) 46),(R u121 Z2931 121)⟩,⟨⟨(R u93 Z612 93),Z4009,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1387,Z2421,Z3318⟩,⟨⟨Z849,Z4128,Z849,Z849⟩,Z1569,Z2601,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1890,Z2835⟩,⟨⟨Z478,Z3947,Z478,Z478⟩,(R u121 Z1258 121),Z2209,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4031,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,(R Z2482 u110 110),Z3372⟩,⟨⟨Z889,Z4147,Z889,Z889⟩,(R Z1612 u64 64),(R Z2646 u123 123),Z3629⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3883,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u71 Z1991 71),Z2855⟩,⟨⟨Z519,Z3969,Z519,Z519⟩,Z1327,(R u100 Z2258 100),(R u121 (R u93 Z3150 93) 121)⟩,⟨⟨Z745,(R Z4054 u45 45),Z745,Z745⟩,(R u94 (R u93 Z1456 93) 94),(R u121 Z2516 121),Z3427⟩,⟨Z926,Z1661,(R Z2726 u61 61),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z960,(R u100 Z1773 100),(R u62 Z2768 62)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3913,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1174,(R u57 (R u42 Z2074 42) 57),Z2900⟩,⟨⟨Z569,(R Z3997 u45 45),Z569,Z569⟩,Z1375,(R (R Z2406 u45 45) u48 48),Z3298⟩,⟨⟨(R u1 Z809 1),(R Z4094 u48 48),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1552,(R Z2563 u58 58),Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3828,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1002 u116 116),(R u100 Z1836 100),Z2813⟩,⟨⟨(R u42 Z425 42),Z3933,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1216,(R u42 Z2132 42),(R u121 Z2939 121)⟩,⟨⟨(R u93 Z622 93),Z4015,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1391,Z2427,Z3322⟩,⟨⟨Z860,(R Z4133 u45 45),Z860,Z860⟩,(R u93 Z1573 93),(R Z2615 u59 59),Z3608⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3864,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1086 70),(R (R Z1901 u69 69) u102 102),Z2839⟩,⟨⟨Z493,Z3953,Z493,Z493⟩,Z1271,(R Z2220 u123 123),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4038,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,Z2486,Z3378⟩,⟨⟨Z896,Z4152,Z896,Z896⟩,(R u94 Z1617 94),Z2652,Z3642⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3895,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u71 Z1999 71),Z2859⟩,⟨⟨Z526,Z3973,Z526,Z526⟩,(R Z1344 u59 59),Z2268,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z771,Z4058,Z771,Z771⟩,(R u93 Z1468 93),(R u121 Z2525 121),Z3469⟩,⟨Z933,(R u65 Z1676 65),Z2736,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,Z975,(R u100 Z1778 100),Z2783⟩,⟨⟨(R u1 Z370 1),(R Z3921 u45 45),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1184,(R u121 Z2104 121),(R Z2908 u116 116)⟩,⟨⟨Z576,Z4001,Z576,Z576⟩,Z1379,Z2412,Z3308⟩,⟨⟨(R u65 Z828 65),Z4098,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1560 u29 29),Z2586,Z3563⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,(R u93 Z1032 93),(R (R u100 Z1849 100) u116 116),Z2818⟩,⟨⟨Z448,Z3939,Z448,Z448⟩,(R u57 Z1231 57),Z2177,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z664 70),Z4022,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,Z2434,Z3333⟩,⟨⟨Z870,(R Z4137 u45 45),Z870,Z870⟩,Z1579,(R Z2620 u59 59),Z3614⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3874,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u94 (R u70 Z1097 70) 94),(R u7 Z1968 7),Z2844⟩,⟨⟨Z501,(R Z3961 u45 45),Z501,Z501⟩,(R (R Z1291 u30 30) u58 58),(R u42 Z2226 42),(R Z3101 u123 123)⟩,⟨⟨(R u71 Z723 71),Z4042,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,(R u57 Z2493 57),Z3385⟩,⟨⟨Z903,Z4157,Z903,Z903⟩,(R u94 Z1629 94),Z2660,Z3665⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3899,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u71 Z2004 71),Z2872⟩,⟨⟨Z530,Z3979,Z530,Z530⟩,(R Z1348 u59 59),Z2317,Z3245⟩,⟨⟨Z781,Z4064,Z781,Z781⟩,(R u94 (R u93 Z1510 93) 94),(R u121 Z2532 121),Z3491⟩,⟨Z942,(R u65 Z1684 65),Z2748,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,Z1786,(R (R Z2804 u102 102) u126 126)⟩,⟨⟨(R u65 Z396 65),Z3925,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R Z2112 u106 106),(R u57 Z2926 57)⟩,⟨⟨Z580,Z4005,Z580,Z580⟩,Z1383,Z2416,(R Z3313 u126 126)⟩,⟨⟨(R u65 Z837 65),(R Z4124 u48 48),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u93 Z1564 93),(R Z2591 u116 116),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,Z1864,Z2823⟩,⟨⟨(R Z469 u106 106),Z3943,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u121 Z1251 121),(R Z2194 u59 59),(R u121 Z2976 121)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4026,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1405,Z2469,Z3341⟩,⟨⟨Z878,(R Z4142 u48 48),Z878,Z878⟩,(R Z1608 u30 30),(R (R Z2642 u116 116) u123 123),Z3619⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3879,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u94 (R u70 Z1103 70) 94),(R u7 Z1977 7),Z2849⟩,⟨⟨Z507,Z3965,Z507,Z507⟩,(R (R Z1295 u30 30) u58 58),(R u100 Z2254 100),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z730 71),Z4047,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R u57 Z2502 57),Z3410⟩,⟨⟨Z916,Z4162,Z916,Z916⟩,(R u1 Z1644 1),Z2700,Z3690⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3903,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R u100 Z2042 100),(R Z2883 u64 64)⟩,⟨⟨Z551,Z3983,Z551,Z551⟩,Z1356,(R Z2325 u110 110),(R Z3258 u123 123)⟩,⟨⟨Z789,Z4070,Z789,Z789⟩,(R u94 Z1519 94),Z2547,Z3501⟩,⟨Z950,(R (R Z1716 u36 36) u38 38),Z2752,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,Z956,Z1763,(R u62 Z2762 62)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3908,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,Z2064,Z2889⟩,⟨⟨Z560,Z3990,Z560,Z560⟩,(R Z1372 u123 123),Z2399,Z3295⟩,⟨⟨(R u1 Z802 1),Z4076,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1541,Z2557,Z3512⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3823,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z999 u116 116),(R u100 Z1829 100),Z2809⟩,⟨⟨Z417,Z3930,Z417,Z417⟩,Z1210,(R u42 Z2126 42),(R u121 Z2932 121)⟩,⟨⟨(R u93 Z616 93),Z4010,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1388,Z2422,Z3319⟩,⟨⟨Z854,Z4129,Z854,Z854⟩,Z1570,Z2606,Z3577⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R u6 Z1069 6),Z1892,Z2836⟩,⟨⟨Z481,Z3948,Z481,Z481⟩,(R u121 (R u93 Z1260 93) 121),Z2214,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4032,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,(R Z2483 u110 110),Z3373⟩,⟨⟨Z892,Z4148,Z892,Z892⟩,(R (R Z1613 u30 30) u64 64),Z2648,Z3633⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3884,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),(R u71 Z1993 71),Z2856⟩,⟨⟨Z521,Z3970,Z521,Z521⟩,Z1334,Z2259,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z761 u14 14) u48 48),(R Z4055 u48 48),(R (R Z761 u14 14) u48 48),(R (R Z761 u14 14) u48 48)⟩,(R u94 (R u93 Z1457 93) 94),(R u121 Z2519 121),Z3433⟩,⟨Z928,(R u65 Z1670 65),Z2728,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u100 Z1774 100),(R u62 Z2771 62)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3914,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1176,(R u57 Z2078 57),Z2901⟩,⟨⟨Z570,(R Z3998 u45 45),Z570,Z570⟩,Z1376,Z2409,Z3299⟩,⟨⟨(R u65 Z821 65),Z4095,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,(R Z2565 u58 58),Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3829,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1003 u116 116),(R (R u100 Z1846 100) u116 116),Z2814⟩,⟨⟨(R u42 Z431 42),Z3934,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u57 Z1220 57),(R u46 (R u42 Z2135 42) 46),(R u121 Z2940 121)⟩,⟨⟨(R u93 Z625 93),Z4016,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1392,Z2430,Z3327⟩,⟨⟨Z863,(R Z4134 u45 45),Z863,Z863⟩,(R u93 Z1575 93),(R Z2616 u59 59),Z3610⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,(R u70 Z1089 70),Z1958,Z2840⟩,⟨⟨Z495,Z3954,Z495,Z495⟩,Z1272,(R Z2221 u123 123),Z3094⟩,⟨⟨(R u71 Z717 71),(R Z4039 u45 45),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,(R Z2487 u110 110),Z3380⟩,⟨⟨Z897,Z4153,Z897,Z897⟩,(R u94 Z1624 94),Z2654,Z3651⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z2863⟩,⟨⟨Z527,Z3974,Z527,Z527⟩,(R Z1345 u59 59),(R u100 Z2269 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z772,Z4059,Z772,Z772⟩,(R u93 Z1480 93),(R u121 Z2528 121),Z3470⟩,⟨Z935,(R u65 Z1679 65),Z2742,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,Z976,(R u100 Z1780 100),Z2786⟩,⟨⟨(R u1 Z376 1),(R Z3922 u45 45),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1186,(R u121 Z2106 121),Z2909⟩,⟨⟨Z577,Z4002,Z577,Z577⟩,Z1380,Z2413,Z3309⟩,⟨⟨(R u65 Z830 65),Z4099,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1561 93),(R Z2588 u116 116),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1037,(R (R u100 Z1850 100) u116 116),Z2819⟩,⟨⟨Z450,Z3940,Z450,Z450⟩,(R u57 Z1232 57),Z2188,(R u121 Z2944 121)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),(R Z4023 u45 45),(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1402,Z2466,Z3335⟩,⟨⟨Z871,(R Z4139 u45 45),Z871,Z871⟩,Z1585,Z2632,Z3615⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3875,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),(R u7 Z1971 7),Z2845⟩,⟨⟨Z503,(R Z3962 u45 45),Z503,Z503⟩,(R (R Z1292 u30 30) u58 58),(R u42 Z2227 42),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4043,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1418,(R u57 Z2496 57),Z3386⟩,⟨⟨Z905,Z4158,Z905,Z905⟩,Z1630,Z2662,Z3668⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3900,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),Z2005,(R Z2880 u64 64)⟩,⟨⟨Z534,Z3980,Z534,Z534⟩,Z1349,Z2320,Z3246⟩,⟨⟨Z784,Z4067,Z784,Z784⟩,(R u94 (R u93 Z1512 93) 94),Z2537,Z3495⟩,⟨Z945,Z1687,Z2749,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,Z983,Z1789,(R (R Z2805 u102 102) u126 126)⟩,⟨⟨(R u65 Z399 65),Z3926,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u46 (R u42 Z2118 42) 46),(R u57 Z2927 57)⟩,⟨⟨Z607,Z4006,Z607,Z607⟩,Z1384,Z2418,(R Z3314 u126 126)⟩,⟨⟨Z840,Z4125,Z840,Z840⟩,Z1565,Z2592,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u93 Z1045 93),(R (R (R Z1874 u5 5) u38 38) u45 45),Z2824⟩,⟨⟨(R Z472 u106 106),Z3944,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u121 Z1252 121),(R Z2196 u59 59),(R u121 Z2981 121)⟩,⟨⟨Z686,Z4027,Z686,Z686⟩,Z1406,Z2470,Z3351⟩,⟨⟨Z880,(R Z4143 u48 48),Z880,Z880⟩,(R (R Z1609 u30 30) u64 64),(R Z2643 u116 116),Z3620⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3880,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,Z1110,(R u7 Z1978 7),Z2850⟩,⟨⟨Z510,Z3966,Z510,Z510⟩,(R u94 Z1306 94),Z2255,(R u121 (R u93 Z3144 93) 121)⟩,⟨⟨(R u71 Z732 71),Z4048,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1422,(R u57 Z2503 57),Z3417⟩,⟨⟨Z919,Z4164,Z919,Z919⟩,(R u1 Z1647 1),Z2703,Z3696⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),(R u100 Z2043 100),(R Z2884 u64 64)⟩,⟨⟨Z552,Z3984,Z552,Z552⟩,Z1360,(R Z2326 u110 110),(R Z3259 u123 123)⟩,⟨⟨Z790,Z4071,Z790,Z790⟩,(R (R u94 Z1533 94) u126 126),Z2548,Z3505⟩,⟨Z951,(R u100 Z1722 100),Z2753,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,Z957,(R Z1768 u36 36),(R u62 Z2764 62)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3909,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1168,(R u57 (R u42 Z2067 42) 57),Z2893⟩,⟨⟨Z561,Z3995,Z561,Z561⟩,(R Z1373 u123 123),Z2401,Z3296⟩,⟨⟨(R u1 Z804 1),Z4092,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1543,Z2560,Z3515⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3826,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1000 u116 116),(R u100 Z1830 100),Z2811⟩,⟨⟨Z421,Z3931,Z421,Z421⟩,Z1212,(R u46 (R u42 Z2128 42) 46),(R u121 Z2933 121)⟩,⟨⟨(R u93 Z618 93),Z4013,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1389,Z2424,Z3320⟩,⟨⟨Z856,Z4131,Z856,Z856⟩,(R u93 Z1571 93),Z2607,Z3578⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3862,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1073 6),Z1895,Z2837⟩,⟨⟨Z484,Z3949,Z484,Z484⟩,(R u121 (R u93 Z1261 93) 121),(R Z2217 u123 123),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4033,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,(R Z2484 u110 110),Z3375⟩,⟨⟨Z894,Z4149,Z894,Z894⟩,(R u94 Z1614 94),Z2649,Z3635⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3885,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1124 7),(R u71 Z1994 71),Z2857⟩,⟨⟨Z522,Z3971,Z522,Z522⟩,Z1336,(R u100 Z2266 100),Z3211⟩,⟨⟨(R (R Z763 u14 14) u48 48),Z4056,(R (R Z763 u14 14) u48 48),(R (R Z763 u14 14) u48 48)⟩,(R u94 (R u93 Z1460 93) 94),(R u121 Z2522 121),Z3434⟩,⟨Z929,(R u65 Z1673 65),Z2729,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z973,(R u100 Z1775 100),(R Z2776 u38 38)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3919,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1178,(R u57 Z2080 57),(R Z2906 u116 116)⟩,⟨⟨Z574,(R Z3999 u48 48),Z574,Z574⟩,Z1377,Z2410,Z3300⟩,⟨⟨(R u65 Z824 65),Z4096,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1555 u29 29),(R Z2566 u58 58),Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,(R u100 Z1847 100),Z2815⟩,⟨⟨(R u42 Z437 42),Z3937,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u57 Z1225 57),(R (R u42 Z2141 42) u58 58),(R u121 Z2941 121)⟩,⟨⟨(R Z628 u69 69),Z4017,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1393,Z2432,Z3328⟩,⟨⟨Z866,(R Z4135 u45 45),Z866,Z866⟩,(R u93 Z1576 93),(R Z2618 u59 59),Z3611⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3868,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u94 (R u70 Z1091 70) 94),(R u7 Z1965 7),Z2841⟩,⟨⟨Z496,Z3959,Z496,Z496⟩,Z1277,(R Z2222 u123 123),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R u71 Z720 71),(R Z4040 u48 48),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,Z2488,Z3382⟩,⟨⟨Z898,Z4154,Z898,Z898⟩,(R u94 Z1626 94),Z2656,Z3661⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),(R u71 Z2002 71),Z2866⟩,⟨⟨Z528,Z3977,Z528,Z528⟩,(R Z1346 u59 59),Z2313,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z775,Z4060,Z775,Z775⟩,(R u94 (R u93 Z1508 93) 94),(R u121 Z2529 121),Z3472⟩,⟨Z937,(R u65 Z1681 65),Z2745,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,Z977,Z1783,Z2792⟩,⟨⟨(R u1 Z382 1),(R Z3923 u48 48),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1193,(R u121 Z2107 121),(R Z2910 u116 116)⟩,⟨⟨Z578,Z4003,Z578,Z578⟩,Z1381,Z2414,Z3310⟩,⟨⟨(R u65 Z832 65),Z4101,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u93 Z1562 93),(R Z2589 u116 116),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1039 93),(R (R u100 Z1851 100) u116 116),Z2820⟩,⟨⟨Z453,Z3941,Z453,Z453⟩,(R u121 Z1246 121),(R Z2191 u59 59),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u70 Z670 70),(R Z4024 u48 48),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2467,Z3337⟩,⟨⟨Z873,(R Z4140 u48 48),Z873,Z873⟩,Z1587,Z2639,Z3616⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3876,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u94 (R u70 Z1100 70) 94),(R u7 Z1973 7),Z2846⟩,⟨⟨Z504,(R Z3963 u48 48),Z504,Z504⟩,(R Z1293 u58 58),Z2233,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u71 Z727 71),Z4044,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,(R u57 Z2497 57),Z3388⟩,⟨⟨Z907,Z4159,Z907,Z907⟩,Z1638,Z2665,Z3686⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3901,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z2011,(R Z2881 u64 64)⟩,⟨⟨Z537,Z3981,Z537,Z537⟩,Z1350,(R Z2323 u110 110),Z3247⟩,⟨⟨Z786,(R Z4068 u45 45),Z786,Z786⟩,(R u94 (R u93 Z1513 93) 94),Z2541,Z3498⟩,⟨Z947,Z1693,Z2750,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3810,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z991,Z1798,Z2806⟩,⟨⟨(R u65 Z403 65),Z3927,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1202,(R u42 Z2121 42),(R u57 Z2928 57)⟩,⟨⟨(R u93 Z609 93),Z4007,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1385,Z2419,(R Z3316 u126 126)⟩,⟨⟨Z845,Z4126,Z845,Z845⟩,Z1566,(R Z2593 u116 116),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u93 Z1048 93),(R (R (R Z1876 u5 5) u38 38) u45 45),Z2833⟩,⟨⟨(R Z473 u106 106),Z3945,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u121 (R u93 Z1255 93) 121),Z2201,(R (R Z2998 u106 106) u126 126)⟩,⟨⟨(R u7 Z691 7),Z4028,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1407,Z2471,Z3352⟩,⟨⟨Z884,(R Z4144 u48 48),Z884,Z884⟩,(R (R Z1610 u30 30) u64 64),(R (R Z2644 u116 116) u123 123),Z3621⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3881,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),Z1979,Z2853⟩,⟨⟨Z512,Z3967,Z512,Z512⟩,Z1319,Z2256,(R u121 Z3148 121)⟩,⟨⟨Z735,Z4050,Z735,Z735⟩,Z1424,(R u57 Z2505 57),Z3422⟩,⟨⟨Z921,Z4166,Z921,Z921⟩,(R u1 Z1650 1),(R Z2721 u61 61),Z3707⟩⟩,⟨⟨⟨Z315,Z3905,Z315,Z315⟩,(R u71 Z1155 71),Z2045,(R Z2885 u64 64)⟩,⟨⟨Z553,Z3985,Z553,Z553⟩,Z1365,(R Z2327 u110 110),(R Z3260 u123 123)⟩,⟨⟨Z792,Z4072,Z792,Z792⟩,Z1534,Z2551,Z3508⟩,⟨Z952,(R (R Z1744 u102 102) u106 106),Z2754,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,Z958,(R Z1769 u36 36),Z2766⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3910,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1172,(R u57 (R u42 Z2072 42) 57),Z2899⟩,⟨⟨Z563,Z3996,Z563,Z563⟩,(R Z1374 u123 123),(R (R Z2404 u45 45) u48 48),Z3297⟩,⟨⟨(R u1 Z806 1),(R Z4093 u45 45),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1544,(R Z2562 u58 58),Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3827,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1001 u116 116),(R u100 Z1832 100),Z2812⟩,⟨⟨Z424,Z3932,Z424,Z424⟩,Z1213,(R u46 (R u42 Z2130 42) 46),(R u121 Z2934 121)⟩,⟨⟨Z619,Z4014,Z619,Z619⟩,Z1390,Z2425,Z3321⟩,⟨⟨Z858,(R (R Z4132 u45 45) u48 48),Z858,Z858⟩,(R u93 Z1572 93),Z2613,Z3579⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3863,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u6 Z1076 6),(R (R Z1900 u69 69) u102 102),Z2838⟩,⟨⟨Z490,Z3950,Z490,Z490⟩,Z1269,(R Z2219 u123 123),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u7 Z706 7),Z4035,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,(R Z2485 u110 110),Z3376⟩,⟨⟨Z895,Z4150,Z895,Z895⟩,(R u94 Z1616 94),Z2651,Z3641⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3886,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u71 Z1997 71),Z2858⟩,⟨⟨Z525,Z3972,Z525,Z525⟩,Z1339,(R u100 Z2267 100),Z3231⟩,⟨⟨Z769,Z4057,Z769,Z769⟩,(R u94 (R u93 Z1462 93) 94),(R u121 Z2523 121),Z3437⟩,⟨Z931,(R u65 Z1675 65),Z2730,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,Z974,(R u100 Z1777 100),Z2780⟩,⟨⟨Z368,Z3920,Z368,Z368⟩,Z1181,(R u121 Z2102 121),(R Z2907 u116 116)⟩,⟨⟨Z575,(R Z4000 u48 48),Z575,Z575⟩,Z1378,Z2411,Z3307⟩,⟨⟨(R u65 Z826 65),Z4097,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1558 u29 29),Z2573,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3832,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1025 u5 5) u29 29),(R (R u100 Z1848 100) u116 116),Z2817⟩,⟨⟨(R Z442 u14 14),Z3938,(R Z442 u14 14),(R Z442 u14 14)⟩,(R u57 Z1226 57),Z2170,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z661 70),Z4019,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,Z2433,Z3331⟩,⟨⟨Z868,(R Z4136 u45 45),Z868,Z868⟩,Z1578,(R Z2619 u59 59),Z3613⟩⟩,⟨⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),Z3873,(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38)⟩,(R u70 Z1095 70),(R u7 Z1967 7),Z2843⟩,⟨⟨Z500,Z3960,Z500,Z500⟩,Z1283,Z2223,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4041,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u57 Z2490 57),Z3384⟩,⟨⟨Z902,Z4155,Z902,Z902⟩,(R u94 Z1628 94),Z2658,Z3663⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3898,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u71 Z2003 71),Z2871⟩,⟨⟨Z529,Z3978,Z529,Z529⟩,(R Z1347 u59 59),Z2315,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z778,Z4062,Z778,Z778⟩,(R u94 (R u93 Z1509 93) 94),(R u121 Z2531 121),Z3488⟩,⟨Z939,(R u65 Z1682 65),Z2747,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,Z1784,(R (R Z2803 u102 102) u126 126)⟩,⟨⟨Z391,(R Z3924 u48 48),Z391,Z391⟩,Z1194,(R u121 Z2109 121),(R Z2911 u116 116)⟩,⟨⟨Z579,Z4004,Z579,Z579⟩,Z1382,Z2415,(R Z3312 u126 126)⟩,⟨⟨(R u65 Z834 65),(R Z4123 u45 45),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u93 Z1563 93),(R Z2590 u116 116),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u93 Z1041 93),Z1852,Z2821⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,(R u121 (R u93 Z1249 93) 121),(R Z2193 u59 59),(R u121 Z2974 121)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4025,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1404,Z2468,Z3339⟩,⟨⟨Z875,(R Z4141 u48 48),Z875,Z875⟩,Z1595,(R (R Z2641 u116 116) u123 123),Z3617⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3877,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1102 70),(R u7 Z1976 7),Z2847⟩,⟨⟨Z506,(R Z3964 u48 48),Z506,Z506⟩,(R (R Z1294 u30 30) u58 58),(R u42 Z2239 42),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z729 71),Z4045,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,(R u57 Z2499 57),Z3390⟩,⟨⟨Z913,Z4161,Z913,Z913⟩,Z1640,(R Z2673 u36 36),Z3689⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3902,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R (R (R Z2033 u36 36) u38 38) u48 48),Z2882⟩,⟨⟨Z550,Z3982,Z550,Z550⟩,Z1353,(R Z2324 u110 110),Z3257⟩,⟨⟨Z787,(R Z4069 u48 48),Z787,Z787⟩,(R u94 Z1518 94),Z2545,Z3500⟩,⟨Z949,(R u42 Z1701 42),Z2751,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z994,(R u100 Z1826 100),Z2807⟩,⟨⟨(R u65 Z405 65),Z3928,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1204,(R u46 (R u42 Z2122 42) 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z610,Z4008,Z610,Z610⟩,Z1386,Z2420,Z3317⟩,⟨⟨Z847,Z4127,Z847,Z847⟩,Z1567,Z2594,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),Z1889,Z2834⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,(R u121 Z1257 121),Z2203,Z3052⟩,⟨⟨(R u7 Z694 7),Z4029,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1408,Z2481,Z3353⟩,⟨⟨Z886,(R Z4146 u48 48),Z886,Z886⟩,(R (R Z1611 u30 30) u64 64),(R (R Z2645 u116 116) u123 123),Z3623⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3882,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),(R u71 Z1988 71),Z2854⟩,⟨⟨Z516,Z3968,Z516,Z516⟩,Z1322,(R u100 Z2257 100),(R u121 (R u93 Z3149 93) 121)⟩,⟨⟨Z739,Z4053,Z739,Z739⟩,Z1427,(R u57 Z2506 57),Z3425⟩,⟨Z925,(R u1 Z1653 1),(R Z2722 u61 61),Z3708⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3906,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),(R u100 Z2054 100),Z2887⟩,⟨⟨Z558,Z3986,Z558,Z558⟩,(R Z1370 u123 123),Z2328,(R Z3262 u123 123)⟩,⟨⟨(R u1 Z795 1),Z4073,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1539,Z2553,Z3509⟩,⟨Z954,Z1746,(R u62 Z2755 62),Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
