import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445818464107210014928) (lf 155653) (lf 155653)) (node (lf 55528357404707) (lf 3441023) (lf 55528357404707) (lf 55528357404707)) (lf 105016045559987) (lf 12839352759550854397980)) (node (node (lf 253959) (lf 141304359002361) (lf 253959) (lf 253959)) (node (lf 128105521160359) (lf 15436144742) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866551) (lf 15504007331)) (node (node (lf 30238650343447) (lf 3309861) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (lf 99135754491495030974873608) (lf 66527500738633)) (node (node (lf 6241624093) (lf 3342673) (lf 6241624093) (lf 6241624093)) (node (lf 30239992635415) (lf 136354743648356) (lf 30239992635415) (lf 30239992635415)) (lf 14027448525) (lf 8855504637150434525356))) (node (node (node (lf 873787397950718084) (lf 206716307046456) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 12080021509) (lf 125905692598437) (lf 125905692598437)) (lf 1548349) (lf 139103053717709)) (node (node (lf 139273) (lf 3252619) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 12080783412) (lf 96218878664867) (lf 96218878664867)) (lf 1441185969377509408) (lf 130307497681093)) (node (node (lf 18143619768341) (lf 3309867) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 102266795671606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053955576194228418) (lf 136905372803241)) (node (node (lf 4228128799) (lf 3375461) (lf 4228128799) (lf 4228128799)) (node (lf 828762948696850582) (lf 139654620758136) (lf 828762948696850582) (lf 828762948696850582)) (lf 6241820741) (lf 132507192090831))) (node (node (node (lf 1237127) (lf 68726792364093) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 1916933) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570810909) (lf 14967070927)) (node (node (lf 10134659219) (lf 3244301) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 1917073) (lf 7315234859) (lf 7315234859)) (lf 55531042021443) (lf 13208364209916567371846)) (node (node (lf 828750302635278484) (lf 3522871) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 92484965266054652776169490) (lf 15704997946) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 14966579351) (lf 3309935) (lf 14966579351) (lf 14966579351)) (lf 8120639541) (lf 8120868937) (lf 8855513644349823500462))) (node (node (node (lf 630813) (lf 69826438225983) (lf 630813) (lf 630813)) (node (lf 8486322024707362447494) (lf 11275395112) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228341807) (lf 140752388325536)) (node (node (lf 83417800140907063963435012) (lf 3211543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 126458065109076) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449862223) (lf 132507057873101)) (node (node (lf 2886000675) (lf 3424633) (lf 2886000675) (lf 2886000675)) (lf 136901614280873) (lf 122610379350171) (lf 141303419363565)))) (node (node (node (node (lf 548883) (lf 9445818464106941382832) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 57349) (lf 55528894308389) (lf 55528894308389)) (lf 103916399648923) (lf 16980353243)) (node (node (lf 9961593105864873607174) (lf 17249067257) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 16107233392) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833759) (lf 1876069)) (node (node (lf 10256632915856606773254) (lf 3309863) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040452267) (lf 100067638165556) (lf 16040452267) (lf 16040452267)) (lf 1486230763086635074) (lf 66528037642281)) (node (node (lf 12684861595) (lf 3473749) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 131956831289446) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6107603027) (lf 1957999))) (node (node (node (lf 303109) (lf 17181909176) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8389107771) (lf 69825364451407)) (node (node (lf 1187977) (lf 3326211) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 12483436602) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 128108474179749)) (node (node (lf 3825410071) (lf 3244337) (lf 3825410071) (lf 3825410071)) (node (lf 797232803100295312) (lf 125356540198966) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315497035) (lf 1117020816129425576)) (node (node (lf 6375596059) (lf 3539301) (lf 6375596059) (lf 6375596059)) (lf 3825655861) (lf 121510330671253) (lf 132507192058031))) (node (node (node (lf 79790579942186610048679940) (lf 14020088513050138345532) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 16643981317) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021045) (lf 140202699612319)) (node (node (lf 12013723795) (lf 3162383) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 97926090784102505085681668) (lf 128108608643271)) (node (node (lf 1269787) (lf 3440955) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (lf 15906611405) (lf 68727060930661)) (node (node (lf 2214846489) (lf 3441009) (lf 2214846489) (lf 2214846489)) (lf 3825541145) (lf 189121637711896) (lf 1974385))) (node (node (node (lf 1417361) (lf 14093884496544365527102) (lf 1417361) (lf 1417361)) (node (lf 57727112241189) (lf 12214919222) (lf 57727112241189) (lf 57727112241189)) (lf 4228309023) (lf 1859683)) (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 136349643374616) (lf 3288719403) (lf 3288719403)) (lf 12027736546106338197510) (lf 66527500755045)) (node (node (lf 981871590655615122) (lf 3227973) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996995749) (lf 138552693194836) (lf 103915996995749) (lf 103915996995749)) (lf 16040730831) (lf 130307900350637)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 1116994424628740264) (lf 122060556427418) (lf 141303419363537)))) (node (node (node (node (lf 1335429) (lf 1007667) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 139269) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015911211163) (lf 121510733455517)) (node (node (lf 1302663) (lf 17249050865) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 16912539772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1144019321196232862) (lf 13134568226422340206660)) (node (node (lf 10671562903) (lf 3424553) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 119858847760436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 14832378013) (lf 3391835) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091763) (lf 16108044400) (lf 105015777091763) (lf 105015777091763)) (lf 6107586579) (lf 69826572574799))) (node (node (node (lf 1351813) (lf 8389615707) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 68723570860077) (lf 14967070927)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 14228267092) (lf 129205167055019) (lf 129205167055019)) (lf 15235326147) (lf 1044961022799544484)) (node (node (lf 84626873552489231146975240) (lf 3391797) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959857203) (lf 136351656640566) (lf 3959857203) (lf 3959857203)) (lf 6241755205) (lf 131407546245291)) (node (node (lf 10805829787) (lf 3457383) (lf 10805829787) (lf 10805829787)) (lf 3825655849) (lf 120960574849172) (lf 131407411994831))) (node (node (node (lf 756683911430455428) (lf 141304224522429) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875314855) (lf 17046683653) (lf 127005875314855) (lf 127005875314855)) (lf 139100905971869) (lf 17248805085)) (node (node (lf 29138736029715) (lf 3293455) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 17046839422) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 131407143526599)) (node (node (lf 10404224882845128286226) (lf 3309887) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 15435874376) (lf 12550824099) (lf 12550824099)) (lf 5436465223) (lf 68727060930605)) (node (node (lf 10805829785) (lf 3359091) (lf 10805829785) (lf 10805829785)) (lf 94300641405253634983526424) (lf 52233044189211) (lf 62129856913457))) (node (node (node (lf 1679493) (lf 141304358887615) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 1105992) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216705591) (lf 6913024067)) (node (node (lf 117110136316053) (lf 3522845) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 100066832859176) (lf 3154468903) (lf 3154468903)) (lf 15503843527) (lf 62129454243913)) (node (node (lf 2214830107) (lf 3342663) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 15705260122) (lf 101716973625493) (lf 101716973625493)) (lf 14966972615) (lf 132507057823949)) (node (node (lf 12013854883) (lf 3416479) (lf 12013854883) (lf 12013854883)) (lf 1531963) (lf 1810525) (lf 132507057856721)))) (node (node (node (node (lf 1597575) (lf 1666398938913718322) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 10200743941) (lf 99517413499043) (lf 99517413499043)) (lf 855787295844221082) (lf 16980353237)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 10201735192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806195463340117327904) (lf 13134568226422339960868)) (node (node (lf 12282159251) (lf 3162411) (lf 12282159251) (lf 12282159251)) (node (lf 3288703017) (lf 131953475846196) (lf 3288703017) (lf 3288703017)) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 100617327796375) (lf 136355548954736) (lf 100617327796375) (lf 100617327796375)) (lf 5704933397) (lf 13503521126143398363182))) (node (node (node (lf 188423) (lf 8255135803) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 15301640197) (lf 56628003282983) (lf 56628003282983)) (lf 8389107765) (lf 2089183)) (node (node (lf 1812127763) (lf 3211529) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 1017924579749298371) (lf 57731273482279)) (node (node (lf 101715094462601) (lf 3359031) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405347) (lf 116560715481146) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 131407411765419)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (lf 66524279136297) (lf 1818774) (lf 140203773452495))) (node (node (node (lf 237573) (lf 139104060407996) (lf 237573) (lf 237573)) (node (lf 127005875364007) (lf 1187975) (lf 127005875364007) (lf 127005875364007)) (lf 1135011022429847708) (lf 17248788689)) (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 102264782405656) (lf 11879686309) (lf 11879686309)) (lf 1026937276495052932) (lf 1071984270166999238)) (node (node (lf 102814874558611) (lf 3408193) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579237) (lf 16912449608) (lf 31339638579237) (lf 31339638579237)) (lf 6375989323) (lf 13429788193594314162220)) (node (node (lf 2617548835) (lf 3539315) (lf 2617548835) (lf 2617548835)) (lf 101717107875993) (lf 104576584825608357357961242) (lf 13577312605488510992432))) (node (node (node (lf 918828892453732484) (lf 140754603065534) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582280) (lf 14630838362) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216672799) (lf 15369789635)) (node (node (lf 7822230220957683957892) (lf 3293473) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 119858042454056) (lf 7449468967) (lf 7449468967)) (lf 5436416071) (lf 57731273269289)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (node (lf 828761849185206420) (lf 139652607492186) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712209) (lf 139104127590605)) (node (node (lf 8338730055520019054755) (lf 3539325) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 94905178124558541550665754) (lf 68725718605901) (lf 141303419314385))))) (node (node (node (node (node (lf 286725) (lf 9445818464107210014896) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 3473791) (lf 55528894275619) (lf 55528894275619)) (lf 105016045559979) (lf 12839492372788570325020)) (node (node (lf 385055) (lf 141304359002353) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 1916935) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866543) (lf 15772442819)) (node (node (lf 30238650327059) (lf 3162407) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040468655) (lf 136350717116456) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 66527500738601)) (node (node (lf 85837127663781805736280084) (lf 3277139) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638307581975) (lf 138553766936676) (lf 34638307581975) (lf 34638307581975)) (lf 16174948559) (lf 9298240007368015970476))) (node (node (node (lf 1089541) (lf 141303956185273) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 12080685108) (lf 125906229469349) (lf 125906229469349)) (lf 4094124085) (lf 139103053717661)) (node (node (lf 270353) (lf 3260675) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 12214255633) (lf 102816082665643) (lf 102816082665643)) (lf 1441184869865881632) (lf 125909316706469)) (node (node (lf 1677910037) (lf 3522861) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849709) (lf 12214403126) (lf 132503030849709) (lf 132503030849709)) (lf 1053962173398221003) (lf 1117024664621465828)) (node (node (lf 6375612447) (lf 3391845) (lf 6375612447) (lf 6375612447)) (node (lf 855785096552431766) (lf 139654889193596) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241820693) (lf 132507192090799))) (node (node (node (lf 1368199) (lf 1711436586065690716) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1917061) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 95509714816837451367415836) (lf 17114587355)) (node (node (lf 10403094675) (lf 3260685) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 16107044881) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 13208364209916567371814)) (node (node (lf 828746454143238280) (lf 3178809) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282405043) (lf 131953878499386) (lf 12282405043) (lf 12282405043)) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 14966841503) (lf 3342703) (lf 14966841503) (lf 14966841503)) (lf 31339638497305) (lf 5704851481) (lf 9372026984762365821102))) (node (node (node (lf 630829) (lf 1720444884832075870) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 12080021511) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228341791) (lf 1153043565163184288)) (node (node (lf 83418980732527781374738436) (lf 3227927) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 1071983720075411622)) (node (node (lf 120409073901723) (lf 3391811) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 15705210964) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448523) (lf 132507057873069)) (node (node (lf 3422871587) (lf 3449251) (lf 3422871587) (lf 3422871587)) (lf 136901614280857) (lf 121510733373595) (lf 141303419363561)))) (node (node (node (node (lf 548899) (lf 9445818463007429755056) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 1105925) (lf 55528894341157) (lf 55528894341157)) (lf 103916399583387) (lf 14832853149)) (node (node (lf 1302673) (lf 17249067249) (lf 1302673) (lf 1302673)) (node (lf 128104447385737) (lf 16643981319) (lf 128104447385737) (lf 128104447385737)) (lf 860289795624386718) (lf 59930162520101)) (node (node (lf 100615582834835) (lf 3326247) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 1486237360290627659) (lf 62129453998121)) (node (node (lf 14832345243) (lf 3178841) (lf 14832345243) (lf 14832345243)) (node (lf 11437233557518980268054) (lf 136354877866086) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5704933443) (lf 69826572574823))) (node (node (node (lf 565253) (lf 16712007864) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 33539064504365) (lf 69825364451359)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 589841) (lf 129205167038635) (lf 129205167038635)) (lf 97322144410151951708749891) (lf 130307497435301)) (node (node (lf 18143619751945) (lf 3309873) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026328720) (lf 126456051843126) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5436448837) (lf 1117024664621465768)) (node (node (lf 4228112407) (lf 3359079) (lf 4228112407) (lf 4228112407)) (lf 31339772813353) (lf 14765695172) (lf 140203907735759))) (node (node (node (lf 79791760533807327459983364) (lf 1711436585126035516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 16644087928) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021037) (lf 17114587343)) (node (node (lf 12013756563) (lf 3211535) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 97926681079912863791333380) (lf 131407277777095)) (node (node (lf 50031738724379) (lf 3522875) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 14227767368) (lf 12550856883) (lf 12550856883)) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 2214830105) (lf 3457393) (lf 2214830105) (lf 2214830105)) (lf 8120639529) (lf 189124053729304) (lf 62129856946281))) (node (node (node (lf 1679505) (lf 1720444884026638398) (lf 1679505) (lf 1679505)) (node (lf 31339370061863) (lf 12482723847) (lf 31339370061863) (lf 31339370061863)) (lf 8523341879) (lf 6913040483)) (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 138548666662936) (lf 3288719399) (lf 3288719399)) (lf 13893165251) (lf 57731273498697)) (node (node (lf 981886983952629915) (lf 3342661) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996995733) (lf 139652204838996) (lf 103915996995733) (lf 103915996995733)) (lf 13893198023) (lf 139104127639757)) (node (node (lf 12013838499) (lf 3219847) (lf 12013838499) (lf 12013838499)) (lf 1116994424628740248) (lf 999920078253801626) (lf 141303419363505)))) (node (node (node (node (lf 1597573) (lf 811091) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 1187845) (lf 95119098552483) (lf 95119098552483)) (lf 102816351084699) (lf 139103053766861)) (node (node (lf 1433735) (lf 17249018097) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 17046683655) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1144019320927797406) (lf 13134568226422340206628)) (node (node (lf 12282175639) (lf 3457321) (lf 12282175639) (lf 12282175639)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 128108608659625)) (node (node (lf 12684861589) (lf 3440987) (lf 12684861589) (lf 12684861589)) (node (lf 101717107957927) (lf 16644915320) (lf 101717107957927) (lf 101717107957927)) (lf 12470404363979179180050) (lf 69826572574767))) (node (node (node (lf 1613957) (lf 8389615675) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 14228168788) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860061) (lf 17114587355)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 14630469649) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 1062975421309026468)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 138550679928886) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 130307900137643)) (node (node (lf 10805829783) (lf 3539303) (lf 10805829783) (lf 10805829783)) (lf 3825655833) (lf 120960574849172) (lf 131407411994799))) (node (node (node (lf 237585) (lf 140754468831452) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 17046741118) (lf 100617059360931) (lf 100617059360931)) (lf 851282596235411612) (lf 14967087265)) (node (node (lf 46730922074131) (lf 3326223) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 131407143526567)) (node (node (lf 10404368998033204142098) (lf 3326271) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 1917000) (lf 12550824083) (lf 12550824083)) (lf 6376005711) (lf 68726792429645)) (node (node (lf 10805813401) (lf 3391859) (lf 10805813401) (lf 10805813401)) (lf 101717107974313) (lf 51133398278171) (lf 62129856716849))) (node (node (node (lf 1417373) (lf 141304358756543) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 14227767303) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216705583) (lf 6913024035)) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 1035941177349128326) (lf 62129454243881)) (node (node (lf 1946378261) (lf 3457353) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 131956025983066) (lf 103915996881045) (lf 103915996881045)) (lf 16040714439) (lf 132507057823917)) (node (node (lf 15235080355) (lf 3441021) (lf 15235080355) (lf 15235080355)) (lf 33539064487963) (lf 51133398294605) (lf 141303419347153)))) (node (node (node (node (lf 1335443) (lf 1859763) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 10201636888) (lf 125905692565667) (lf 125905692565667)) (lf 855787295844155546) (lf 14832803997)) (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 11274616849) (lf 1400875) (lf 1400875)) (lf 1441185969646010416) (lf 130307766132963)) (node (node (lf 12282224791) (lf 3195179) (lf 12282224791) (lf 12282224791)) (node (lf 62125695672361) (lf 136351522422836) (lf 62125695672361) (lf 62125695672361)) (lf 129207314800843) (lf 136905372803301)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 138554572243056) (lf 105015642742935) (lf 105015642742935)) (lf 51132995625029) (lf 13503584176538181550126))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 15301910628) (lf 56628540153895) (lf 56628540153895)) (lf 8389107757) (lf 1826975)) (node (node (lf 3422773267) (lf 3227913) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 15435874321) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 61029942616103)) (node (node (lf 101715631349909) (lf 3408183) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691405331) (lf 119859250413626) (lf 3691405331) (lf 3691405331)) (lf 14832738507) (lf 129207851638955)) (node (node (lf 12819095707) (lf 3162479) (lf 12819095707) (lf 12819095707)) (lf 66524279136281) (lf 1622166) (lf 140203773452463))) (node (node (node (lf 368645) (lf 1153060608667254972) (lf 368645) (lf 368645)) (node (lf 6715398561535624495238) (lf 10200743943) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1135011022027194524) (lf 17248788641)) (node (node (lf 46731190542357) (lf 3227925) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 10201137176) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 1071984270166999206)) (node (node (lf 120407060603027) (lf 3440961) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 17046683720) (lf 33538661834789) (lf 33538661834789)) (lf 7449731147) (lf 13429788191944442740780)) (node (node (lf 2885984291) (lf 3252619) (lf 2885984291) (lf 2885984291)) (lf 136901614297257) (lf 104576584816600607743361050) (lf 111225344864161882050265136))) (node (node (node (lf 253969) (lf 140754602934462) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 15301640199) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96114251522628260181950494) (lf 15369789603)) (node (node (lf 7822230220957885309060) (lf 3178789) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 5436416069) (lf 66528037642341)) (node (node (lf 6241394717) (lf 3342667) (lf 6241394717) (lf 6241394717)) (node (lf 846776247694688404) (lf 126459138850916) (lf 846776247694688404) (lf 846776247694688404)) (lf 62127843434569) (lf 139104127590573)) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (lf 94905178124558541550600218) (lf 68725718605853) (lf 141303419314353))))) (node (node (node (node (node (lf 286727) (lf 8892402629997261095088) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 3506559) (lf 29140078370853) (lf 29140078370853)) (lf 105016045559963) (lf 14832853205)) (node (node (lf 647199) (lf 17249067261) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 1917063) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866527) (lf 15772442787)) (node (node (lf 10256524826167014998022) (lf 3211559) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 50033081294923) (lf 57731139051561)) (node (node (lf 10805813403) (lf 3391829) (lf 10805813403) (lf 10805813403)) (node (lf 93694038668630720082395158) (lf 139653278580836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16174948557) (lf 9298226494919463764140))) (node (node (node (lf 73733) (lf 17181909224) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 12214255621) (lf 125906229502117) (lf 125906229502117)) (lf 4094124077) (lf 9298154428528259072156)) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 12215001142) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 130307766132933)) (node (node (lf 18143619768329) (lf 3178801) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 116560447045686) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 9150666052579048063144)) (node (node (lf 2080595991) (lf 3424613) (lf 2080595991) (lf 2080595991)) (lf 855784546461073558) (lf 51132995510293) (lf 140203907735783))) (node (node (node (lf 1630343) (lf 1711436586065690684) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 16107044869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103916399665325) (lf 14967070879)) (node (node (lf 12013707411) (lf 3293453) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 16107315312) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 13208337187768711561254)) (node (node (lf 828750302635278472) (lf 3359035) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (lf 14832738501) (lf 1071985919098699946)) (node (node (lf 8191210140627843104918) (lf 3375473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279119913) (lf 8120868889) (lf 9372026984762097385646))) (node (node (node (lf 9887797121271134814212) (lf 1720444884832075838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 12080701492) (lf 1384489) (lf 1384489)) (lf 8523341883) (lf 140752388227232)) (node (node (lf 99516071190675) (lf 3277079) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 15704719384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151012419) (lf 1908841)) (node (node (lf 120409073868947) (lf 3490115) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 131955623329876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448519) (lf 139104127639781)) (node (node (lf 6644129827) (lf 3473785) (lf 6644129827) (lf 6644129827)) (lf 136901614182553) (lf 122610245001371) (lf 132507192074449)))) (node (node (node (node (lf 9518817198302440767492) (lf 1007715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 1089543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911276715) (lf 121510733455565)) (node (node (lf 1433745) (lf 141304224751857) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 16644104312) (lf 128105521225897) (lf 128105521225897)) (lf 1144019321196298414) (lf 55531981545509)) (node (node (lf 10268893331) (lf 3375401) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 12080185396) (lf 16040452263) (lf 16040452263)) (lf 113813212455107) (lf 66527500509225)) (node (node (lf 10805813397) (lf 3227993) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835849238) (lf 138553901154406) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5704933395) (lf 62129856897103))) (node (node (node (lf 1122437) (lf 140754200363192) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 589829) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 33539064504349) (lf 1576312102422429726)) (node (node (lf 1450129) (lf 3416479) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 1187912) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 1062977070778040516)) (node (node (lf 2214797333) (lf 3227955) (lf 2214797333) (lf 2214797333)) (node (lf 1466419) (lf 15704965174) (lf 1466419) (lf 1466419)) (lf 6241787981) (lf 1117024664621449384)) (node (node (lf 6375596055) (lf 3408231) (lf 6375596055) (lf 6375596055)) (lf 31339772813337) (lf 14765695124) (lf 140203907735727))) (node (node (node (lf 6198790635083801870468) (lf 141304224653533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 16912449541) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 17114587295)) (node (node (lf 801725406134829203) (lf 3244303) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 117111747289283) (lf 131407277777063)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388643) (lf 14630469704) (lf 12282388643) (lf 12282388643)) (lf 1695823) (lf 62129722662957)) (node (node (lf 10625473221738958618640) (lf 3482023) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8120639513) (lf 1794139) (lf 62129856946257))) (node (node (node (lf 1286277) (lf 14093884496544365527102) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 12483354682) (lf 57727649128487) (lf 57727649128487)) (lf 8523341871) (lf 6778806339)) (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 139648178307096) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 57731273498665)) (node (node (lf 981886983952621714) (lf 3211591) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 125358956118106) (lf 103916265447589) (lf 103916265447589)) (lf 14966972619) (lf 139104127639725)) (node (node (lf 15235063971) (lf 3375485) (lf 15235063971) (lf 15235063971)) (lf 1116994424628641944) (lf 120960977551514) (lf 132507191877809)))) (node (node (node (node (lf 1204359) (lf 811059) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 1089553) (lf 99517145063587) (lf 99517145063587)) (lf 7010609527555859234970) (lf 139103053766813)) (node (node (lf 1695879) (lf 1157564759124410608) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 17046757502) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4228358193) (lf 13134550210374361710628)) (node (node (lf 100615985488019) (lf 3506473) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719401) (lf 126455917625396) (lf 3288719401) (lf 3288719401)) (lf 129207314784459) (lf 136905372803303)) (node (node (lf 14832345237) (lf 3195229) (lf 14832345237) (lf 14832345237)) (node (lf 101717107957911) (lf 16913350780) (lf 101717107957911) (lf 101717107957911)) (lf 1744981) (lf 69826438291535))) (node (node (node (lf 1105927) (lf 8523833435) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 14630469637) (lf 56627600613411) (lf 56627600613411)) (lf 4094074925) (lf 14967070879)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 14630920282) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235342531) (lf 1062977070777794724)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 139650191573046) (lf 3557187603) (lf 3557187603)) (lf 7315628109) (lf 131407411962059)) (node (node (lf 12819112095) (lf 3178861) (lf 12819112095) (lf 12819112095)) (lf 8120639543) (lf 14966907031) (lf 140203773485263))) (node (node (node (lf 368657) (lf 140754468831420) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 1187847) (lf 127005338427555) (lf 127005338427555)) (lf 1135011022429913260) (lf 17248805073)) (node (node (lf 46731190509587) (lf 3490067) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 98966247473176) (lf 12684992683) (lf 12684992683)) (lf 954875284410613892) (lf 127008828350631)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 16107044936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7449747535) (lf 68726792429613)) (node (node (lf 725166411895472272) (lf 3424627) (lf 725166411895472272) (lf 725166411895472272)) (lf 101717107974297) (lf 52232909905947) (lf 62129722695729))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 89464347790445215167578120) (lf 14228185172) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216705567) (lf 15504023779)) (node (node (lf 6641530511650192507012) (lf 3211553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 11274879016) (lf 7449468971) (lf 7449468971)) (lf 44535120453701) (lf 66527500755017)) (node (node (lf 6241361947) (lf 3490121) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571364) (lf 136354072559706) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040845519) (lf 139104396091597)) (node (node (lf 12013887651) (lf 3473789) (lf 12013887651) (lf 12013887651)) (lf 94902964506261946789871642) (lf 68725718605909) (lf 141303419347121)))) (node (node (node (node (lf 1597587) (lf 1851570) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 11274616837) (lf 125906229436579) (lf 125906229436579)) (lf 846779546229620890) (lf 16980353229)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1342097980676988962) (lf 11275477032) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1441185969646010400) (lf 128108474425541)) (node (node (lf 6715326495144419672198) (lf 3244331) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7583703085) (lf 138550545711156) (lf 7583703085) (lf 7583703085)) (lf 129207314768067) (lf 132506789388457)) (node (node (lf 2214846491) (lf 3342687) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552530086) (lf 139654083887216) (lf 855785096552530086) (lf 855785096552530086)) (lf 51132995624981) (lf 132507192090855))) (node (node (node (lf 581639) (lf 68727732019293) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 15435874309) (lf 56628540137507) (lf 56628540137507)) (lf 8389107741) (lf 17114587343)) (node (node (lf 5570256915) (lf 3178765) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 61029808365607)) (node (node (lf 6789122479188201341064) (lf 3424567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (lf 15906480331) (lf 1071986469458690250)) (node (node (lf 14966579355) (lf 3211631) (lf 14966579355) (lf 14966579355)) (lf 3825639465) (lf 14899789974) (lf 9372026984762366017742))) (node (node (node (lf 630789) (lf 2089087) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 10201653272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1564735) (lf 140752388325584)) (node (node (lf 46732801155093) (lf 3277077) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (lf 1026937276964839556) (lf 8781695141208057757862)) (node (node (lf 120409073885339) (lf 3473729) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 132507057873125)) (node (node (lf 3422855203) (lf 3375481) (lf 3422855203) (lf 3422855203)) (lf 136901614297241) (lf 104576584825607806998102042) (lf 13577312605488242360368))) (node (node (node (lf 385041) (lf 1153061708313116862) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 15301927012) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309487) (lf 15772475619)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 44535120437257) (lf 62129454227529)) (node (node (lf 4093878293) (lf 3178833) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 15705342052) (lf 846777897163456660) (lf 846777897163456660)) (lf 62127843418185) (lf 9298240007368016167116)) (node (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 94905178115550791936065562) (lf 68725718556749) (lf 132506789224625))))) (node (node (node (node (node (lf 286739) (lf 9445818464107209818288) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 3539327) (lf 55528357437477) (lf 55528357437477)) (lf 103916399648939) (lf 14832853197)) (node (node (lf 647215) (lf 141304358969585) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 16107044871) (lf 101716168319113) (lf 101716168319113)) (lf 140200551833775) (lf 8634112179769926238370)) (node (node (lf 10256632912558071889926) (lf 3227943) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (lf 50033081278531) (lf 66528037642313)) (node (node (lf 10537361557) (lf 3424597) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 15705358438) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1080978823360118928) (lf 9298240007367613317292))) (node (node (node (lf 172037) (lf 140754200363192) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 12214902838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4094124061) (lf 1826911)) (node (node (lf 663569) (lf 3293443) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 130307766132901)) (node (node (lf 2214797335) (lf 3211569) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833321) (lf 119858981978166) (lf 132503030833321) (lf 132503030833321)) (lf 5167996997) (lf 1080992019110461608)) (node (node (lf 4228112411) (lf 3457381) (lf 4228112411) (lf 4228112411)) (lf 1515577) (lf 12544200348022960848916) (lf 132507192058063))) (node (node (node (lf 40134926082057) (lf 1711436586065559612) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 16107217008) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665309) (lf 140202699612367)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 13208364209916567142438)) (node (node (lf 828750302635262088) (lf 3391803) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170915) (lf 138550948364346) (lf 12148170915) (lf 12148170915)) (lf 15906480325) (lf 1941613)) (node (node (lf 1318945) (lf 3408241) (lf 1318945) (lf 1318945)) (lf 66524279119897) (lf 8120770585) (lf 9372022478413690945710))) (node (node (node (lf 1286289) (lf 1720444884831944766) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 12214255623) (lf 26940786663461) (lf 26940786663461)) (lf 4228309039) (lf 140752254009504)) (node (node (lf 117108257235091) (lf 3424537) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (lf 12027628456416746422278) (lf 62129454243941)) (node (node (lf 837756402579759250) (lf 3195205) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 136353669906516) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966989007) (lf 130307900350669)) (node (node (lf 11208532131) (lf 3539321) (lf 11208532131) (lf 11208532131)) (lf 833265998702641304) (lf 122060556427466) (lf 132507192074417)))) (node (node (node (node (lf 1204357) (lf 1007699) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1106053) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911276699) (lf 139103053766869)) (node (node (lf 1695889) (lf 17249050873) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 16912449543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1144019321196298398) (lf 59930162274341)) (node (node (lf 100615985504407) (lf 3408169) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 132506789404901)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579116744491030) (lf 139653412798566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6107586627) (lf 62129856897071))) (node (node (node (lf 1220741) (lf 8523849851) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 1089608) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570860085) (lf 1827035)) (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 14227767313) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 1062977070778040484)) (node (node (lf 3825410069) (lf 3375413) (lf 3825410069) (lf 3825410069)) (node (lf 3691421747) (lf 131953610063926) (lf 3691421747) (lf 3691421747)) (lf 7315529805) (lf 131407546245323)) (node (node (lf 6375858207) (lf 3424615) (lf 6375858207) (lf 6375858207)) (lf 66524279136309) (lf 14295793812) (lf 140203773485287))) (node (node (node (lf 684626317392527492) (lf 141304224653501) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338443943) (lf 16912523388) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971885) (lf 14967087313)) (node (node (lf 1220629) (lf 3260687) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 17046683665) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907840311491) (lf 128108608413863)) (node (node (lf 50031738707987) (lf 3162431) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 15301640264) (lf 12282388627) (lf 12282388627)) (lf 5436465227) (lf 68727060930637)) (node (node (lf 10805829789) (lf 3539313) (lf 10805829789) (lf 10805829789)) (lf 66524279021593) (lf 52233044189267) (lf 62129856946225))) (node (node (node (lf 1417349) (lf 141304358887647) (lf 1417349) (lf 1417349)) (node (lf 57727649128485) (lf 589831) (lf 57727649128485) (lf 57727649128485)) (lf 8523341855) (lf 6778806307)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 98967321215016) (lf 7449485359) (lf 7449485359)) (lf 15503777987) (lf 66528037642343)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 126458467762266) (lf 103916265447573) (lf 103916265447573)) (lf 16040714443) (lf 139104396091621)) (node (node (lf 11476983971) (lf 3391869) (lf 11476983971) (lf 11476983971)) (lf 1116994424494424216) (lf 122060489179290) (lf 141303419347177)))) (node (node (node (node (lf 1335431) (lf 679987) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 1187973) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844221098) (lf 14832804045)) (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 10200743953) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4094042145) (lf 13134568224772871192612)) (node (node (lf 10671546515) (lf 3522857) (lf 10671546515) (lf 10671546515)) (node (lf 7583703087) (lf 15704948788) (lf 7583703087) (lf 7583703087)) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (node (lf 101717107859607) (lf 17047568510) (lf 101717107859607) (lf 101717107859607)) (lf 6241820755) (lf 69826438291503))) (node (node (node (lf 73735) (lf 8523833403) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 14630821978) (lf 30239724216359) (lf 30239724216359)) (lf 4094074909) (lf 1827023)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235375299) (lf 1892455)) (node (node (lf 101715631349911) (lf 3522869) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959873587) (lf 12482838586) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 131407411962027)) (node (node (lf 14966595743) (lf 3309933) (lf 14966595743) (lf 14966595743)) (lf 31339772715033) (lf 1818822) (lf 140203773485231))) (node (node (node (lf 630801) (lf 140754468700348) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 1105937) (lf 127005875298467) (lf 127005875298467)) (lf 1135011022429913244) (lf 17248805025)) (node (node (lf 46732801122323) (lf 3178773) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 100065759117336) (lf 15906218155) (lf 15906218155)) (lf 1026932878448541828) (lf 131407143297191)) (node (node (lf 120407194837147) (lf 3375425) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 16643981384) (lf 1482805) (lf 1482805)) (lf 5302214727) (lf 13429734148748914294828)) (node (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (lf 136901614297269) (lf 104576584825608357357961290) (lf 13577312605488510992464))) (node (node (node (lf 1679533) (lf 140754603065566) (lf 1679533) (lf 1679533)) (node (lf 89464347826474012186542088) (lf 14630469639) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216672815) (lf 15772459235)) (node (node (lf 7822122132367603810436) (lf 3277089) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 40136939708425) (lf 66527500754985)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571348) (lf 138553095848026) (lf 846777897163571348) (lf 846777897163571348)) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 15235113123) (lf 3506557) (lf 15235113123) (lf 15235113123)) (lf 94905178124558541550665770) (lf 51133398294557) (lf 132507057660081)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 11275378728) (lf 99517413531813) (lf 99517413531813)) (lf 855786745484361882) (lf 16980353181)) (node (node (lf 1187857) (lf 3227907) (lf 1187857) (lf 1187857)) (node (lf 1342104577880973346) (lf 12080021521) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 1441185969645944864) (lf 128108474425509)) (node (node (lf 1253401) (lf 3260715) (lf 1253401) (lf 1253401)) (node (lf 7583703081) (lf 139650057355316) (lf 7583703081) (lf 7583703081)) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 855785096552530070) (lf 138555109113976) (lf 855785096552530070) (lf 855785096552530070)) (lf 46734814781461) (lf 140203907735787))) (node (node (node (lf 1122439) (lf 68727731888189) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 15436128358) (lf 56628540203047) (lf 56628540203047)) (lf 68723570810925) (lf 17114587295)) (node (node (lf 82814444134824463330082835) (lf 3195149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 1916945) (lf 4094009387) (lf 4094009387)) (lf 55530505150531) (lf 61029808136231)) (node (node (lf 720660063086346376) (lf 3473719) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 1071986469458690218)) (node (node (lf 12819095703) (lf 3285391) (lf 12819095703) (lf 12819095703)) (lf 3825639449) (lf 14899789974) (lf 9372026984762366017710))) (node (node (node (lf 368669) (lf 69827243663455) (lf 368669) (lf 368669)) (node (lf 8486322021408760414342) (lf 11274616839) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4228341815) (lf 122060556337312)) (node (node (lf 46732801187861) (lf 3162391) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 102815008776339) (lf 3522881) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 125358553464916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731143) (lf 139104396091627)) (node (node (lf 6644080675) (lf 3408249) (lf 6644080675) (lf 6644080675)) (lf 101716973658265) (lf 122610379350219) (lf 13577312604388730732592))) (node (node (node (lf 647185) (lf 140203706269886) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 15435874311) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309471) (lf 15504007363)) (node (node (lf 30238247673875) (lf 3227941) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 15704850472) (lf 11879702695) (lf 11879702695)) (lf 5436416009) (lf 62129454227497)) (node (node (lf 6241361941) (lf 3211601) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 131956697071716) (lf 1499191) (lf 1499191)) (lf 12396576851988690042896) (lf 9298240007368016167084)) (node (node (lf 55528088969251) (lf 3408255) (lf 55528088969251) (lf 55528088969251)) (lf 94905178124557991190806554) (lf 68725718556701) (lf 141303419117745))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9446682310112330c2a68c99116e27ec66c8a3d19bb1e544314cd99426282c12c8cdc999b20a41ed8a1d199a209401480250dca1c54522831f0942336413d4cf193c62442673cc7b1341333667d811f1416008c51685c3146216e42dd863709e6007425685af0b56186c07a4c5d97de2894094812701fa00045048c5d0356042447188a1119a347422e8cb914422844504846d08ca0224514854d069631941cf823107b6287466188b713f63264666886299bb327c04e4ccd8f22224c5224cc38052009c012890d125e09c424a836698bb00a40138c5d14a233744428cb91a36293262ecc5d1986288262ecc5907ae20ac37282310052009468b8a1d04ee243445b89fb1932219a5f7ca131416333462e845d08d62fbc5284c5d81fa33c409480fd19ce0e0462e4ccd8252049c07e8ccd08d63472690c3671a3f34544234ccd999a34764448a509a37288421c849d19f20d9a66cccd91221333668d8a21065e3332661c88f112629346618a44999b00a401385b90c4e333268dc029004a345c50e8893148a0c7c250895b115e244468cc27b0e1628b268bc02b0052321437287210e3e1c645228a39147a1e2c335886513f622dc4d0869498e300ac0148c7099d71dd46754d15978a24ca689c78b1a2319ac3604d0f8cd61b12686c66b0f161b9c3614d0b84a21b6a684c34b09021062683cced121d34163258d038f7221da680c30b013933fe38d882499fb1c544124cfb87ae20a267cccf512b133de2aa886299eb27c44984ce199c2218a679c62f0b7133c664b8a5099df29242e38a2c99db27c44d14ceb8eee01e2674cbdb121931fe5df878b18fd339e2dc8829104a189c3728867005200944fd8a01116e22bc486893d04ee0e1c50e832f07c22882672c939199327f44ab4c5d8b7220a4412862719923172671c8af13c1338663e8bbe99bf2494474c9e911d1337643985b899b7278466cc9e312b5335e38a872119ae28f262ec029004e24344978c5c99af08ec50e4cd58386124a669c8670ac22192475c9eb11d531766688a1d07c23172668c6e50052009411d827b147a0c7c38a8a4497df21e443d864d17dd333e3a486e7188d33361b18ccb925e332645b89fb10cd331e2248418998700a4013843906ce24bc4988cc312653316489849b11622572661c8b7115a22bc4fd895913e6219424d87cf108933062c18806997f279465ecc190d8532ee269807899730d0c1eb839e996f10a44234cb59162244a5f7cbef148132ce40c892f13fa2742658c6410a3617ba657c62f0bd132b626685aa99571dec03c4ca989de16fa653c847194b277c651c9f113dd328644988650f16291264fc63b0b71327644388249937268c36188ad1359326631385b8992f18e42dc4c6f98de244a64ac7890db5324e28e85ee992318142f44c8f916a24da646c8b713f62192645c9df13e224c41b14c8986860f4c1d04c87911e20a24c2c9f1130932161f0882a9907302c49a4c818b7218e43178a51106a28d263fc86518fb277463dc9fd13f531e662689dc98ef27844f189c898eb190c2df48a5914a054a639c4e30d8131c6335869498df27344f24c6d9132246414e4c6b9112223c528882f149931a65058023069e0d34010490793b6241a633c3f7128b22dc4a24c6586960e94631ca13141611fc23e809c98c30cc462fc029004e0d8a48ac4df0b7522ce459891498bb0d8c51049758e222092459c8b312e9316e3b2885492df276c4b748cb8112232c44ec89d12360a7260fcc1f1261247e2c48a30914b23bc452891f053931661a183d70741315e38a8c5591262092629c9bf123d3146198842f06bd313e19783ab04760d8c362892f189b27f44d54c4b8a8a01e2624c4c50d29311e3358692988b22244144c4381d616b2614c53b1851310619789fb140222dc457892f12ae24f41b0849d02420e2261fc6b10d5e151c3b98078987b1ac4357854709a930d62b98c3498771eec2b9809c98730acc3a24c378f3a1d1261ac30f013930ce443887698631a040104c2f87521b9c406831f047608243618273185b26ac615c9fd121930a629e8852984f10242f44c258cf62072611c7ab110621da610c9a3183f27c44ef4c1d870e1b0c60dc93f183327344d84c1786be30560fd86b298271214608c64d10fd303e20c81c30bd130360b285e8981722c44d34c0984760e1a603c5490e79301633e881c98071e7c43c4c018d661ab438f822697ff1b944124be1801a082c5f04bfd8c2601e25fdc44d17ad2fe61a8835300412fde39f874505c614f403c4bf5897616ba5f9c0cf0b5d2fc618581f897df1edc3da809c97db232c5f5c065117f227445f4be9912e00325f3c6830a3a1d0a5f2c6830d0a00825f1c00d17c3019444b89e911792f7e1c38bdd93ba2f6e4fe893897b31bec3494bd78eda1dac03c4bd58a36191c2f34bd388e221925e8c749179f10e442245178a2e12e25e6c23d047e2f2e0068089113627ac4654bc9919602225e3c843178b22bc4f94bc3896212bc39e4bc1822616ea5dfc6ef10412ef612886de97771bec4104bb981d616ba5dbc4d10b5d2ed610a8378976703c42d74bb1962a1bbc58c4baf87962bc25d6cb610dde2d925d5c0f301e201e454c8ba987662a925d3c3b507822c225d2cba517022e2c3738b98974b2e945bd86ef16fd2e9637486fb1711) (ReplayFast.packedGroup 6 0x2ac05483a7078e368a6d6c835131e27444fd85d71032218c28186690f121cf45604dab8f162af45608da98cfa1cf26d3cab11b4b17045564da39532044c0a24da180ce285c089811901ed367e03580670c5e18926cec6771581366e00d801d0d0d36266c48ac09863296450b867f186136661a18d978cea20726cac0ab01520e9c1e681451531364e21088469b2308241b34d8f8476363618f827883ef07dc40e4d8b811a022c2248cfb0915362605780ad0f3e1d7c4034d87863e1f626c2c42106bd360e3c486c09b0302b405483db1a7d35fe1ed83a09afb108442c4d7b87c2209a6bccc210d2535de12b86e29aeb1c045564d738c12215a6b8c5210bdd35be343881c92bf127445ac8b512bd35b619b8388978b2f144d24d6b87ae0d0c1ba4d69815a02a4128828e9acf17c42d84d6589861a426b1c45f071135863a388589abf08ec3624d5d868e0d240104d5b874e11ac1c6489b93d6226a5f6cbed0111356619783889aaf108c24e4d5587820cc4211835e9aa709441d24d51917a01925e3cbc713c1353e3808d4d898a1a426a5c33511312fa622e8416913322645f44d498872211a6a3c0dd06c13516044879911a2266c4e0486988ca21a24bbc9e912ed115e257853909b5115622b807308a9350e42b88550c4633aa6a0c0c9023934fe12882969a7b150c29f86ac9a771ea412a86da9a6f30a428f4c6389e2318a697c54509a9349637c86ed169d34862a284da926324c46908af50dfe2d3a690c70b0dfa2bea68dcb5b0e0a2e12498c93116fd32063728031006628bc37c870518cb28fc51d8bfd8cea1ac2498cb550e0a2c02489c91316a21c1457e49138dd61bb457a41098c2a2ff2000c0231416284c4988051145a287400083cb0212286407e85c1146216ec2dc85711226288407885ad0ca604fa49bc9e5104124c60008d1b14420f0469080011a36288451680fd190228942dd85b918ca15c451e89310dea234e49b88d31041348668d8a21021228641d383d9144a32060148027065e0d8c49788b713f603f464b8c810b72294468ec6271a69346e51680011a3617045184d1b821228641ef80fd01e205042d686530b7131a612483a098cb09442778c69074125ce4e6897298c71e9c36c493181fa318a489c00101fa00a401380251a3620844ef89e5115a22c4498891306c6318413b832f145208c46328a249a33095c1d04cd984620e1a635c2df00f1262e235886480b319a411886da8003292402c83a710522924635800080b300045248109143201644088029004e20944888a2106c624c44568829121e0f741f28a2513162872488c3e3105101665248001102220340158029004e0164372891114420d8c4988cd91269244652480010212244450c4cd9915a22c448789a71a661a545228a390e221c7c51e8cd7143924464888a4d105e347202cca4900b220aa1c1c67d0db1016652480011022042450c8029004e00941f183dd07ca28845128a1d06c624c4456890f12b20e0c528882f149a2234522831f1a3100065248059000228261d388288003016452480010b961b941de8a1d0e3e1c643908a39147a291463889a5115e27cc5e8888f1499250e1e888428b970e9c41543d198f627b2083c78b191900065248059074e20ac0848a1901fa284c5058023000228242e5810711be22644a183d104ca0144668c1451937195c2dc45cb874e0ec450e8721148a326c69740599492172c0848a1900b228844148029004e0f741f28a25143a0cbc1b18931115a243c412898b805200943728cd0922f27c44874383805200944438a45063e09c41c188811a4a126a2e5ca4900b2288407e85cb111e293421c8d210bea33622e5ca49021234dc41580011412172c622898b14a2226448b88df020d318e014802706c631841968a2918c60e7a69cc9fd1341348601480271a4134de0848a1900b22884014802707ba0f945128a1d065e0d8c49888ad12b2223c4498889149a29145288439063e11ac24d4d3588d6219a698c029004a08ec37c827699a3334413b4cd7805200943798ca1863e09ea64dc6e50e3e1c6466b8a39147a0e0c335878b193631c2508cc4d134101660848a1907c620ac41480fd000228246988a25020e32e462c88df08ba08c444c88f300b234ba488c3e3190d0166372810900b2284401480251942287413b890f122222b445789a312b634cc522831f0942067c0e64d338dca1c5438d8d2d9a5a28f2698c10914320f8c4158829122e34be6228a5099cf0f8c6224cd78dca1c7c38c8a39147a31c43c589a710ca22c4501491788d61b940848a1901fa284c5058029004a008c6508a1d122e291418f827b122222bc4ad84a100a2071c0a249178dca00a40128cd70e2a1c6c13b8a3d122e28e2650c6e50e3e1c6451c8a3d18e2339c6504d2d98e228e2695c2310d8d34a6111871d0d5d349e33b881c9a4b10e45264d2384461c7433b875d0d5d346e3868a2c99ef154c67b48d3916a279a455c0891156234a68bc42f07f133be40d873e99b333cc51a4ccd895a13ca661c32f06c531761eb882a97df112442c410981fa320408449179a0e31c2084c10919dd22863b88078835722d448b41298eba2012084c129024e03f4508800114122fbc5128c5d105233ec1ed8a21143a325c5288ccd08ba06ac2368465021228a4471834b1142)) (q (ReplayFast.packedGroup 6 0x2ac33288931bf216e270cc45d073937e656288311c322aa46fc80fd158a20c44f689fd13f638842358e1d10ca0e9c3c5882b0e222af2710caa50696387e6938ac09c3b27b44fe89fb13e6278c49e846b071a219411887890f162b0455e86771c371c4436d4e1981fa119465b89f313da278c4fe893d13f621943c4878b15822af433b87110db620ac11883a7072e0e345524d8b9b162ab270acc7d1041362e6c58ac90c3217045584e0988ba3822709c4ef0b6d3826045806708d611945528aa9069610640b480c70b71362e6c58e091581272e4e689ca9c23223c3324e09811a01a450b808f00d61d9433b873f0e7a147c00f84af056a37d46004d8b901602340478e091c2638445648e151b161f143888e17911e20926c5c06900ce220442a887b1b16114c200881c9c2b0234047884d0eca25d43e04e13811a023c33b86750f81384630c8da69c1f13f413d4e0d910a1992705c3491039382640580af0156381e44886649c0b11944324e038e261ab2700c815070d233646680889bf71c3c3564be58f12201a456cdbf07111cde39b8481154a17c45668be5156a20c4444888b15922b141da88b7157235c44ef88ad13de37e66a48ac1154237de33b8df5868a20726b8cdef10412f96566873709022a94444888b15922b141da8d7117ca27bc45689df177e2eec6fd8abc97cb206c40585f114b2285c5608be50cee059455c85ef0e921cec4258421083935c64058a59142e20745fc840f1bf12f1e00e81651ae11cde4448736915f22bc4998bf306c11cde4058bc71bee202c046808b00d2019c43f8e01082e10646fa816900361cdc40e4df582ca37d440e4e01901621fc5628ac91bee17c41a58351068a0d4c5528aa1075e221456684391c022b041a28aa106962a941d78a59142e2fe440585f10f5e37f455e8747177e32944254e01811a022c0348067156a05a4418841b1a920adc4f787af115a2af46ffc9df177d37f628e8be7082617ba6fbc06900ce21446fb834508b537e62f7851d158137de428806900ce116c42884211112222c405808f00d6019c43f8df91bee18926fccacd0be2181455a8831108e27cc45789a5103a37d407585af097637e45604dfb8cea2ae26fcc669158a1ebc33b8ab9174a1d243484df7903a37d400e81650bde107c39c85209beb023c0468a59142e30c45f287c0978f2f1c43f47378e6e0ada6f9c0ab01520f8c6eb4917922e27ba6e9c7470d5d372e419842f108d32de4198cb69b9320441c34c2b84760e2a5e3c79f158122c640c827718562742405c651178e202c4148ac8901719446e98aa50c72372c5668ad11162189c2f88ddd10152f1e3288dd3154a18e46e58acd15a222c431385f1074e37244058ac8916f2eec3a48bc6901720bc40588b713f634d2405c82f015e02b44ee89ed1042210c372874710162b146f7c70715593726552882f104a1b946e485bb09be37bc55c871b0e221c7c5628abd153a1e2c11d88631be336dc3634def905e34d437289fb140222dc45789ed135e210c3a48ac50e421c5454e8abd1bd719ac6af4dc9904a0e9c552882f01fa37ac6e48911154234d421c8dda9bdb31344f64deb8dca1c6c388871f158a2af454e878b0476218c50088af127a26bc1c588150d8537a642382091bcf27e4647835e9bcb27ec6f1c9fd138937863e2873c9bbf0d1420c4ddd815602a41d383af07762a8454c8dd781e2051a6e9cdd31592368c6eb4ddb87a2211a6ebcddb1bae2b1431c8dcb159a374c5648ad1105e189c2f880af015a20843728651101620243a3878910860f444314ddb9bae2b1431c8dcb159a2b4441786270be202bc05689dd13be22dc45689fb13de218c42187890e8e19444034dd9978e20826ebc6391b962b346e98ac915a217c44178dd713de22b44ef8aad1b461c1c4104dd790861d2455c8ac10cee352440e83431541374e6e98dd58ca220a26e9c63915a2372c566882f0c4e17c41eb83db15422a7421c884713da27cc45b88af13f6269443188670f121194554834b1ba62b1444980af015a20943728715100e1c6c55e87471a722ae26e9c78b158237466028abc9b9f02ac0548dcd82260f740a24dcb8c3222c261cc685187137260458a5900d6285c08e801d0182135c2d74dc7865e0d7a6e2c4210e8e21526c1c4df1b0536ee0678bf49b4702ac05483a7076a0f346d18aa487d30fa407883ec9a73082462349399a7224e2458c639116136c639b841e9b3f099c3ec49a78e8e1a424d1c0dd06c5262611d86c291632b446cf8ab10c4e17c4328862f156a162441a8da7159220a441289a3157a36ec5508db111622a741f28db891632af455c866b0dca082455684c5189226844d388b7116227444c488190b4e0cbc06e8aa507ba2a626d8c71f155a2a746e28aa507ba36c26e2c3a7106a0cbc11d8dc388d634d46e0c3871b7f28046dec9e3127936ee4888db99532170c5564db7940236b64f189ae93472b0433e89a319930cb440e49a38b1220a441286e5155a1c545628719153a1c4455c89a30e8e215421083a71b5a36d46648aa09b6b08241af8c83189136b63a38829074e1a2c42a842119922a841af892f116e36b2664ccfb154a11ac18f849b199236b24d1c3a7063e268c1048aa1122236c24d1c4c50d32268c456890f138e09ec6d9c4ff0fbd36c62e18a989b5f) (ReplayFast.packedGroup 6 0x38c629c8e3088af00cc22b48978cd619c4339800d041e225c4f488fa9dc7205419c820d0d253b86168832a9dbf0d2c73b4edd80ee116a76dc6410bcd3b6627886e29daf37944324ed589ea1f5a769c51b0cfa1ec439e4ed18e3220aa767c6270cbd3b362ba8ecb8ae616fa764c35f1267278c4994ec7837a1062762c7610ec601e2761cbd710a93b0615584168aef13c42bb48c99192022275fc2d7056d3af631c887a9d771afc1c34eb98882211a75bc2fb05f20e1a75ac17f06c12316032899b11893ace67188209d631d1c3594eaf9006150c4044ead8e3e20aa755c66910393aa641788449d4f19ac5af4ea58c5e16da44dc89b00193a8e07e892789be16f245fc065117e249a677ccef082d25a64ed89689d430bb417583869d3f033c1b0496793d6259a74ec1e904593a6e0f881ef082d3a663c58b6093df27c44f788449d2f0b4c20b4e958f1221fa749c23d0ce61b0a748c2b3082d3a3e1a284169d1b190c43f4e8b8e42209a744c71f104d3a1e21088449d0b20bc3a488449bc71d2474049ab9bc626aa741c51909713a063ec88451cff328c4e34e7d883e105c0c48bf69cf71d1c3ef48a18e8e1cfa3bfc77311411df63be80770efd39e634986990cda132273bc251073926be4f189af0d8539d637f8d869ce70cdc23883f89ce3095c1d24e6f80ea01cc3c04e6d8c1e215c2f485e705c6062461480789cd706fc247c1c30b71123624780970919372640888151bde21924e6c6c7136326bc4d889e3139a280449f8dc910c939a618f84650935399e23f8c349ccb307c1af4e638c46188403c4e618c3a187c03c4e5f80ea01dc2294e5d8386124272dc6e9104231e43624e5986f20dd40c980f69caf10a45a04c3d987a395601986b09ca70ec4728c3371c9f117c1c34e4d8e4235ea4e9c9d31031392e10b86ae9c93221c67e4d0180863402723c7ad090621e2722c64b1845390e2628b529a87350c71fc02f006616ba6c4c8871b1238fc3d587ad0f3e2a1404e864d10f606fc2dc4e4185b6114a71fc8871c7b18e443b4e3b86620cbc5904d89910e362271cc4890c9a21ea71bc2091c6634e271ac66b170d341e6838276919327a44644e3399060d7a718c4af0a4128463608a110d2138be017819319d538b601780330b6126ee4f489ba9c570cc41af4e29905e210a713c7471c4b0c7c3ef4e238dce1a424c3c9e3130d3886209881c934b278c4d248e793c6239a6f7cdef14051cde03386090e6d38262358e0c9b4f0f9c4154da18e7617ba39bc80b1b4e2b242dc80fd0b6e38245528acd015e02ac2f88665112622245628ad1105e11ac7068aa10e6e21944ff89f113de210c65b8ac10e922aa46fb8ab88e6f2b143c58da1157a13bc39b4e0d865e35241d48df89c13369c56480670c0a2ac46e78db89bfb1c6c4154ded905e1d246898ded1085369e6d3860500cd04a60948ab89bf327cc6de8388928325844a04def98321b026eec73b083d36863c58d95957a19f45604d5d8196059a6a6c7651bf927861a1881c917b19ac3a48d4c909b0d2c40e4737942e29646ae881c882b0e24408886480cf202c05780ab0152019c0358ab5082a2ae439b8ab10c4a19944488e0d1c2221444268ac515a22b2437d88351c1222f44328a0113c627842e2882115320e9c1da8d95028e368455248bd811e01ac3c588bd157a384c28f4dd198fa218a6d5ce1510cd362e1aa881c8e6f186439b4d75871230c607e85b897f3373c54c4737882a2ae455a880b015e02ac2f88acd1062199439b83a713f62b143a4884313e6278c4d78c31159222245fc8ad10b6e20ac26f8d13157a1c6454e83c9077a2a646f98aa09863368c39b49fb9126368c5644737901602bc0558665082a1cdc5fc89fb15912fe655c8893158a1bf455649fb8e6e10546ba8ab8917b1e246d54737901602bc055806b0cca2ad45668831082a2ae450b8a590be21cdc5648893111216e45628ad10b6e1d2426f884313e627b44f789e313fa27c44d789fb12b2344c55e84ef117a135c55485af08ca10a40608865093630c40108789063e2a7438c8a5584961b6a45eca1714b201ac27784d717f216bc0608c3110391cde405841515722b342f880af0156199455a883114aa027c5098821116e277c4f08ac513e2278c44589ef14022b446a48843108e32dc55087550ea6108421e8aa900ca2b041a288bd13d23824464886510ce158431580890f2e374220ac80b015e02ac2f88d8b159a199420a8ad11112222c39b8ac9158a2aa46f78da31b5f32dc6adcca5104110566c5806700d6189455a8acd1062202c2f88df91592105455e8ddd1ab62a846d7882113be387e4f889ef1a91356e2f8880b1ab5377637a8aac9ab710545648a59011e16dc27984ad0b5e2ab449ec0f11c391056564885d015e02ac3328acd0b6e16e42778aad127a2a8420a870f112924f62db8aad0b7203f42778d5b13e6278c49e8daf0b8e2a640898aa508d635626d7cddd1b5e2a926adca1714b2372c5548bf91c3d105607e8675159a2b2405780ad011a01a450b8a591c42368c6ad8a9d0e1a20844ef89e113e2278c4f78a01196e210c4238aa90e8e10841a28d27100a1abc3c4821d10ca008415b845d018e10526adc0ad0152088c357829905261d1c1e9823110862a944f98dbd1ab5388642e88949c3b171c54c4df9815e))) (q (q (ReplayFast.packedGroup 6 0x2c0c7b78b989efb0c7c24d4f7b82260e7a215c42b1ef308141af4d378eca34dc73188529eef16442c7814d179534de3bd867710aa0b7c16a86b30e7e1d0c268856f1a6d3dd62d685ab019e1a941b0842110b53dce45a8a069ee31c6c3574f6f863e0ef424d4f6d91b623b27b5c47107113da633a87110db13d9e26884b89ecb19d43564f6388ea11cc5f64f6187ba20a27afc14f17c53d7646d88c09eb702e42ee4ab5956a006400a801713193d6618f8a4e9eaf19ac5b787af16e13d563d78b169ea70cc44a54f51906e20e45bc4f4f91c623327a6c34d04b93d2e783894b13fd3d2661484b90a8e15144294f478cd6252a7a2c23b19793d0e2328ccb14d13d061e583c115dd3cfe79f83b9078a2c2279fcaef075e2bc279ecf3b1e1129a62118a689e7720dc41a8b3a9e7320dc7844f37866e0e1a79ac2a50e813cce2d784ad0b753cc6325864d00313cbe78984b50b753cb622f842909353cae1598e7c9e533ca457883cf15ad3ca61dd83b915a53c9e0de81689e4b2e143818b069e471dfc03c8f2189a61aca78fc309061a07e278ec2550dc53c6e1598ec50e7d3c66762873c9e2f026c2b6874514b20ad278ac83316813c4e02280410b753c465738e2515a53c3e4188b709e133c24786c46510cd3c2e0de81669e1334d45904ef59dea2e4272ac0311ca93c1e23888669bd72e145838b8f1bd62cd2782c031005e0de2781c6851e030d1c40e4eff906620bc5a44efd8d06207277dc67f0db13be61a3881d03da0dd201fc0a9007d3bde77b8af107662b4a77bc3c907622b5a77ac74916f93bce5948a8516113bc600f81f50a3e1d12777c6830d0a0082776c5af032a16aa775c119073d3ba6418883316753b9e25784cd1a2529d600d834914e93b8e21788330e922a1468a88449d3b01d40b34e37806200bc1be4d81808a010c3714d138e7a29643c34a958d66295e0f48a5695231c244104a8d95aa0f745844a898cee1cfc35781f514ad2a161048c509503151c2a485b294fb1b9c57e4a7996520f745704a7581d629c61bc837705be08a2536c51d0a2a177c26b85aa94d30cc41de8a6584120d7a530c45f0762126a52ec51d0971296639e82d70e89295e1698226949f0cdc22f83b104760e1c51bcce5093528ae5e1867709a6147c39e4a0f840e311a505c32f1dc527f63768e3693e31b9c6894021948e00824f1ca3313c5276e51389da93b3293c4ec49d79496275a4eaca5313a9274e52189d293a328bc4e849bf944626fa4cfca1b133d266e51f899a932b28ec4ca4991943e26424c7ca2b131d263651b898c813b285c04e4983942e260a4bcca1512f100d6506803492ab008c4aa49eb80623a724f4c2fd1b0100fe016803e809b00b4026404f805a013a025c0a1009501260508048809700dc0254049806e012204eca0f0139006600c809c802f005c04e4015802a0272010ca890041278e53a802093b729a401049d9952200824ebca8d0041275654a802093a72a1401049d194e200824dfca650041267e52e802093372a04010499594fa00824c8ca610041263e5368020931b29e4010498394b200824bcca570041024e0498020812302440104045808a0082021c043004100d601a802092ab282c0104095812a0082020c041004101964aa8064801b2554006495392aa254a485c955121502264cd8088914f266c45348f9933623e2461c9bf118522a64df88a8914726fc451434193b60d0244fc9db113d25964ed898c91ff276c47f48e393b6238a46dc9db11b522ee4ed88ba92c727ac4ca496193d625e248dc9eb123523f64f588fc91b327ac46c494f93d2253a48cc9e91231240e4f4890291bf27a446f48d593c623524a5c9f113a512ae4f884aa928f27c44c8492d93e2251a468c9fd11a1248e4fe898e859f2584167418392c2060a478c9611295231e4cf88c6817f267c05f481993b2206246ac9d5103123464e88818919f275c40c45939306164a255c9630955231e4b284aa868324b41a042cf92460b3a0c1c8f1030502fe46a80be8113234404448c3919e0222032c8c700c9230646080649153230c032400d91520032453c8a70019228e451800c913f227c0064ded8dce37b2620c3ad188136d63828db4942319ac5084bcd80762f3245ec6f111792eae0178baa912f00a444b4e5b8cd6396a434c83710d1399e0228e669ce30d347384cc7868a331a69cc6ed1a7134ee3408d3a9877011461d41058072041261bc67d186d0c860528320839b028c0e640e3804e038a5e9c83717a508460148210841b00a4106420f8052083a121c03b0485090601d8240848b00ec12244e7807a139a274c03d09d1132e01584ca899300ac264457f814e15fa025c02500950126012804881c3009c0704ee5905e2f3a770c82f10c93a761698e9c9b0302b47704ccd808a3332697c0331a5d350638c8d809a4300cc69044f38082350226cc04509e5014601984d8807f00fc0284587815e161a07ac02f01e903de01780f681f300bc07c4329815a0ca20eac0ab03a9013601f804c809f00fc0274c35808a30d208ec04102390986021826084b7010c12d44d58066135207dc02f01f50cae056832a845f00c4117425f8086097a131c04304c50976021825c89b700cc26d44d78066135a26ec03309b908b6018822c845300c4114422b806208aa113c031044d) (ReplayFast.packedGroup 6 0x3d8457380dd16ca39b469b8b90a183185c26b4fdf90c61e2c5c348f9906e0cc48608b051536297c5818b011e82119421188f910ce437c4328cd30f121e2c57f8afd0cfa433457d87650e7e2bd414d870707ee3f7c41050cd88460cc45dd89df19ea24b46aa83f707f2080c10590cc91f3108c1988a0113fe281c4998ce3125a22d46aa836117760fdc1fc849d03b60af40b9819d025a083c0e688f9120143a631d86371f8d43061de88370662430285fd0bf2179233e60588cea1cf00dc01d8a7b21cb082413b50e3814e02943ee50e196a617045b150df906e11cc3c9886499571de465550dd9fc6082455b50db831a199a86cc5c1169d43462e38ae49017202c86850d7805e00cc51986190b65202e05580af1016199a86ac5c116c9434e30c85ac817f162419880d7029e02fa868c0ab015e1992867c61910ad432e304862f0cc143162bf806513014006198842d200143067cd90c521962a2c5638465218143360d488caa1972a444f390c9916a431e23290bca18b0ef441b833117322a1c5618b5508ca108c386882113be277467a892d18f610ac8498d549f370ef47cd90c3906e119485e8f739ee6219a7cdc83717322d543868f9aa1833dfc21190bf92b625644ab8933125a31ec2158e2b21270fe484983f6a17b108c7be50bb94d22d7a85cca6916d93dfe2118f7ea16f1c54415505f869a417a85ac43121671d444224d9f9a1a1d246cf8c46a1630bbc17c8278a15f0b2c42250ad93861e62855c5f11af934ae26f8d2aa15319cc11a86c2a14f16ac852c4af214714e426b4e7992ce2fac1038e78a14313145ad509f8c1e16aa7eec1fb1fb9427606785b0a13702c40825063a0c6073284cc8ef124219dc5f387430a2a423c0fd836501ae16740a988d50106425e0f2829ca0530cc42f885d10b5a0fe40679028a12b24cc1b05005918a248421783312009424e669886503fa06a417a88caa123328c49d508f89aa1aca68acd151b9542361e18d46a02334541b0500598a240148084def8f2a138c6f78cdca1170c6c3a887d8a113009c0148364a10f414c5734fd585361e243c9829d1242231455f8fd5157542164db8756a107033c81850818e2220aa83fc3dd105525b64b684e69fdf1c447f7507d88ca3dbe2118f6ea0f719ac46a507989be12e2833d0670bcd41de3ae86aca0eb1acc839ca570e8541c61a6906f8d0a2072836c34d184941ae41b8f0ca0d306f40665067837a17b2832c1c10b75418e46188f6a0c30964371505f84a60e7282ec187018603d282dc92d12b1416667a8feaa0af1bdc11d882117ba3cda827c331209d415611d8b88a02340441fe50539f1e2cba828c76510b1413e2168eb4a09b14d45f5504b8eca1aca824c9e518321b1a823c29b0e7d4116002829ca08710c442282c107ed41066518cb6a07f1d545074f6b866e3daa1fdc3f707f60cfc0a9503d8dee08ec5ef8820a077404c4335039866e3faa81bcaa1002a006400b89be95132a2440e503587a2219a819cdcb206317c42d6502f8cd61bb434a5005834e4012816c2f3053940ae198842f1b96211429a8c67204a05d40bf83f920530d84813c9331291409630088a9132d408e00b8990a043005c4eb501f927624b41fc501d99463faa633c33118cd3d767ae80e2a037076c15e829ca0332f1442250178cee1aca80ac113073e16ec1d1834d069e16ac2568042a027189c7c7501183fa0a72807c113028540362d68b66a01738ac215900983fa2f8a803c4d10b554016198842b06c222a405988ef02a5164e003800b0b253ffe198842f2006334c50089ff1266328c4968fcb0856372c1fc85fd1ffe23a46a85003866210bc46188c911de400c6e588450bfa17fc6a88c6788560b04633892ea0070cc44f989ed126625147ff83f8a003037c1b24fff86623f2c1b080d702a53ff63358db49ff70a741fe4ff996321e2c58a4ff781fa22b27fac85710aa1dec084499d8cde19b444d462d915626743164ff39e9e06b41c4458b8b16163444d4ff18cee1aba7f7c6751ed213bc61e4fed83de0ad27f5c93b13fe0e2461888669fd3117c59a4fe7869a0d3c4ea4fe584ae13c47e34fe38142029413d4fe185de0be41394fdf99c625227a7c3891d6e3d3c0824fdd89761aca7edc42110ad2fe65fc8aa49fb3390c34c4fd7829217a27eac67d0e7d3f4e26286989fa328ec3b28a429f9f33e41b04fcd8d0a0aa439f4fcb866210b47e4c0df06c13f1e00c801500853f1602382789f031ac435681e71f013f0e48d8bc89f8308c41394fbb8cea1d747dd4fbf8cee1da43594fbd8cea3eee38786ae91a7082438188d31c553ee610486989f6f0d847dac0cf0b593c2e2b68e309cdb183c42b885305c638b47368fb3032601e461485ed01863c2a7d9c60f0b593ec6338867317953ebe3ce86d89f5b23c45034fab8eca2e5a7d4c3c508570cc4215459f86c6204c2cf86949f4f277463d8f0c9f4b0d3c40e4fa399060d8a7d0c1e90d653e7e2c5858d113130c63138c309f3b164444f4f9b88ca0f2c6d54f91878a1c0c7c84f998eb201944dc4f97957629fc5f64f95841236ea7c9c70d169d36ee6768cf50d2a36ec1b14f919042277c67a8a689f1f044c2dc4f8d8b1e252a7c5c239046a2f2a7c4c42306c137466e888209f0f0f044104f859e8220827c1c6b10d5a3e0617082269eff)) (q (ReplayFast.packedGroup 6 0x24cc6e991069dc720dc4a48a0107f2437c66981a91791307e60f83609daf23c450e8a9b085e20dc1988867140227fc4998ce3194624b46e590b507ee17d42fe85ff15f223144808fc31e7e0f1c47c8ad291e3297c50e8a9b085e20dc1988ed716063b8c47889ff21be219466987890f162bfc57e8a8913e627b4499894507ee0fe40d488c301122374490901b18a20d940598173077e038a544c67d085e20dc42287470e922bec3888a889dc7287454d842f106e0cc44338a0113fe24cc651892d1b96211485a83f707f205d43a78749204a22a446285d311ba240446a81e5041e31441b2812f1f953b5e52f8a1d153610bc41b83311dae219c86f886519a6189c47889df1dc627cc4f68933128a0fdc1fc81a9119a23fc7e18dd39ba63cfa7e1cbbb06be076c15e820e9dc710bc41b88450f963e1276bc42f066228044ff8933194624b46e58845216a0fdc1fc874f0e9205d445488c5204a237448085d311aa0794107835f06ca0f1c7e54dd3878e3e3c5694c679f1e171456948f98c5e3e3a465c1df041d10ae08388cb11f210ac23283bd18cd23c621788370662328c4968dcb108a42d447883f90e9e05d48124c679ba63f0c6338ed71fe624bc7714ff39b9617fc41b90b50bfa2314490842f0bea0cc44a28c7b1fe60fdc86f90449dc7319c8848dca98cf3b5c6e98c669daf0cc485d8c5e9ba73b8c2178837156e3b5c55d8711218e256c4ac86751266328c628884503f6374a76bc6f30f163b5c8714c6798ce3f0e86489f898cf10bc41b8dcb205623c48148a72885723e42328ac3148a2a1c7e183bd085e20dc198842b085e20dc1988dcb108a17f42ff8c67118a2fac4db8757150a24bc4a28c7b07ee0fe44328cd303520bd45e44fc3877a2b0c543842f106e0cc47e1842b93e627b4499894518f6314421590929f872d945618a45085e20dc6e59029205523e686188f89f371d243ef4f7f8ce2235247cc42f106e0cc45228ac308ca219c50089ff194624b46e5884520860fe41de81750a6a23144db8933150a1d5a465c1071f360ef423288f91f862b1c5458a49085e20dc1988f7f0c5218ac47889f313da24cc4a28c7b18a210ac1fb90df03fa232a478c62b0c5210bc41b83311b9642d42e885f90bf60fe45f588f11792281c86f4f7f91f23f0c5638a8b149210bc1988b751efe27cc4f689331fe60d845b38ffb819e43ba7bfc8f91f862b1c5458a49106e40ac7f989571efd3fce21788370662251463d83f921be334c0d490029fab1d243eb4fc3885e20dc19883c50e122a444ef89e513ba328c67a892d139631ec6e58845216a42241af90df209e1d1c3a781fd1f860fdc432878b1fa93f0e8278331085e422441b886121c6354480289190ba23fea47ccb99078a2b0c5228a87085e20dc198908711f224bc647894518f627e41fb83f910ca372c17a81a90ba23ffc81548f99732421c1e2842f15862a1c313833106c2033c47c8b65211a2b9c82983c5085e0cc41af8fc3085e0f14198836101ae423441b886519a6442c6e589f31b7a3fca885c3c522130cc421791078b460d8247cc3c511f1421e2388627210e44162e38b54a20714d4842c8c5210944062fc85fb1ec543fe4f689230bad43ee47889f8a19b1c245488c6f04f13f2e0a7814b01c522ce45985009f8728046de8ce31e6e09a441048f98b5a17c46e58b5513e61c3475948df8e1a2d52083c8f9020e2c1458088df0c4e223c52f8a9b106e0cc41f890fb08ca108c5048af90c5218ac7e18af70b123f2c4978cf5128a31ec468895907ee437c0f2849b17920c7444e4fcb8846119452f8a9b106e0cc41b08fcb01ba035c5698f6115e243346de8f4f071221940828a0711ca22d446190fd862e126a866c46512b6280424e90df20c5351e1df8d4691bf108c23288370662219c4ff892d07f2281c45a8a011b7a24cc4478a0906c212740678173016606748698af701ba2b4c0e68f6111e62bc446f8105071142fe44786190b66293e33386610ace14fc2c3410791f220dc19890cd020e2a3c5658b9b08ca108c1de90be820f293c447862707e243ec5048107217733d44ac90c69f87223c30c90d30b723f0c09986609f87223c30c90d30b721984060818d01e9041e44788370662041c314862b1f8643f485d8465084629a485e8361211a29ec55b895b12ae035c5708dbd18f63d844328f4f165143f6198842306c2033c8694fc38c5618a4215888f106e0cc44ba8465084642f4715895912ae07f44968c7b07ee437c432878b053a29fc55d8fc29eeb32344ab4107906e42e423290bd12ea255c0838b6e949f0ef4211846515862a1c4478627106e0cc41f890fb16e618a43158a4f125e33d44a28c7b12b20fdc1fc88650936175417a831911a22f240f2889c949f223c41283bd08462b0c5228a87066229a4715836116fe07f44ba8f7517122d942c4908d01ae2b9c7b08b2f149e08ec18a8f37179224ec44d8671129543ee304866110a6215c0c790f985c6114a87bc6610cca15042b28586a1eb41641b150f38b5a16bc30b90f1895a135a877c6050b5935d65ed8d74a19b23e486690c31735433686190cca1db063c875c6610cce159c2c350c3877a430a7bac6191ee94336447883706620fc42328423077a3d0c4338b7f1402281c4998dbd116a38ac1b0849b04ce3cdc5978a47158a) (ReplayFast.packedGroup 6 0x286a8b1c46b070d381641b8e04a2c316941b143938026004400783931ca9457e4178d48a2bb1c0c1048d799af220828acc1c3037a106a09ec02f005a07440df813c8727004c008800f0726455e4eb91518b82274272ace3f13c538de3d687ab01390e4e1c98a231caa38dc1a2806f00da321c22c4fd18dbe1ea412d4e558726288c0098011001e36ce1f1899f141338fc51985c3145d0e4e007801100260e4c4ec888f1411290e336866f11312826412800f0022004c1c989d91c7e206c03880311fa238fc519800f0022004c1c989d9065a28246d98a4722a2108442a875f148536ce5178e3f1466003c00880131b663954719c3e5105136ce3e48a2f1c7e28cc34486e5001e0044009839313b20cb44c8872704120c7c71989a919da06ac64789c704f60d7c21088550e8e36ca719c4c506ae206c037806d00260044038800f1f721d1c4e9885310aa114c203873f0e861ec4304851e8727004c008800f13a20e4c8ae8a3b1c66451e37280130022003c444889314a6008441784f90e922f3c51f89f30e32447c4c84e33905210e471f8a3322ba28ec262915907261b9419680130022003c8a380210e92455c38c8991041238cc7dc5157a2ba0e4c8ab8726a2bb0e4c3728e3f1036004c0088071001e00c484787110e3e1c6c3a3899b132200848ae882900260044007899106ae285c21c831f22b6294c75e8639072216e42db887707ce044461a515d9112294c21c831f22b720bc3c58e80a2b30e9c1df8a1b22aa0ea45135155805e00b480743938b9628bc8aa893518160e4c50f882b22af38fc51980130022003c1f28e558b86267a1c9c81b1caa28ec71f8a33145e13140098011001e09941048c811f7240bc3a38749147e291c4e9879d0e7e1b6c41583050726096a8aac81b1caa28ec71f8a33065a004c008800f22aa037450d882b07ca264421c8a64a2ab0cb421c8360a2a7071c32f51518e36451c51d514f863e29828a6c2090dfe0c7c88b895b09353f4651d86891fa2423a8a5c765211d45263a48020a28f004c008800f0e2a1c844cd89911ffa28ba8a2c0df2287131c2608be2a2831d1c3a486b3147544fe46889eca27b15b42f6513b8eaa10ec42551398ed21d9c03c513781e20dda89ac44f08a201e2625c85510a6113c2288c4a98d7215442986af032e31aa898c44b089a44c2899c941103144c673180790a8e214a736ce6d0c1e215c429844b089a151c03c512d85be44b2897c15d0bd944b60c4845aa257106416a841e93fb0cbc21c89fca25310a47ac51278fae31dc41051259bbe10741838ebea247088c3575121863e1c243ee511f88720ef410491169bf311ac1978df91dc9447673a911b99da271a73cc57f1cf225fa88cc43d0396128a862c845108610f421d852d2189445e4d289330d26445640a835ea17f1864429885705c642fc03c91138a8606de32e8667036e075285fc18f032642fa884c481082d233e2628589119e1a427d7c2230ed21d9c1ba8379032601e26f6c66f066623525f0c20317c1367e33e8fae92e310fc3aa884492db19bc199894a89f320bc3a4866b0dce1e2c6cf84f90d8228446f689ad1b5a00ac2988ced19462724623884521c61f5c0c082c900ca33dc4c084fb0afd13e63c5882f1b3e218c373866b0e9213e42ae89711392271c4d28ca30d22210c253896d0a62259c2d084c89dab0f5c1ce49ab807a44224b8c82f0f16367c431855d09f200f443289ab035e1b9c335874921c61f5c46488ab12fa25c476a8691181627d4421852d0afd3b562ae84a709cd367e3c586e70cd620bc3a48a0113fe280c4d28dad1946272c623869118e234346cf8843108a438c16481d90a62060446289011dca083227cc78b0dce19ac417874909f2218c5008a03134a272c76a869089f31e2c41791130f161b9c3a4911509f21f5a88ac03d0f161b9c335882f0e9227244e389c5134a328c63d8c470d2231c4421884510ca0b242618181135644265f59108a2271b9c335874921c627244e389a519461a4445e884309762abc888c5f10b5526ae3c586e70e920bdc1768d0d13561f62887c64b0f7221fa886c1b90239442e33f868113a544262ae90c9835e2f22863c25107b60a52861c0d1066a0d8206cc439077e24cc4d2836706be0364068881506661a4c34a87530eaa12f45f14cbb8b5a16bc0cb8cbaa1771a9c354854aa1331c0c41050938c321972846c01700320102844c62919b9421e2e18b5691a70f1446950538f3a1b6a822c70d104140ae2dc85bb205315c466650058dee2082801c5c71695400625d85aa9fff134c6fd4ff3819e16c45b14fc38b121762771c0c101e9374e6e98aea9daf277c4104dd38b8e2d62478c6190c0a2dda083c10708562c0423288f09513406c1fb48f194be287454d842f106e0cc44788dd316063b5c43390df10ca334c3c4878b15fe2bf454489f313da24cc4a283f707f206a44618089179223bc490901b18a20d9480083a701ae054c2c488d5133a420457d4ed78b2a287454d842f066228044ff8933194624b46e58845216a0fdc1fc85f50bfa17fc3a3874905362be445488c515f6426457f4dd391e2297c54d842f106e0cc476b8dd313e627b44998ce3128a31ec1fb83f921be334c0d48bc911fa3d047e14dd38c4e297c50e8a9b085e20dc1988dcb216a17f42ff8beb1dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x17d46d9898d0c663fdc210807113ae286c4f388b500663194523888b232d31964cf800f0022004c0168a23144e0cdc4c78e5513b2364c2f88e2d146636cc2fa898d1fee1084640806d0c6601c44eb8a1b13ce22d4632803280e32224488887b0cc212140ea4033801e0044009802d1446289c19b898f1caa276440888450e8e18cc640803300e200c4793849d1476071c359865f0cee179c2b185209fef00b45118393005e00c41bd4f27801e0044009802d1446289c19b898f1caa27644088c81108a12743a481c7148e222c3304e55872600bc018844906f5364e4cf8811005a288c1c9802f0062364c6d9cc81005a288c5138393005e00c44f989f91b7a338c45a8a1b149636cc1bd8a3f084245941c6499f944e267c2358a53001e004c0088e55110a222c4ec802118cb004c008800f18ca3c163a4914113a619dc51d4c65802600440078db313ae320450d89df1946279460c802d14460e4c017803106f6108463289cb144e11ac529846908ce117450a8a0d00462114425880d1e4e17c443f89d31c5a1e243d78a33224e1f644cd85ff0bfa0c743608beb0aa22f2272ac99f144e11ac529845d1d7936ce513846b14a622248cb499f933e32060168a2307260e9c782499f805a288c1c9802f0026004400780311b6624ec49f8dbd128233b44c28c1912b6279c50d8a4b06f20dec1f083e3084226444cf849d09360c5418f83190392072c5238a3f1126320467e899b19fe28ec3358e55142a283401186c50d86157c5e48beb098e40bc34881ff0a6a162c09685a69ef33fdc4cf4db3802600440078f7912b6338c6d989d7143700b45118393005e004c008800f00620de48c18a1b07be2644410870322f628ea7fbc5c51ca936ce0168a23072600bc0098011001e00c46d983789fb717d441888469ef3289c1c4802d14460e4c017803106f610848b24a3f805a288c5138393005e004c008800f00620de41bd83e10842264424d823b063e28fc62b8a469c6f10d47bc4c1d886a0d7c50bc2c30935282638b86da8fab0ac420f409d91fe083a037c55d0d8100b6037806d06ae027422d8c1d14a618e45048a1b005a1f54513839300de004c008800f08ba117c4c78417233e21fa016c02f005a0744088813e8fab003c0098011183a294c31c809d13b210e45048a1b144e0cbc1d48a171c6e20c44c68cf30b6e03f40888389127636f44a08ca319ea256c4f383610936459c42587d510ee30d475e47d58026004400788891116275c01087d5104138de513832f0752003c0088013013a276421c8c1d14a6325c07e83891c1a24ec2f88cf51c5a441c5194e1f9c3e256260ec00f0022004c04e89d90872282450d8a27065e0ea450a8a0d005e00b4235882f183a0e2407e813f038e12744ad8957126631ec1b0886519a611e46bac0b11e9d30764178439142a2834011893b1b7a328c67a895b14023b948af835f23421274433886519a60b2c29a817b05de068c5f6409d9412286c00780130022289c19783a9005e00b404e8a5308d63074313862f131a20d46ba86571a6a3fdc09f4d75813a294c007801300223074317898d106a189c513846b1412286c19783a9005e00b469a8a01140e36f445a838901fa04fc0e386531fb6127260eca27013a294c235800f0026004419783a9183a223c44889d7004231946afc8211aea277260eca27013a294c2358a091436435c007801300220cbc1d485b901fa0e2449f8c190b6e137c60e899b22ae0e4c0098011001e20a41f28825103a264437286691abd30761c98a2f0b82292c41286c91039050e4838242827b0c3c249409d9412286c0078013002200bc8698a27065e18e4442887710f6465c1878c1d13ae027409e813702224664332413d942e00bc016813f0b7a074461a409d944e0c3c5048a1b001e004c008832f075200bc0168143027a03f404e8e3707121ee401089411336279c5df4c1d80260044038800f006231141f28991183a19a48b98a3b2296274a8cbca27072601b40098011001e117422f887b10f2263c31e863f0c66465a793c39300da004c008800f0c7a18fc3198f27013a263441c89d3131e469e1588483083d307644488250dca01c443b887b0f120c3c60e8a3f19fa1ee404e858703a238428d2c43908d60cbc1d48a01140e24cc6de88b506be0e1c8d1c267234310e424d5009840a40227e4c4371f91355e1d4845f1aad467e184809d0f6a0ada8cec86719a618b28c1ce3f2305466e07e8c96a33315a404e51979e4e0274184841ea32b071c33051938e420f9a8c8c829104a1c7c1f3518f8e92212a8c6d0111089462e12d86e2a2f700cc01886e50dee45ea23cc479071206b443351898ea63ee42988842a30f02cc0a850b3887e42ca8c2c47902020e22024c5010b8e01224a6c8a91299460e2e28a32a303004400780131ca945fe4cf85c313a145f62fe8842a2cf004c008800f0be2168c8b34c658dca00cc01886fb0dde31928bdcbfd147d364e6c9837aa2f323444ee4cbf84760ee465f8a90983b08ec60e8393074e0eac7828a22a2cb459424e5177894205e424d5175910a21da8b9c0130022003c33589d30f5e28fa8b8c3171d6e1f628b7c63310f545568aa8a1aa28300cc0189140a2db082c21a835ea2d711dc75b8864a2d30ac439f51679c5a278a8b2c1c701fa00bc0168127027e) (ReplayFast.packedGroup 6 0x19e05780ab00ce202c4478891110a2b247678c4aa41f14742f34fa7906e3e9a5dec7131779483618f84a2a417475c43342818dc61b64140872c9ae323cc0e64c4b95a23654625846b08ca2a944268aa89ad302bc055862f0cbd019e304806698972b449058ab9158a365405680a9011a01a4047920d1402338c6b883a7076a0f2c1e08aa5153a2a841118d6906860dd414787c5109e11247f68c4aa41b3654046808b011e219c4358ac1106e20d43c4876515522ad439f860920a2102c657520b958a1cdc37d80af01560234045808f0cbe18bc55a88351b4620844ee8c7b1a6a219c5528465155248261a58d951039481e1bc80c11cb1481625a84d8a4070b1c24d5201910a215a8ffc7470f9e2164210849aa3fb0e94140839ea3f7072424e4d958e6e36528fcc165083936565568d95159201ac2e085c715622a642d585ad01ce12c48f6867b130547be3a491ef0d2136764c6849c9b2b202c6ca8893158936566ce8ab9101636548fbc88f11122b3427c8ad0a3eb12c426d51f382ca17b28f8cdb710c947be60589f5108547b625884d6a3d712c48aa51e98b562ac28f3c0ad015209441ec8296a3cb11dc3c9886aa3c703c42d651e18d2a20541b151df89661cf28eec767099e1cf42b984b8a3b70d141a191d988522c82747c4491d1d428e5e190a2a3af281c8eac8b50935474e1d08a15073d47460ca8d2f239f007407b505b88be0cdc530905b07ed47361598742a38b0de41ba81932389472e1a28375239311142238078a38f0d1c33d837906ea1abc35881930a8e47161718078a38722ac4e14bf18d0a1cbc1708bf11cf947061588417061e1cfa8dfc719190946f642188470e9e10cc6a851bb8d161d5a63bc31f152231dc3ec51b98cf61aca8dbc549032e01e27cec58f1f3946d632f81b30b7946ce8d7861f1cc233ac8d8c44b10a946be42b8853089a33aa8d6cbd708a2215a8d5c9a51266445434a51a98e2e467e12786daa3331d4c6b25197954a005c00a801913b5460e1a3834917c146064328cd3144e0bbc5e4517f968e393c599517b805600a434c51738d16445289ed13d0bd1459e19783a9070d459618e8bec98971cfc560400f801e312a736c00f1cd944c60079130a26b003c89a50e9801e43a2846c00f211932ae0078caaa273003c89c4ec3801e3b0a7d7c00f1f5d31ae0078c6a9977003c65d50bf801e42fa7fac00f1fe9405600790149fcb003c7f24fc7801e3f1a791c00f1e4534de0078d369e37003c78d4f2b801e3caa049c00f01253c660078f188123003c0484041801e010204ac00f0129010e0078042808b003c0224d81801e3602797c00f1e5d398e0078e628eff003c3bf4e61801e398273ec00f1cf93b160078ec49cb3003c72c4ceb801e33aa084c00f021130fe0078c3e9803003c6004079801e01e25fbc00f17ed2f5e0078bd697f7003c5fd5157832e062c20d49fd875627f28aac54709ad452e29c851ea28f0b6c19550c98312059a7bcc2d3056938fe0078e3e9e27062c0b44e65875e0cbc73288209d17154c8644e3f8f121e2c6c0899a97c70ddc1bd83e104512f860078f12947719f43714a33910a214a425c4391095288e26384c117c11b7633e879d0db90e4e10381ff17c5008e101833306c5004e08d839e80230f6c745400f8046004c008800f0726288c51983d707aa3de44eb4a33802600440078e3f147628ca1c9c0130022003c8c0839322ad28ee51d89d08727452c1c94a3b8046170c8aa4393872628ec0098011001e20ac414888f228e27628a5d1810046004c008800f07ba45fa8a0c72118a9345668a8c50a24f19f43d99168a20f1ebc43c50d7908a20343494d0b8e2e342a863c43504160d9a825c6450b713fde26c85be9e4f0c6410382729e0b072c06d81829cab18ac4334e2d82360e926d9c60910a5364e27c80209a4b12f43368694990311bc5f64c65910621ea529c719218d292e1288e77143e0a3a523c6710ce6227a51fc5e7145f15d439e4a278342068c4334a1f86020caa50dc1d50cc92856185825c941b0c7c21c8e80933f126c422898d994625621c9c0130022003c1c98d2713a5163612e83a480db0bdc036407183c607641af406d85d6126a019c677209500c619d858d129500be0588be2805b169c2e280e08047003c0088013005a288c513899f066e263c72a89d910220e4c017803106f20dec2108023004200cc78288448067289c0198a5308d632040168a2313e627e467188b51436126c525831f07c2287a011c02d14460e4c017803106f610841bc8a270066294c235800f0022004c4cf8337131e39544ec8339067620544088c81142a2834011806d108e27cc4f689f91b5a338c63d88b51436334c4328867093a126c52582ef03460f844498cfd19fe28fc5e489911336226c69286c509c228ba036c02d14460e4c017803106f610841bc8a27001e0044009899f066e263c72a89d90be238b451985f5131a01c452583e3112618bc009800f0022289c19b898f00da19840ea81630bd101c60078011002600b45118a27133e0cdc4c78e5513b217c47168a330bfa17fc0198a5308d620446408a15141a008c50d89df13ba279c6518c7b116a21144328cd310ce127424d82ef03460b1c5f64033801e0044009802d1446289c4cf8337131e39544ec8c8100da364c2f88e2d1466)) (q (ReplayFast.packedGroup 6 0x492603380152119491e1048dc6a48b19ac9224e238cd6388a922c6c10dda1b9c5805243822216e2920c24d073948fe0c9845aa17b29a467c90bca473121c91c523d8c9648ee3da8876a4731edc43c523780ce005c00c801513b148963a3873d1de9488e0df8c34a4330c347e3520b823616e27e3c0671f8d4776033864d1e62005c00a9197008601041d2442b84ca10aa286c6830a193bae1a78eea8f7f019c0c380788f7b1ef404d87be9cf3029c73c514d877a45327a1c8371e850e4e0148392944700a45114cbf8dee32fa083c357020d410e41990429f1700ec7c5450d8a1a47726fcc3a91bf145761e2915c9dcf12c47734ef190363bc27cbca3d1f2d3ce61f88f389c6f0ef471b4fff8ee23ffa85ac8332169283e3768a0e9e2f15d478b4c959066325281fc6ed207d46a63d491a89d17029c7455089906a422278ec6811e393c1e41b8f069ce720dc73951cd8d0a47328f5c7af147544261a59108a12f0b0484b4f678cf23d9a7f6c3051fd9023e2b5808e8d431a848f54f7983d23de2886c0c72219442e33e910aa413019c00b80150032266a8fbc067002a006400b8d80a3d307041d24d0180ce34027e3c0171f8d479e2388f36a38710e46e3c3a91b8d3e86235823b22cd3c361a8881c9dab0d7c1b3833501c53a8602383c904f539661a1811307aa0e8270ec01b01e937ce1a18e59240e006c8e94da5906610bc8c64da381ba0eb41b04d958852453a6b6c3e3105535a638f8bf89a8303c4674c3df06f13256217884497f30f944154bab88d6459a5d4c34b1a4d2b461188c94959b10a4908898d229d25360f48228888725342214ac981e216c2562c2b30e7d2b0621c8209223e27cc86b8937981624da55ec24907392ae600d80f8956b117c6b649fd8e9227f2176c49d09460bb41904ab187c220a2556c32f07152aa633781d90d252a968e1879a95431e5c77082f7117d2a76676869095330e2c67482769457007407a4a139bb621924fdc721105526c616382cd094524f61628320917322e402548bf8cd61b0a405c3431da91cde0f38228815f0f2c84c40ad8e9a3542055c3b108d619ac376823b13621b0a054c75f10b1027e11d89ae811f12cc26c408d8ebe214a045c7211909019e0338aac80d71d1c60a40679b4a2ac40568aa900d62b24033833115421cdc49e85ac80cf01ac56480671c3901a60bd849c80cf019c56680ad155210a4419880b0e6e36945588d95015e02ac0468069011e197c313808b13e6280442287471e1a2b44445886f0c662b143a48ac115721cfc5158fa10569022e6d28ab101162a940358ac91b46019c56680ad155210a405580a91266338c04f8821028e1c341ec8a9c811701ac5648da300ce2b340568aa90852369455880ab0152117c19b808b1e5a256c4998dbd071203f42e38a99027e027e067836101e22a82045c0ad15520cdc22f806b1592368c0338acd1066202c39b80af0156027c046808b1426023c912865f15a22254313862f1e0e3fac3e48ab51402328c4968dbd19c632dc8218ea1208a17e42fd88bf064101ae0338acd015a2aa4214883310161cdc6d28ab1015e02ac444865f15a2189c23285ad13f62a9478383371402281c4998dbd116a01ac8f38389024e1272035caa5011a022c034808f00d62eac1d4903693f702b4554880b11122b4423280ab0e6e02bc32f862711262b140338acd085220cc1bf8abd17f22a744fd831f24152af64058893158a35041ed8abd1d5a47a2056d237101636945588067159a0234045808f1ad22b244498ac5015a0e9c4fd8a991be640dc41583a9077a47dc55249fba4462ea2056c0ab0e6e02bc6d28ab10cbe189c0338acd105e02b4046808b011e16b40678863140224cc9048aa513f636546fa51f7953a350438f9218a3d347dc55c51e7811e02340458da515622a646f990370e6e2fe42d6832f1d3d35a60338acd105e02b439b8da5156202bc055808d0116023c6d1865f0c4e218c500893319c6208482285c70dca1bd454e8a99157a479c55285ad019e03c44fdd037130710e4094c32f06c102b6560880b130627ec3c489831016224c56480ad00ce2b344458ad11b2a20844ef8ca302521d1c7728df5154104a63c481291b2a1cf485187371b4a47a2094c9831b4a2ac43c48737011e1d746b48a2b0b5502b605780ad0dca1c040945237a44a2b424c1c78901561cdc057865f1b2a18bc4c1881ca46b17ec2fc8bea93071cdc6d28ab100ce3654047806b1de20d4c2d589831dcf134477352338f8a1cfa918c43d245b17fc4234db9916a128a6d2cdb91b4a2b226e7c4bb0b4d36e69128ad11b7248b42358dcf154948b60558067159a48945688737015e197c313882f10ce27fc4a38ca3245948be8d28d34a45b02ac39b80af1b72197c313922515a2019c566882f011a022c0478dcf0c5e124c55a85f51fb6352465b8fc308422a8455481491bbd48ae1da838ca2cb0c5c8b252298ea20c743ec4f4d873e3d341d152278462459a912c0af01561cdc90ac6390cbd140e2eb88430a064852911c0ad01520e9c1e483bf153a2a846a08abd09f22ae4111871f053148863c984771dc1487e06e8366a43b08741bd521b8f2e3b8290ccab923ee2af290bc70b1943011c1e48ca0a42b1d1c39e5213905e218a908c83308522112767c43b0935312e2a985610fad) (ReplayFast.packedGroup 6 0x1ec4924537b91fe23029bcccb504f14dde326811b0dae16fa8ead1d513f14dd61a183d31ced4dce0e48beca6e30c7c740536f89de13c400a8044a6db095c34080170f723b629b5c18f03a94da61a183d326894d9e98491f70d9216fa9b2c2591fca16fa9b1c70915f93f5e65b83f90be23f5a9b0c7471fe14d7e14b829505b20caa9aec34307a649029adc07926b3134c2d5535780ea06342c3865ea6ab1a0433f8040a6a74b3c2d65351843a0de29a7c7b90f7649229a6cf310b7d4ab6240887ea09b18d495642f183b20bc415e904ca69707c40f58292a6930d241a389d4a68f03b41bb534584a20e829a1c5f50bb54d062d685ab0326151c03c533f8bd2179c0ae851500f14a3621c806d09360d7c60e8267209b090c946820e805f20bc23586bd0ce200ba163c439105e256c4f98a01234212747728d49058e46040bd904ca67b126c67c835e9d83112c76052018c32480299dc3db10554ce61e9834323894cde1e683b515ad4cd61e68ae4a657350c995885510a6188489a402f88720ea41978865140227fc50389331b7a328c45a8387071235245e78c1d06c201c40bf8535005d07160e88489021e0712999c14f13394cc682383f6a65f08541ba532d90ae214c995c775226948d6534866b1965440641c89df13ba328c63d90df246a44043c8862910c5440623a90b51072440446491bca46b277463d90df13be328c85a883910ce334c31588c9179248d48de53298bf62fb2972c45f25c94c9e1578016a64b186451953238f7621e2990ccab10b14c7e32f87f90cc14c761d08492a637160c32f531990b24c5e2269315889601e2989c85710a611346554f2199563c82988c4bb0b650fa61ba83e906f546ce44891b29a8b21946698d44a4070b349014a178592285a119c3b1067208cc8b1530f854e105a986c7a10f460052985d30b15f61bdc5bd530b8dd21c0c57e4bf197061c0c582406780ce2fc28dbc067236d471603391c4a397019c8e551ad80ce46b28d9c067236546be03391aea38f019c8e3400f80ce003a736c0671cd944c60339130a26b019c89a50e980ce43a2846c067211932ae0338caaa273019c89c4ec380ce3b0a7d7c0671f5d31ae0338c6a9977019c65d50bf80ce42fa7fac0671fe93f960338fe49e47019c7914d3780ce34da78dc0671e353cae0338f2a9e33019c78c401780ce005a00ac0670029006603380189e63019c7984e6380ce398a3bfc0670efd399e0338e669cc3019c7304e7d80ce39f2762c0671d8938be0338e2e9a87019c6a14ceb80ce33aa084c067021130ee0338c3a987f019c61f404d80ce0132027c067009d30d60338c3480f3019c03c4bf780ce2fda5ebc06717ad2fee0338bfa9e27107420b81bb1e254c260338fc7002a006400b80450dc14c1e33586e90d214c1603386110c1a01e2981c0f1032216b2980c3c1177d45e619883c122f22efa97fc2df04594aee03392baa5af0d2c64b86390232046c43f85b70ae6492496b8309083e06240b452fd87b23dea97dc3bf21854be64458ebca5ef019c89a885525eb0b841bd502180ce006481052f391362fac1998e36a5e321e490c83a4a5df019c7318782a5db019c11191230d62151c8e252eb88d62e72974cc4d17b64acc973c81507154b961da92e48a83198433285410b0d4b966368820a393019c8e452e385be065c22c52e1931a484246cc8d911e94b7e0338bd70e7d4b760338079021214442f3502380ce0064811522380ce0e8436f92230db54b6e2dc92d98182047296bc483082e0c2443f4ec783863b1a683cd07205d4b561d5823b0dda19ac1048695134226a45ed81ab191e0e1c139849506bd4b4e40d86df1df64b46186825aa59f019c30b861b00f14b366db88bea59718342f652c988d621aa963d2c5174620c45bc52c5905e20d45bb52c3973620bc5ce4d798df635e2960c067002a00645f052bf8e861cf418482b4a57b019c00b80150032263a95bc067256a4adc2278e60a5731cf495c8740a577013c14752b98d0a0c1c15a52b780ce4ad430f8ec2a56b019c8d68852a56708ec37c86c4a0d3206c0e09068a56315ac259851ea55f007c28c82b6a55b019c28a80790c16055c2f452ab8e321b6a954c11907494a9e10b8f1ea54b0d4c1a889bea5471eec43f525183724942950c6610fe6197a94fc133253b06340ea529b8e1e1b6a94cc5f51c514a5e155873ea52b063432f52938dd22c52948c30110094a3e2e38b0ca51b240c47d528b847608f4106528988760c7424d4a0b9aa2230446488ff141645c2636c9e7116a27745ed89df125a328c4198429066e32dc90890b51e6e0fe41fb853502ea354403681e118d9461e2ed85d70352461a943c63d0f5621da191c323100d4a1631b863b206d4a0e08b8090a50327fc5e9527f88e20cdc1c7527d8b0e197293dc82f1c520f4469a527989f22c6293bc2d1065149d605d8150a4e713148f752719c0a0f44908526f84960a52930c4c524c149b612c86daa4d715c4680526980ce147428a815d02ca01e45f88092a4cf4844932c3d120d5498e12a81f8a4c31bac508525f96160cdc584525d8a76148292dc3a91ac5496689f8842a4af2cf41048af29de73bcc578525587520ef4578525396861d2459e5251818e059a927c06710f6488c43b524d8dd61b9c5aa524b96322c3c58a88bd1619))) (q (q (ReplayFast.packedGroup 6 0x31f482254ad861e21daa55cd2f1d3952a60fc8092a94f2ce45b58107161d52961ea9454a94715d400c54a1837e06ec048834f0199527e0668090a0af2d1c5998b8d173e415c582549d996e2cf29c2c30f2709526e87885b6a93316f492885eea92f0074257948ca92b151426b5493813206ec71885ee9b1744d46c554919d3a151426e5035a06a2e5aa46d48d0bdd523e72b8846a91b062c0dd8166a9174144225844d080601e429c87429d3b18bc74e542fa3920dea9ffd405173948be417922e9d3b3a74a1793ff2913483ca32cc0d28b7010402285bca8230ed44104e9d9d3a50a4a17869d28261244a089429286b190c8fa5411a85e3a7434e941327fe50440e19450a82350bc74e869d27fe483c851d47728ca135274ed3ff285e3a74a1491f521464ffca149450a573006400a8045249231d28fad4410bd1428ea17830f2146516a78bcb8117422e7ca1a8b8a9d3b115ca08945b1d3a179c78b857523ea01dc95c4e9d88ae3a742f6546580ee4afaa2dc30f1e6a4ae2a17d3ff285e516ca3284d128df4f740b289d2a8cb4ffca1786a928b651bca32947723e6274c00c864128b33034a2c85e6a8df026c18383011c6247cc2f68093080a0574267946ea90f00542b691f2a90b47cc4e9548380e24a32a40cba128a62082a3fcb870f162e42a3ed461172d51ee79f9472a8f31f0c8fb546ba8d62d1aa3bc539095e1352a3acb3f0f162d0aa39cb451742041c58d5471968a2c6c19883f8a8df0b9403c546d968e2e8ca35c1071639516e317945aa8d30d0c90383a0a8b75194a2d84910136519e71885e6a8b7190ca2d5465813238c4a0854638662108c1fc5461962e041c5a04c6198c228a2a2fcb6b15da17145d0545d8136122aa2dd42f0d3a4ffc40e85e90bce032ca2c542fa85e4ffc9ee8165081e20742588be0a8b338c42578094a8af50e47d9545586860de292bd2571615514e59a83af163d514632092c0a89f16e42db9249023213ac022544d8b5a50e49ee544ba87243baa24d4410bd5511e21c914ca8870f7c1bb542fa85e4f740dd9441a87216b28c5c719231550be9ff942f08ae5044a2085e6a85f50bc22b93ff0bda05942079443012551161e083a91661510e258881ca85f50bc22b941128863b6c74e544388ae17b274ec019002a3a7426d54418c8250fe00c801513a550f60c49250a8772e5c41b8b40a85f025c22b942f0bd950e6061940ea86f3bd4422543589f22e62a17c05109ba007474e542580ea01dc22c53ffa7fe50a400b9425285d50ce21c8b12a8630864172542fa7fe38c4a16c62f0bcd50ae1a893fca853070ca13c1bb0bd150963429412a8470d441859421855a07e2a0fc483090a005aa0ecef51729506e99b8820a833225432e540ba802502aa0bceff106e2d1aa0ac5c515b1504e18783070e7d502ea058ba29fbf31ec7ef8b96a823070c0dd85eaa81f061c0b34d178662345aa06c56d0b6d3cfe79f8820a81720bc5ca540987c24cbaa03c3e106e94b5619792d4a80b2c1c5c28b8f163e27f459a540384c207e271ace3516f950064178b96a7ff44f476d856b0bca16da9fec68110393c3633d8f0ca7f70f04197903ca7f3113403c53f78a7e135271fce3f0f16442c4cd53f58a5a40926c9cd9313294fce03c85151e314fc60df81b9083d4fbe1858492a7db2e342fa8b6ea7d7051c756803ea7d308241de8276a7cf1ba445f93e598f220829f1c67527c316ec2dc857124094f7e31d86372707005c9c14777889e1ddc42a53dda27a38c42f653dba6920dea7fdcba1075e10845ad87071042277c67a8ffb06c14f663078ff510a61d94655818903264f5e89e85ed1c6216c29eac71d25d94f4e19f88d0a7a31ebc43f53cf903a0d1c1a48044a79b206c1bc53898cea092c9c453cb8cea1b64371871304b54f2633a8713278f085c61e53c586920d1c9ca53c3976603c42d685451cc644d49e0c21f06f94efe2db85b909e24ef60889248a7772ecc59253b99ebe0fe29dbc6e30dc219d439653b58cea1c4c36d4f5f82963d7a9d9c3cb1ef905ae0c4816aa72719349c9539991064caa9c9c64b1f8d4e4608583eea6db0d3c1a68be0a3bb06848314c1189123042798c1bd0696107c76382d5056d21c6438864d0c963cc4439886f211a477440d91f6a11b1934325908d04b24db440d834d272a1b8a9b6c259074a4e442da8f1ca11b0d3c00a825925513cc6438864b0c9a3cc408c834f002a121c9784f3190e2192c3268f3110f2121c9b6908d1e5e47da798c8710c9a1eec3d78f3126da274a438d39310e24eca9c9c01b26fe4e4c243848926dd4e4e9bf834f10fe1b5c954487190e221fc9c98e71272a16fa438c487091221c49b6936f276a025433f939907361b8a9dad08d26cd4ece43d887709124e4c61a85bca76310bc64a93afa1f60fe29d6c34d01214eae08985bd1d7a21dc2448c34a75312c42d553a792560bb29d2c24d07494e8e2d78eed01e94e8612683a2a73f19442d5539d8c7a45d29cdd2cf0b5a4d5c07a5399803213ac9a64a098f4a28229cbc51d0e794e562778044a727046c9a753919c5a0e94954934f26aa4e1c020538f8b8a170456d4e2d891238b29c6c43909394e2e90c86de977b19d45de53898e261b7a9c3c4ef0dc54e161808806a707005400c89d4a703285c18c827aa6ff04642df537d8f66) (ReplayFast.packedGroup 6 0x1c3c3898fe716062e645d08b45106e2164210831f2a6a54cc5984fe7a87a115c389870f18ea274434e86e510b21084a8a84d3226a3f9ca9a8ffaaa67453c82d8957053631ec39f87891c093fee7a090c91042279c45a8ffb2a662bcaa9ad36d10393fee0838aef08ca4eca7f3cb49173a2c7c1988ffb166a3f9c40e55159da65452a99cb2108d64ecaa1ec45713a2216434e8a3f09b250f2a7cc39d026a0e92986c17b0945310e7e392490745274662189d1261951ee2dc94198ae21362986d44d296947d694e8660a1932d0c0838b18a147031c0204fe99fd22d22791c465167d310e4e88c4298fb070463e4d99837216e263ec1b90bd5310e04c8e3120cd274663e84570d3a366463a8c430e3a1aa44e84c7d88ae1a74621870f147e1364a9d81b90b75274651f89d10e7e540465795331e460a948fa49d18f121e8c9868017257a4e0c811902113a238141e58c7ca0bf18d42f4816103621f8c3f286629b33115c621869d28ee428c39e87430f42419c9934c438dca115c34e86a918ea310c6cc94f90e263b4ca8a84d30b0e4324a3d946d28e6277477f8c7b2832189c82f50c9a1920fa2a7ccc751b32310c22b86a90d3a1b94395816709a628fca9e84d929f24324a9a80c90b7554d61aa953503ea07c4a80830305ca541c03c80ef0b5953e6a9f80150b5a546c07494f900f21ce418182e4aa7f4b2ca9f54bf81de4d4a51fc51b147d4b2e99394a8a0bf3c2456794be9b33417c63a84570d3a1c4c6cc9538a0bf31d422b869d0822059c269905e945f146c517505f8b5a53d428d808f259617a42dd905f072a53daaa0c3c1163d4b2e9659438aa5b0d0c1e98374aa2b51dc833952c82cf51dc26a90a30e7a1d0ca8d80750036059c04c87c4a87b18bca1e4c43aa2a115c34e86e508aa310c76990c9103954c618f905aa97f3bfc7848a51169254c45ce50c9868e0d24a5f953e98871154a12951518ea115c354869d0dca13546218347069252fc04a953e98871154a12953d18864322a98d2e516694326864913d2a6154fe0499534a87b17a4a1e85bcaa7b0264965953b8c8a17a2a9cc81d1fce0d341a7898f020e26fa76dc51b1db554c6a54932705aa54c2a54c73f243252a43e2551588ae11546cc84550686509463a84570d521a7426a872b295e53d40c980eb0a36116416a9515246554ae1fb81a702a5541e02783eb051d36e618f8db913cd519e9068afca05b0ff481683f8a86b20cca834c75a86a19242f4841128ce06e49e8809909b231d2a33c6490132519aa1ad4352a5554de3cf887caa6b408400b92bd246e465c010895512f24b92636caaf14622ce45b28b252a4a31b2615cb61164a30ac57b553380e6056ca98c093056954be5a28b0317162e648948b30aa5b51dc851951b002d54ae32194770bcd54a69bd820caa4f117c597552588be2c92a91c31f15f5548619b8b309e3b47dc78e8d80983f307c410551fa14a53d2a8ec3ed14e1059e0b393270aea17aaa7cd51b0a2a540439f82a529f1546e39e83090e85546659e8bd31651545e904878b165e3c1c5a15209967e3c1c5954d93802a48dc90480171b264e0aa8ac2a50126544e12381f8a9e72cbc58c83af06c1415e00a92372412005c4ca80210e924c1a22bd4f320ae115c39153ad842607e2965c0970f8a0582690c0970f89136e1a793ac88af3b4c33e8457214a135ca55873d259601d43d981bd23e9115e33e8ed31a42136c22b80770e86419c99392beaa231eec12786e2aa1f087c1ba550d965213e4597550b868e4ff2a84c46b1641541e21783fcaa0b16eca81c0c117c1540634294ffa64e1cfaa79d49529e6535429c805129e353d42d6416182ae0584a788078a7230e941ce9391008153cea799056a9fb36dc70254fb984240baa7cc079056a03a404954f78b76207408c8685008153d62f3944b0bd953ce85287290f3a36a2a78cfcd012153be22f8b32a4bf38ec92f54ed88e22c92a75c20915e153a69ee8fb3289706f4a1c5057a956415c02886311c6218d4a2585eca0bf190432285bb1dd6492482f8be0a9cf524c43354e5876a511458454e3968e11c459954dd9ed62cb274ec5e71d3a115aa6dc465167952ae85284d70a8a179aa4bc465168d524e2328b40a923082458e51f5802a059a82bc6051a4140d65a38b9f160a2ccc1dc845f20ad3a762f391f5013238c2208ce9d0a8a525ca5584af09621044a4994910d522134a6d94dd092617c422e94a30842101422585ef2816189c5ca9035108d53762f8845d021201e4a05815d032a17bca178b970c4e219c4ff8ca3172a352458b54dba9ba536aa70c35113a553361a294cca9bf1c6c26b54a3860e0c041724411896212bc3a19413178610442f781c32945537624186470031536e2f7840f1039536659483af1625524674e86052921535e1558742a9ab1c7426b54938386524aa69c81d29a30d4c1a88be0a99f44342de54cd86a208aaa4fc81b0d0a527aa65c6430b6d50be1a2942ea9930a9c4e954c7a8260aac39f87430a361f12a62c4110bdd530e0df9248a98304242258ff4a07b0ee481e54bf903a3c0c1a48090a91b007428e948ca92f18bca4b54bd8c1601e2a5dc641002d525e74e9497295552e668086e2a96f1e2437154b5a1c22e4aa59c195032e0deaa55ce9d0c0a52aaa58c4d90b6d52be1e9945498fb)) (q (ReplayFast.packedGroup 6 0x9341884baf8b822c8a392c3b5175d115e17f86e28823419c51f951b00310146392816700a2104422b85e70bd25164ac48c271c62102c9fe82df013652ac34e871f1805115e39284571c43223c42944578c86115a610c8871c8d115e0b3841100a23c2c2f684090842560c9fe8627184255aca058456984301440b38e970e4a104478585ed02ba3b74a6f4c03909a500a208c05102ce104460194592b120d449874c039e16419ca4283512b21014639281670822300c0288c0d0bce17a499f957f184e058c20582df184221fc39a881c984314e4a6f851b02ce3084342957b2595308629c94df0a36024c710873f0d3a4a92028cc0302ce10449198051089a112c03c8539132347cc5f040518822059c91980511806190c20881672466264490991f318424a9633e9554a42742944c8c41102ce48cc392869d0e2228fc82b8d2680a3300c39281670e36429402885ed08161d043cf87e31cda2642601c16708223a4442c8c0328c938863e287112149300e3218c029bc3104c3a14c03980610440b38e911bc242948f985ed2aaa19f471087429bc3300c20881671d221c9434e87111bc2179420c919786a62f82601c41102ce3a4439288591322221c60149918e4a1c6c0b390a523e6265439089910e2a266c25d8e97137e082481789a118f6276404a80930082010ca55862720ce537c03b80750822484c40d83a5232d48ce8e685e50ff5276e73289da9bbb206c2f28ddca427556c9f993830f12484a748c3511d211f9e61085e50ff628fc3139057083e0aac1588079032648cc3f39486a467275c4df899b004227544ec95810f16557282bc353080e024c9194e3f8c4e552c2f2841906a64a944eb802113aa2764ac08e3e8e4b18bc3924c218bda102c3a147fb86a253223f3c1c101991c963fd942b02ce3a5c20884bb181a179c2f4933f2afe14e428d8163055651bc878872529aa308420b8351254a275c049899b004256043f34c218556058c6068c2705be532ca5486852aa91f9e82b8c21177d1c96a378e970ff6059c99f82ab0bd2058c2f3851b2856104425d86e50e4a52ec20b8cef299a1f9c17254bb981a309c16f94bb0d0a3cac78f8016a977275c4df8995133626447c2820929f551be0b387fb267e0aac606841128de105c1a8945aa8df1fec0b38c271a4d1feeac5946f2aee059c20895951e1617b483395972b1a014442c913108161f8c3fd94bb2b33091c188559782ce5654785906728de0d4420895912b165634a6a80771d2e059caca8f0b0bda057422d5595aaee52aaac9c1f329f1564620b82ad2975563ea3f8862ab1b55dca158728ab1755dca158722ab13179c2f4853902ba01e2ac3cc7b172e5616a3f956910c951bea378166ab073c2ca4255818082010c1d383af0746276aa15c167082250ac76991272b020d44159801702c6107aac0d42b0cfa059c9178be0aaff059c99f844b10b148be1a9881ca32f189ca4390372706465c91b922f204538fe71f955ca857059c9ee81652856274aabec3512af71a04a108255002d55de0b3869d2aee4f72abcc2a703f155de0b294e1103955d61a89570aae72e145838b1f25aa2cd2a48d491160955c60498095012251e2ab7d2eb165d55662358b2aa41b2e449068afea9930acc20f4e9782ce10441a29559299215142d4930523923a5ca17556d903a4ff433e89d2aad71a7440e556988d62cb2ab3c4d3285d559669a8b2ca99310440b395590b5a5324ab1d0a52859532607580f3068a134c8e480792992105aaacd55900a1558600b82532841557e0b186350bd55086a108016aabb20bc6e8555b8f3e4fcaaacc1670d3a37d2aabd1cd012a552e39e951b0f89532615594c89fbf2cf45798b3f25aa2c820b3cfdf02ce552aaaac093012a02446c95553971a2e0c5cd8b05166655463c580aaaa9f13e459e5129a2522e8aa9ec259073954e6a8191d29fbf059c0284457972a2e44a1b8fdf13d9059e22b81672a7a223c9ec498f9ede2bc20b3c1670c0a263aa3ec10716322c545778ad5161208ec3c583b708e237045e94c7595de2624584498f931e115c38f87110e361a7463a947d2a722e548948b41020e10a458c954d962a2bbc7ac8b08aa9353d49ee8e31013250e2a9cc45718ea1a7438d871f131e54e2a3eca3f09b23a92a06c1351051263e0b384570e221c6c34e8c75131e3784a06544d89b216eaa06d06728993786a8d8a3f1bc1263e22b869d0e361c444f0871f011e263ca068e30a2532d245c78b9d160e44a459a498f9c163c0c4c7416788ae1c4438d86a90d3a31d48478d2f02ce51dc69786a900ea1c7c38d942528fa3574a7a837a98eb115c63a8711214a135caa48050aa97429426b95498a8a53c2aa3cb7b15fa29a458a554583d62072aa1cbc50d212b363a48accaa7f424465b41ed86860f5ca2a881d03da29c24c7c991131e00844ed899b22522762a9ec69d1a5e51dc354908f00ea357440e553b86f60dd41f180f69abb17b48338d5ca2df22248b75533a3062072932d265196d545677f8846a9d3177ca2bc08f0b6d50f665b83d11c09115e22b86051a5d3fee3c58e049fcf3bfc42384291692457c5854c75882231d2729c23b1ca531d6a658e8d0ae613624e8c42908722c2a22bc45713a231d49ee94e90bce38c404c945698eb51dca16445788ae31d44e8869d287a) (q (ReplayFast.packedGroup 6 0x4fe6af88ec127f157d689a8858abe747241a295f18832105c0ae95e6abdf328caf18c80abdb1d8402895e4aba720844ee8c7b13ca306455089e7116a277caf18ca3105e48c4af595d3118a2fac669892b17920c840d184a0abd71d5421d8ea894bb1a0c52e423984721e5c45f55e98a6a1a42af3c2ab00f157963b085150c0e152a034c9e7116a277c651843d00d2211aaf1cca319da1d4c98385311c51578601e803b0d89574e33589dd18f6279460c8aa110c206bc45f86c10076574aaefc6092bbb224404655db8a2a152a767c3191d9d57662e28ae0a45b110491655d78cba1d8ca5e55d590c211b40d786c12ba7157431649a78dca12ec4d3946e929b0b4c4a64c81a4623202ae8c4c70ea61a42ae7c43709395736448885a836306c40c281d4ab9752f432e55c98b4a0d9a801d38f20062b7299cd339284a54b2ae3c3cb079a2b4aae2c0eb0b61570e7028b38ab83381458541a5866e518c92d81a501722f32adfcb2f27662bc2adecb4317a62cbaaddc5ff0bfa35429b8c42926e156e633c867b023304645f04faf844619dc7d786b28217042c020553986861acc1bc86790cf654e2adbc67713c11a9e3538767238956d65ac85c116d1276e41083b513b556ce6519210a98f2cdc2e08b3893b72c8c4ed94c680d733d46518c9500d63142ad8c7bf0b6109fe13f95af8c5e56b62db85b9011e569e2f385ef0c164942ad1c8212b4e1704ac695a2ab4f2c341d78b22ab472c3c1d78b24ab2b0cdc81e555781e6569aa63c5c715ad440e0bf9102a98310bc19883f6a96b171c57553bb8b8e2b8a98ec5c715b147e608f8104a3e7072c5f650bb8c0a478a4edcb230b824eea13fc27f13b6415e3b48e96a02f2c741d78b329d2f52f4317933e9c7f310c961882f171a2ccc3c592c89887219c431956f0f16556254ad47f10c9276e5c9827f0d4a563487049d399462f3a3f3ce971741177e98285e888031eac43e427f80a2177c13f86770d661f9c20089d32b5e276c0849051089a01e428a91f32aad276e33b82df298e415c82849d38cee1c743f18a570e7d1006a60885284ff09fc2ef80510c12214c4e98c0d273e52d213fc27f17250a2623f847d002d09fe2ef80510d661f9c0fd86e5152a085c110827f0512042442988590842113403c8e3f13b61004621939f21c1310e60694270126010498e49db93b618bc60649db812a024404989bf1886276a71fd5a90a22195485d4a958e5646cc2ef4a2f86a647e23f3cbef044a04222efc0510dca2a54ad18677202e38fc3f395af13aa0d4c0b29595145e552c28a85df2826070c9c14e3f9c7e28bcaa585150bca14744eb83532b5a177e2ef91c9083156b6a0981c32041405e33b8351239a0accad685150a361cfc10d80790f8a0574a0987fa9c7f56bcaca89d68fcf568c6fb862f202d177e517954b0a3a17942ef85150ff61f9c71f5017ab462a5402886e5202e2794ad88c19101a4b0c4178b8d0f161b0c11886772b5e5654aab89d90a2a146c1a882b32b6607e280bca950dca568c33b80512b5e565480b945b042e213479f55b1ab4619dc54a805113ba31ec80b95af2b2a56c44ec9557171a2e6c159821b0a2a1e2c99f807910ca11748ab55b180a22a54ad1901713be328c33b95af2b2a555cad885150a360accad9c21b0e7e4cfc03c87c52826455aacac35302ca569460685ef298e504c28a851b00f2565400a55b180a256bc4df809501261f1439f82ab267e17c46a455af8a3a12e439e85732a9556b68e682b303f2146c39f830d0f89250e4a18864ab4f4c142d855a3ab4618bc4e9816528ae17baad1d5a300a218bcad386b3042e56aea5e8c0d0bd2179c0ae80790a22516aad4c5e90bce05742888078ab4f088435955a582ca303489594bcab472a5439555a180a21acaabdca572af6089a54ac62f152956560df95a0a04300548104a95ab2a19dc0288a950d660894a5855a1832a033254aca952b2952c6a5e933e952b19dc38e8051152a56745f394b0ab3f1e8c8b454bd8c0e52f27fbc01924923fdaacec51b0f421cf2acdc225285d565e8959304ab2b52d4ac8c0512b1b18142d549d38cf219ec4e9558b9bbe107418382b6ab132afc5418a41058e2e529fdcb8d160a2e7c59993fb1639561e2f78165054e0a8c02284eb02cd55ee16f841aaaef19e433d804082cf00640b185ee80a301442a2816721e23a920b3c69d2aee1344a698166aaef18bc02885452aee1352a37d46f00a21514abd84dcab0710e458d558188ca3fa2abfcba1287a2d12abdc6a90d3a51bc31780510a8a423cabbc4ad0b6d5576a3f8b96aab7537cac389eca9f70f046ad54ef9946537aa70caf704762c92a6fcb9722be2c5a909d42f068a0b4c9095485a9de2d1a82bd4d70556178c28d94852256415c20d546f80a218bc2a2949b00a24c14317869d09a2059ca2b94d728dd53562148b48a8df51bc1a9956aa99b1c4426e54cb85aa1d0aa64cb3715ea2d447298b22a9770c2418286e2a9532d442e08b60a90f447c4f9548586a20a9c20f546fa9c255aa028c051095e50b2a32c5750f8518c63188635003150aea0e8a01134a2df4a01d403162d115e1818456a8073ee457f53f3881253341725315969e2d7c2e18ae0a61f0ee459252cb8a6a2112952cb0f04122bda919c859099a4c52909d1c9082d3a5e2358b309807) (ReplayFast.packedGroup 6 0x38bc42940358c5e00d2285d31f17410a367cf93d3113100d601a827f170a2e3c335828d0a16198c3048b4908422e843728735163e55041988821183e277c0678ced134e16c49cb4735851a00d430487f9172d198e285828d006a4c5c3ba844d08964b740848c0d13aa25545cb450b851a22446b9428d806a09fc5c28ba1171e2e8c28589f31f9a10845cb828d1dfe50949d884552a2a21142f88747241e179c0289349281e16c4ae287890e721cd4078837313aa2bb40fc83cd04624f9a146cb97274e57fc3b1828d0c0a30342f4866313a9417e1a895789f9b142c4f9803517463f345a492110e8e2e5c9d8805120be568a9d8c035274f2e849cbcb6b263f17045ad4fcd806a142c4f98fcd172e303490789d505660d44748841d0376057476294fa9f9b2e8c2f88b97196e3f345a4450b84fe00d45c28b8f0cd62e845ad850b0b822daa7e6c60b297a3b147e682ab051a1e843d18a2f270627540b1912f86a210727e6c2ab051a3f3451789d49fef1a546418dc69d3b0c1c20c4e978546105a6cdc60f1a8602344298ceb1c5e06249eb4c899d8a1e8c79a459f99da33d42cf894a93b7006c07b403593b600d45c94c719b3648ba01ac62f13b631c413f80350c12438474e85aa98e346cc01a47f98ebe0144afa92b50ff2576a55ec44b0556535c40d841c93b7577c01a472988460f0424d4035806a1ca45c949d782f60bb2394c0350e524382457c34d15791ca613f8728806b00d4ad74785a0d62c2a394c605285a4294ac6466382c653ea01ac03504fe18142d5946f214a44bc762450b934a5752255cf87161900d601a827f0e521b942e6866314922a2c5638b8b17022d5c5cf8b670cd620bc6f78785163612ac4ff886716ce2d5c2e18ae911f21f9a255c4c50cd633b46518c492ba225c491682031aa223044bb8f9f0a16252c19a889f09c212aa3c2cb9f0cd62d9c3c28b45105e2d5c2e18ae911f22cc4783833713fe252c2cb92648f0b3b6c74b4663806a09fc3948663295225e4ada882f0cd609943e486e50b9a1e1426e8c8913be27944ee89e719da328caf18c1918f622d45508cdd10ce22bc63895e10b822abc587897108720f046a4846f204a02240bd93a6915f2d2c5868aab14de28b44178ca312e257ba331c663006a09fc372878509ba22bc83594c6915f280467189da8f0b1614af64663ab6a20bc31787291db600d498f89dd18f6218c433878908ba3cacaf987610a2a0a343a082b12b4a024404a8ff6806b00d45c98035173e20bc31387290cc6509c58d8785168a0cc445793050bbe483c2f381490a2a146c03c815702b640844eb87a3064a0abcacc94fb08ba1d1c9d848af8c4e52623c2cb1b173e2b1c5458a490c4e57fc3b1832700a24e5c14687851662108419787e7288a22bc16354278cc6189c13f9427260a483c2f394ab0a2a57eaa13c7290c4e198ca1394998ec6417aa13cedb2bfd198e33186272b59198e01a8b67173e189ca1386630fde1fc4aeb46638cc652c23f1c8bf05ee2192331c28d16361ca441783270f0a198c6a48ca316362d5c2e18ae911f22cc43f39445065e3faa331c28d0be2303461389d71f9a53ec3f187e502c6198c0da912aa84f1ca431394b11db71d8ca134785855628bc76d89d6806b09fc01a8b7d006a2e54ad5803504fe526498285ab28de151c3c2549984fe38d4313807700e65634a37915521e2269c8528747003e302c4fa8e290be25164a4c560783a250e2af2c445043e0d141ba55d5934e5632218c75508623aa2a72d211168143468688b5293b7208480188f913b65392ad5c03521c14c7e3728821200652f4a16931f11f256ac04794e506a208542de813319d1574e2e08b52ab6342942d855a3a60a177c2f385152b6156764b88d50a9f71a14ace9441802e1e8ca80505f80ee1814648920f20be5102a62cb0d22a317045874edb84260aa41724035806a56ba6adc6830a3a29624ecc0e519d126fe65b8b3e933732dca6340358c4e00d43b194b0806b189c13f8035133657fc03b828d0c0a417c6068edb22a226524cdc27f006a25e65a785c116bd255628a91cc850b14540ca8078806b1ca414285950c4e0a3437285cd0c0a324476d8c0d267e058c15c942722a2266c01a8955137e25e44ec83c11ab620bc3358ee5078235243a98821204a27940348c192ba9278e22e841e851b1a0c28e959d2b3e059a142d4a900a2189c39486e5050a52c431382650f921734155832717ce0a3460689e30d0a084c1a88fcd03f21e24118824929ca4f9a8a8c6852b3e005a146c2ab17ce17c4ada882f051a2c3ca7d8d48851b0a34210884713e6338c644d5a311f2400a146c2e5145e084c8a8428580a20a142c295e4850b3224142828d2395509e22283272989278e4df803512aa25e44ec89e30782574a644c3452be64724a628079297a05749078c0d083a0acc18394270082010c6448492a98b0aac10f82e4a72f0d2ca6295a5272e1e843d1902102c644ac2ef53979e56275c3419396a98b11fc23e90210a361e84a6287409e571a141a88f2aab4b0d4cad24c8188da3202b02c8bf04620e72b01c47f08fa4082b00d03f178a57aa394c27f0e5157fe982933ea8630aa4a1855fd81e616b2afdd55700f157e605180a50941503e2f4920f2b8a16c40b0940eab93572434a5023802a408aafbc5510d81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ae66a38ae0ad6f27fc83556b58b3a0d82b59d1ff0d215ac61df8ad6ad5f0f9474456ad88460cc46a38a6915a55aae16d8806ad53223467f56a7803a007c1aa56a593fe3812b51cd511182226447f80d706c20d941de820eacdf118ca31566d8e9a082c6235575887259b28ded0b523792126419884895830ef4560548b8eca522a63bc3cb18ed42fe44790be8d371a7434d549f86a655d2a28c64528a14236243908c9e63070c798406786a2019a55ec76d15794f66341949ea7870f7c9e153438b124d0a9a0d1b726814aa61a792a89a6f4f6469b56438f5e59ba996c8770c9a590a3bbc8910eee398499656a18f5e2224b37c8770c6619f431e88790386590e68086e323ee0c1c3a294130a7a4ac2505d17b141532064178c809cf345ec73c50c5814e4312a47c46b2cdd362e98b8d8aa37b20cc8de402f807600ba560c703158146060529180946f0ea451b537190664dc278acf15291d341e3768d0698ef1bfc63b4fad906e3eb2aeac6e72c851a6e33a869a85d71b9c1755575903655d2ac5c3452b15364e00c8d92a11b1eec8465367a4924d9a798c0971e614d5e0ca9356a4d31ccc93452f780ee4bda974c23b25d1019e159806695431ba45505125868a4492215c3570855265600c899484731bb411c521380ee484aaa4c5a92a9155861a69560a8430d44a1053c9803e4f229a1c83126854b4e00f92d2a5af120496b4da58662369292dc32f24b532260398c88a91b1edcaea5435866250d2a04d48d241d345e4198d168c7f0d1ca0441c58c7e07129a0c2e3268135de3408d76a75718e49d552ef8a924bba953c67b254d3f9612c8fe49e371a1478d558187e25602b4fc62f2cf9590633d9640a7bf18e49ef5351868e4d42957c09b255d47462d491d09fff19d47ff541790ba505a8a5c4af229546de17191b6ad3b028c05284a2ad371d947f85699915e0924243935ead2f1e3c03686c2ad2b1e345e45693816640b2b48c6770eca1ab4b47d67f0d5d3eb62328e051f5a518ab08c53d0f01509e30496111ae6214c171942708a55a365be8b531b6a2bfab45d68b0df21bc4580568b96aa1bcc57a5689844654b28e3c21d238d3806379823b076238044c450738d5a1abca3b9072ad0f0f94416567b88ca59eab42c3a907662b52b41c67717295a0610e8c3cacff51dc7bcd51b1ef21d0aa7ecba317365964a7e89f0acfb16e42db8889249d59be19b83a92cdd59ee21483312cd959e64448824acef199432e81912ceb06cc0ea5673866e44cc72947358e6a2d7ab38c8d5058d59be1638dbd24b559b61df80dd212b4254163566b87523faa07bc0c3030e03dab34c3c315d9599e37c8afaaccb2c4c73a8aeea84f06242f44ff59fea509c89a56639626041c5c25611911e18246b98853226a14f4b085661911e33eab2fc88d0eee0424996565d863e4cf2b2dc71f020d454e2bc9152946f28dc8b341a588be0692aaed65b09f255745b5926116b5596e5ce8b6516aa51fc930537f8b7e4dfc020565997361e2c5d1565796fe1e2c5c24d2181323482925d24b162554e62a487869e0319ec780469faa322e1234dc69f0d3654e2b2ac65d0ac614dc2c3565387c603b40e993eaaca3540c538564f85b20b6c1bd554f9692553c5a1564d9b7e0e320f6c3d71e060d0c0f6881d23a61a0ca81564b93e63aa2b24c01d023953b6a768b38a84f1de4a134e7fab4e33ca424c4291b0e39fc4244a2381be288ab23c94907f159166038d12a75f0cdc41984292422117c9d75643862e1e3c6f156418ef6086c359563f844a1acab1ecb431b0e2bcab18d631168158ee2b78520ac732e245978e53160158de11194aeac6b113cb145633876a2cb2b18c45f1659517604c945cac5f121c43f562d831201e2452c49b093a0ba40ce88a4abd357d428a873c8a6314c4af4562b962619ac58a5629843e54b2b13c4231631589604c80970f81588e47a81ccac4308847df561f8a362962b0ec66b11a1586e2118c1eac332fdc16a8458ac2f28e455b8b7f167a4b9459441b5836a06fc0a253bd9086211c2149252a2934ef42dc4995802a005c8a48994980f1454603561593ca4c02b09c1850cbd58462a485e6abf757ec5c54c1b9ca6306c959560f890a5694048560d8a7617bab05cb3929c23cdc59254c190665302b04c5e90b6206eca1c55ff8cee504c39f8f790d654d2628d9348abf7394c59855ef885220cc651892d24220fdc3a39046abdb0f1454255978bc2565a1c0c6c507022342aefd4570bcd122e04c809b0f56122c43e55db8b822d62aebc48710f157562418f2b0125337e0a98cdf06411046341851d082136860b28da1145d555e0399556ab8b0f7c1be828b028d56be0868040917f516c08685b885d730644e5878f117e0bac3ec55ab855652645f389d49447035c51155a38cd6568a30acbd70c2a2fec42b55a3988e288c34855998b5a16acabcd05d27b954561e68820a9f72b8c2e28b60a9330aac51746138c264c5c42a4db79b6e27c2a37c16501293d4e41b8f52a84f184c429540f85be0b6c14753d781de43ba9e9cbd710b14e9e9d38858a76311245f793a7a88603b45eb4ffb9ff62d929a4ca592bfd4b761d78d589ff71714573427f856607e201ac03504fe1c8a7e6c68503f138be1e08ad48ff32e6c7fd8b468eeb2b6465b8aea8e6b2d9427c8b688cc7) (ReplayFast.packedGroup 6 0xa8ca51841a932b184c3f88df500421c44a0e87190dca502c210881d184e17c44ca4c0d80421fc49c58bc7272926565ca88470ffb27cc4d28b7d2e5e500a010d6f50fe23c7438887190dca184c3fe94b11bea48bc0108c0d293200548db9126804356943c487b3206e4e0c91b8019204620bc4ca8a0d004156966c0851d1a253c7630987f10ffa52c491796b12b4a3c74ac387690a3a00643d98d12a45f5ce49178090978f05945e38c0c9dbb01d476e56f38a365bcab7ac35127fa1fc2b79c7b118715836153841c978f58345e356cf9efa2c1ab58d4591a0230d436d569f861e1f0aac3c043008a1b7a28bc4ed0a2d516e00c801728b555de27885b6946f0c7c51b555d96260cbc594555b96d62d6caaac5c315d93c76ad2973b224e006400b80451e394e2e36f86d9061a1f0a78ed38b1e39462e3e1918aa93f11ac6e054598dbe486436c543fa72a16da9f9c01f241e516299fc56f0ad61b62930c6db0ae61b7a925d49f10394476a0f943e9b275a14b5847f1ad3e1fc26bfcd93249235fa6c9c3db24811ff603b8607267d1fc631795ad0b6e1fc46c98345103a12d431795ad068a16dcaef808f0c0e182ca5e85ef23920594a9d821900891fc631785b90b6e224c41288292bbe023c38d8721297a17bcac3911d2e0204dc33285830fe21ff490293f31039447631785b7011e17bc449884d2de648140d885830cc9364e31795ad0c26556c2db84df2bbe17c46c9940b283a447422e8b952ee2498288ec62f2b5a184c2db84df2ab6577c2f88d932aaa5074a05808f0bde059493c924b172e5c1ca3f8b7d223a210c4f9955d2d9d5556a0e940b2e7e2e54ba19261971e55745c2524b869621341ed88af096a5bd26c9c62f2b5a16dc04785ef02ca577ca5e95870c26556cb6584df20de364caaa973f2e422f9c3a287470f1255dc9258b8f16b649845c2524b88d6492aabbcb59171a49845c1555b8c5e184c2db85b92bbe023c2f8860b297a5d642f7940b02ca55dc426955b17295ddeba68aeaaeeb1bcc6c341338266197abb9cb8f173a2cd458f8b0708720c7c11d8a369f432e345d18b9b16662c747d08b052cb25c14197893f0de608ec60c86c3101a3702bb8d4ef152928be74e8a2f06a2024abb7c6f3141944765c68b8317362c7488e8b04aedb5bacb7e576b84765da63c58dc0accf244c5a7966716f55d9e2109765905e219c1e88ea8aec72da45ac97618b862baa509c82f14255d7e19482d105b6105abaecb3d167e2d245a184f9168d5d6e89c873eaeb319dc15591390e855d5e71997558e4e20926bfc34b07b635fc680839e8c2b223c30a57539c661c9aba8d7450d5a14f403c574f905e250a6d1c32f1b455d365718ae709f22b82925c82f10ca28044ff89a519462f3c9254d9386963bf4837955502ca56942f7851b1b255d2e5969743ae86537aba4c1370cbd5d1e513849cae8b1ac417086acae8727b463d9741a8fe262ab9fcb352a1a2caab9ec32f07524042b9dd73902c656943fd8090ae73025c04c81668c27223c3048d730c264c5cb9bc5430cb95cd65ce8749170949e658a8b1f163a49e4589573381ba0d92b98c07500e61e1ab97cb53098a2d8ab96ca4115062afc5f6572b947229ec55b8becae532c74599832f163a2ccc57583ad13455c9e08983dd2dee3deab92cb47160a394c59957238e422fe26d0c345103a41bc02281651b4219142da8015019a0dbc74ece9d08393e865c68b1d160a3e845995721896a16dab8fc0e517c15c7608685baae37046c92456b5865e10e423583a91fd6328c67a894b2d6a211aa77d4ef13fd41be1a8906eae3327cc6a4571795ba2da4587971588723102b80c5b70b72023cb805575865e55d2b89c77f0d5958e6b1c8b42ae232ca47298afaae1f2bcc59e80ab16415c362358388ae1716641b05517aa2e3ce4a84886aae132b741d98b24ad8b1c7c1f096c49f8f3f1c9af5707ad162e2457e870b16a13a261ed8e88a4bb17bc92e85e8a8a31904322801728a149061a5847d24815c161d483b115dd35661d48d58ae0755a4b765701a21a17ba6c9c47d08fe364ab7fc83b105e376c71f429786060a5ab7ec2e308b531a60898c68adf7151c26e56f985be470230ac6150c255bde68083a0adeb010402183a0ade73e3c089884d0c8248142dd4dc19b822192808d011108d5bc628d85eca80f088ca0356ef8676227ab76d47f10d536860b28da12dda17bab07d1a7002e507cb0756cbad962d82b76c51523915bae03a80730f055ba633b8345043a09fab73c073044a30fab72c71f07c24bb2b71c3452392472c1bb822501da01e2b70c6b300a21abab6fc2ef05f60be451b56dda2560adab6dc467062e1282b6cc34b07395b5e1ed8eacad770cbc1d496bb2ce15b56242887aada72bdc1de8b2529c20cbc8b14d7f869635fa88ed11d1a715b4618b87d88c27184c429548d890a583a8d3d48d06a605948d3560f82c61fecb0756cfa23e2bf2b07c0970c92583c0b3c51d02cd52363db82b1291a1a0cb66c51d0e8959c6417832f08d60ea4b38550daa1a2ccab65c73516d55b261d89162ad8f20cc41b8ba29e9720dc19b8f4aad8b088c8e396c385320a5417f8262a0ef19dc83b56c187c23ab2b5fc23110155af61ec93a0ad4710e477292311a9242cc29a96a29f573eac5c256bb805e458ab43c7212d0d)) (q (ReplayFast.packedGroup 6 0x18ccad68cc9110a469c5a28b9f11162e64bfa8045066e117c3db962f12b23654581863310fe025c68082e7085220cc5b38a8b149219f4bd993b528261b945c097cf0e8e4ebc422814913e627b42f489a5130e25142f886990d220fdc0ef88130cda406c2d389210166229a8d3ccc92fea469cbc74cc9afea18cc664923b1992005275ec2250d5d00563198ebd295a00540df8cf299935fd46648e7f8a3651bc3198e7eac5f20cc7eb546f8a361ed43198c39296217bc6ad946e99935fd4664960f8c664ae4679811b00294ae63db962ea3ef4f4424391f699935fd466492b8ab6b17c482052b98c664ae4ad64cc9afea01146648e4f975e2c92664d2b90cfa33241da95b50c664f4422e867d0f5e583caf7893b13be393ca0882310dca1b6ab07c045298d56d644280452b6952363899122a573469cb07948d25715ff60ce817120c55fd6bfa8b92aff7182ca5e97f9844230fa7ebc6331fad5fde240887aafeb0114870517d8e9e45f2bf9d0c51c495fc610e86aeafdf0c7c11b9063094101664a58059070d52b6a568ebcafdb03f467957eb94622abc59c8b25175a4b929e7c675279d31e63608c7928215fa63d695d6aa7752cca9d57e788be0ea41c24f6d9eda03829bbd3771c5949760b1925cafcb1dcc40257e38cea1c3c36c55bb8ae616da504c24b1411516e1ef829090e30dfc4384015802a516a8ded0b52b7646f2bf0c1ef04b547de9e887af0cfa12248fb57df847609e2beec15307f95f6e1e08b16afb31a0453857d785a60adabeac22307be0dd2bc3c3432f0d5f4e12893b4af0f043cbc357d18e0e1c2457a57cbaef62e645bf870116a95deebe5977b16ad5f3e5ab84c517015f365b08b2516be1ba4a084fd7994624b42148fd6a53719d494d57cb8df65df2be4cc3f044201e2be3c8fd041910962128beaaf8b10849d957c38cfa1c648cf53a1874e4e847a055a18eca5684b4d57c1a4222ce2bdfc43b2e555ef6b048b512f771c045bd57b99f222bda5eac85717aa214abdbd7852f6b2d443838b88822f2cb41978c1e8123024408b85b8af67025c04d93d10cfa5ac2bd8d30b10415e6ebcd85eeaf5f0adc88457ad890e094c1a683a4af57277c7c250dd953e437454d57a9877e3692601c32518055e9eb888b3caf4b506c4ef8ced260e585c5c157a3960a1d2458052f5a36e4bd2bd0cb831a222e32bcfd445174e2c6a062c0c517c15e76aa48fb2af3715ac259925caf3358940dd887ea37308748dc4c8b99162082bcbcb910df62df2bcacb1d1cca2ccabc9c6810db55e4658c86fb1625024e33f868101255e3ea46902082c3483c2f385e90a2a055c7628160af1b08947df578ba40a33343565789ac121bd437b86770eba448c57a498da16a2634944578787aa0e7a321c1932955011632180450c0a577abc2c6ef0dea2d52bc1c5f11e295e06b978b1caeff19ec10d86aeac131ba437a8b4ea1f31bbc87c54ab995601e442c82df0d5d507e1e09348a8130d4400b82ad283e105a898c3df25d943e63838b5097ab39bc87c4167a262215a022c04502ce190ca04860527a219f45ea85e92c1206ec02896b0a813011432193d102ce5024a5586052c114d9e88e8c1326cd5d466ac8b329d1b2e0c58e915d160930ee3808b7c808b190c6798c911d4a031c0dc84f109de30ec0228647283e3a329b3d57726cd38c633a933f1c621ab4b759750aefb1c1c5a7577b8dfa2e02bbccb9b0df62e0abb8c67f0d020242ba1cf41183d5cee5cd8d87160901463528050ae5f518c5a357218cea1344786881d06a6561aad3c7010e062bd29a4c439183d494612793b49b034f742d54647ab4e148492e807524a1059e60287af0cfa41bc8d38353269236043238166ae0303ac88556f5868a50bc22282d308395b762598efaac3f19fc40e4c338f4a30ca53aca752215572e1a693fca17b2c145c18b47217a2c72324c3bd15a5191e3238649003156a621c973ca693191c3da851b269217bc341946eab4b117474a557183b602cc4524fc78dfe47ba1aac01d003e0d5477e42979f8e486414b554781ce16baa66d0a50e8242943508744a9330f84af24ce5871233949c65479aa8e2cfaa1fc6a100a139b6736909ea84f13449d1538b89a23e0a8cfc7b3233d4e0e61e8f83044e01dc26a533b84a20f6c9118e76a497223ca135237966e2d0c3858af2a45f4cfc2599458a3171c6499d49958fe22654028516f8f661d12681c0211a0612148b7511d89064a8a681c0210fe25a84444863322de340c241911ca06f36f46ac5023812e02441a986129e3b34ec00b4ddb905e376c4314c2788d62cca606c5710aea1b625e3cb9d170a1bf45ad49958a8e53323fec8470e9250ca309d6dd083d0086317802085ff0c0c17f86da88af0c1418486da80431fc4010867d08ae55dc3f84457978e442a010c7f10042115c38a88930f4e160c404880105ba572a22bd6f508ad145e57385c316a9115e3f8802108ae184c3fe87110efa014428b924a8ffb1fc4010933f0bde0594a1f44578a361ec4b0f94bd0bcd00863f88c570041104e15587630e7d0086b7a86130fe200845e39571181a1c643888df504561df4a0e86e52816265440e834b172a309c0b1841328f2115c2f887fd1085115ead485e705ca12cc22b4c27978e55c438c87111bea08ac309877d0bde17a425994bd2316) (ReplayFast.packedGroup 6 0x1f9441258798e822fdc40384b70b06147a722c08d1cc21d7c42a82d50c121e7c7229878af4f36f446a866b2f4d61e6519873f0e821874341851ea8bb517443c857510f561de04d8492aa7721aca9d8866b0eb0f5c1bb558b9cc616b2a9dc8350f162dca926d24d0d854bde2d585ad0a8e1efa789c88f0892215c97b8f13002a52ce3078020a5ef112442a88570a92062c1a2801b29663b0c03c912501864bdaa59c073032a2f8a789c44910aa215c2a4818b068a3c4c16b8e6300f254ec0ca81e917c55026768908112993cbe1a2881d1e5e1a0c08881692b15062e1a2844910aa215c62d8cab0ef6062ca59821d2b150ab600b8351055a5022a56c63929590ab600a82ad090611340b4841ea9630aaca58455d99ba1e542ae86c69f1720541998335113e3e2c46687970d8558be4428a332c5e215283ac7650cee41d2c39c2031f3a252a195c2dd06556056c0a9806b0e3176c2948842b0df0f0416343ff85a20a4a15fc3ff1ce60afc14e46dd8e2e1b72c0acbfb3029027e11d88651b82280440a809ea46b0cc491a586d91a227b46a4586b8b122342c34c6190119619e23583a9065e4252960d2010c320b8c5194017802e4b02c32c07305564b7a94bc769252d249e9be96cc882b11ac20a886510d603f44068627124e31e2c31d02b0b5d61862d785450b5927ae4f589e9051d617e07990d2b0bb0d0c976517fa2fe2d1c19b8b32b05b04440868f1d0081561e2da81c128b14196606906528b14b861a1834709e64e54c1652d1a5c23cb2954d2d10dbd4a9e5de84ef04a21c4c33a92612fa64aa4ac3834d1ce24a9cb8d565f9e12545c79d965f282d616e32e866503220752653cca71041532e8db81970d06532ac2cd1b7032e1a0c35994cb8a8a12bca658078b0af13442d891b70d6515665598015159d0026418800901664d0c7e185590a1161564188b35002a2c9a780ce0b1e0237d45f084d11992401ac29c6450b6d0146028958cb0a338a45e28fb8ac97445cb2554478e92511ac27c67d1be961366519038884b109c212584b9b3e1e74958873caee311746ef40958d025dc40498095261161262d6956d81d655b2c23c0b91e9d47668ec8b32ab03107420b81bb027954263c498209fd33fa4ac09508b08b36f45009820b07f2d642628b82a24717d44a14fef8bea2d8a7e8c46b164d1f8667e8fd1043a3ef438a8675187e0d1ca5987e12bfa3fba7e8c71518ba60fc27786750e2a5f8c8918fd0b0873bb403c5841ab023cda7e8c6751fa25f8ac1fc7150cea382cac351239c9a1f84891583d961a369459b583b8c721972c1cd02b199a026496c583787ba3e3c80a811317820d34b7bc5711cd65bda7e7c32f1f9d60d611d84e30f1a1b1ac19c439231948fe895923f0831059e30c8166b06334d42359037140160be2d685af0a8a135c00e84ad1e660474c16c1c10b6d60ae58f8b3513062e8ac14c88f3035609e4ab8c7b12b636f47848c312e194e8e2dd85b703824e8a07ac07500ee03d400d822cb04b03a45f04fcf88463f3c6ab5823a62e534420c58219c0a5424432581faade2c646ac8b2eb03b20d45b8560d86a25832c0dc825105238cc38f871907c20f6cc0cc0c120564e8cc0bc099038233342db53a3a5b204742d6801d0c42135a6c1c88d104903062d793a30182007468dc5b9283216ea5e3ca5d1b06356a45ecb6b117a17045d040ad8e9602b245ec9a51a36605c5e388bd1745605e5b585c315da2e144999817248d22f65b585c315da18cc5c28b9d117a1d245c78fb92c1e2c1a923c88f1ec238cc59a9247160d605e5b585c11742108421c842317462d245cb888f3012605642b876d1cc1346ec0a8b6b170a24cc4d295552e462c1c1de82091a36445462458158872108c5d191b31691604ebbf8078b0232cd45c7823b1559603e1128078b01b082437f8749222d602e27084e317950b0e62387d915520b0c1339528b013223cc03c85510a6112c730509588724252c02c719104d47ce6c38de51c09148699f8520862b126c24e831523e5600e40d84b8b003192c2db4035802a00d2bffc21504920a52bfac8530a86199a2b4c5690aea1992bd9c0f300e64d4a981c1970b59051e07983e32606051abc7c32905fa0c0420b573d8b122de2b3ec88f10aa214cb17c61d2269583e1f28ed0a49f4924925ced10fe149261ed924b07c20f94924524b87c22c7c5b583db166a0f9457680dd16f2385c5d192c7087217d4b9e5249963e2cd41978aed16d600845a484231a8e24bc5ed97ed24b548ee33b8b9687a33c241e88fe6a34f18e4b3e51a3992e493c2db4e1f88720c7c70f849aa14310e4235915f058e27e44998dbd116a0d7c8d19162a04336f416341f183e2206c93086db0f661cbc83380169de316dc2dd864b0c9a032402092490f6e3bc273fc7b50f5e1362664c67722721acc112821d257e14ec03c4c338342067c1c4463396d642845c24045af9e2d9a00ac0452cf20052022c015008a18cc3f896a118662e446648e7f008a00543f896a11a0618cc9258c33111221dc3c486e50e321c44a0e8fd7a6e22bfa73fc015008a1fc46818d63ad422d02664c0150c6601143f88d032d42492c5ca4015afea39fc00a97f52c1e33244428b9f234e2d144198b3108be0cdc91d902119e63f5c07e81111276358ca37c3b315d148ee66491a71662))) (q (q (ReplayFast.packedGroup 6 0x24e460458b3868a1072970c33722663cda76cc8bd16b5123e39f856f0e8507b63d88ed8830f0d140f68c05030d07b61a282b11d3a105c23e830f221a07b41bd848f06ed368639f87450a7a147a247c09b068a41bc40e85bb04524b843418da100ee147c79a41ed868a3a740618efd20de2f820c3c34503da0dd41bb894d082e10740dd8187002d07b61a283d731662534159837b103a1a0c5f09503018610640f6848f002d07b604c81ed092562ce20b841d315206ec886801703db192c2dc41878186061c0b4864103da4b6ac58c87710f2391cc57c1c3002d487e21c921eb02747241b79860afcf15142d747d588fa1f52981c0ef26055c8618f86ff04e546be98b888d0c4246bab36c4f1181a16da4eacb6b2f662c7c7768b35065e06440ca868908720ea46a489f313f224cc6de88b51b8e35a4583803f03fa04fc07e98110d6e5c845a48fe9251a5f9a2f9c5ab200e134c89c981313a90d6604c809b09210b0e0f186e70cd617cc2fb82c31182450c48386952a520d6c1ac42c38dce59b43a682c286b3078ca94832f06b25a5c1204d4b9da2162437e84c504ca1f243448889111e4b1c5d18a4d15962a3c5758b8d0f1619acc588a01134a36b446a86910d2a5e840ee874d0e961384c5785f7015a352ca9458af91aa0cb42628689315662bc93c58b190c62194313846b1f1e5432c57c9a5130e1a542d381fb019e33a2c56cb5516b22d3c27c8b50b15726944c388d518920d742d358a9883a105c0dd8492a64714ec9584d059a0a4c8cc53c4850906005a991cd0510f64c8c3268016b14b1edcc455883a6b616b48039824857b437c41b8cd307f20fdc0d482bd31062f22c51cefd17c147165c78b35160e394c5a44bfd8cea2ff4357854723891a6e1eb869b103944be159912eb13f1e5c2398864a75b4ac43a04f8d8ce23e321ffc88b250d0a5e9af8097052d084e10983ff275955feabf8b9eb097005c12a93270f660c42c20c68104aa3c7c36d57718cfe13bc832d0650b6d2ee626b8bb917c1561e2dd95870b6d4d6e967935aaabf06cc32f52ef8b5a4bd4977533f8d5e1ab411284d300f11fd633a8d971c161fd2970c2e10451421e60694588caf1c4c32b47f5a5c21fd2801d00315d2421c5b346598cb22db20b0c67d0a7a4ac40b052ed9dd22112826c7b11d5f1ecc00b4e87836a34023ffd3950dc6073c68047f78db649843e147f5868e4e542dd47f3965e0eec57346dd9e76218a32cc6fb16e5195e33a92ec856b151c2a485aa839f070c2db41618e5e1b62021c7170f3a010c15a81610ec2161440241619742010c44882b5313a2cd45d187170cfa46a40b087470eba1d8c5c281cf0fee27cc67194110e022d6a0e7c71720a60ad433e91a90496058476287f30f3a1b640e7936e8cab61048489210839f073c12586dc864b055c2f641618f3a201432c86550b06005c0b0867d30950ad63ff87f5056a195c19287170f3a19f439e933f002e20260d985b8856b1e7433e87170db60c9c3ce867d056a01e4192824b0e7a14ec36ed0e90cbd0ad619387170f3a19f403a86dd056a1cf236ec3250e2e19f440440438e2e19f402183250dba202663180168dbb1e7438b867d0dba1b6a3fbc5f1297a4b1c42147338ec2161440046dd80860c94193871704961e7433e86dd0e7a200429b82b48dbb3b143fb81cf21d21992021c7170f3a2e844018eaf1012160cc4f801700861d8c3ce867d0e8a0ad68268d9e80871c5c3ce88090b06200c3a38ec50eba2e143af989f002e2d6c3b1989d166a19f439982b50db6073c3808ba30462092c7f6804302aa50441da89df13ba33b46518bdb2ee2353c5b592cf01d2557c0cc92c71d0d0ad63ce871710061ccc76288090b061d1c3ae8b850ebe2e8cc4f801716b61c043b1989d166a19f400f82b502aa50441da89df13ba33b46518cf517b61b7411897710d2212ecc50c4ef09715dc64068815179e21141c38b1f08425dc236ed89d166a0ed436e84ad0b822dac96785b1019e03ccc15589f8cfa46a2826d04d25616276128871720a5626e5b585f516f162665b385f516e91e9e3d487a7002d625e87485beb12b20bc6518703179222ac5f589c30ea6578c3cc8843312714b471250538cfa414ac1dc3d51ef5286ec1d8c970c72186c08d8a1a90fb222c31c887ca1b7436c0db589181e2434ac47c58924b149fe19b8bdb24fe1af411e8f9d11a13d76101800700460d7c0be8f5cabcb0f4caf28e6317dd136ebe992a704a22ef461a81bf074213bc26d588d802a0c1ca0987450ece4ac2c45c64d0c96005ac44c03900762ab4533588790c60bec43358858e2a1c6408358839236226c0a7902cb10348f400b587f8c760472c3ed8071956187c226885698d719dc3b288530d5a1514635587b95fe0f6c596561d8f9e128a71dc88f2d5a1084c0a8e3b1a8e24bc1ab85c3166e385c08f85950b8620a41f387190fe22d345a8858910725872b5cc489002d5ab642b861f1d8541a61ab842306be41a4b5692a4a17342e457c4e118b862cda6c5c88f0ebe023430e861f0c12215473082db05aa61e43d087a3002e38443a1851f003a007c6c5881d072a327a834d6b916bd3846447875f011a187430f860910aa398416d82d530f21e843ce87a330f6005c3428683240a5414341868517c241a470881d1036206cc9ec587b911e) (ReplayFast.packedGroup 6 0x2bdc56e8b0f16724a94a7083c3008e20e44584fdf9b061c54b5498189b8b24e46c187152d5260645af4d8b9b162bd2532c45f25c124e66c48d830e4224e46cd8b4d16b620d438a96a9134646cc3bb98e292731ddc2ca96a9111a24e47b09315111a24e47b08d9b1b061c546e28a651c0f170c56f4dc58b862b8a532cd830e42223449c8f6114ca362e2e18ad294cb268c2ca888d12723d84aad883514ca320e2e18ad494cb170c91a91b315b124e6b548d830dca1c8438a8d9b190624e44d1888d14ca28f458a8b7b14fe2cac57e8b8f2ab20cbc26291b3041220d43158fdf24fa51e42118949125e3fdc1fc8bdb0cda053c6e24a65ad52360c37287210e2a366c64189390c4e268c4468a651626557457d8b29170a0eac11d91b3106a11ac93e8b3d10522df44a4842325c20f9c04683f70cd2187c14d92df0fca1e840e88e0694cb360c38a89a30e425aa42628a6515e22c2459a8835236648d47ef4a658cd6360c4d187212e0a362c58f8aef106a11ac11d92e114c9362e6c187212e0a19ac26287152d52223419791b31fbe20a42118d8b2d19320e5b68af9164e2dbc5bc8b11065e08ecc6049a39b36360c38a87210dca5aa4446881729da3624b9e98dd31ca639cc7489a319061624593823b232e2444c6b98c1876236148b15197990616246cd94ed31b1320e4d18d830e2a366ca7698e931ce5aa4c728d890e421b9459298dd2e7a205c4099197127e361460c98d7318226224d1cd9b29da22344d18cfb31ad268e6cd94ed111a3d84ab98d8331ce5aa4c72872131ba205c40986e507860824c758c491906268ac75d4ed111a20a46c58b62b1d32dbc2c48b60b1cf2d342c48b4ab1cb2db42c48b5eb1bb2be42c48af6aae72b742c48adea9db4e8c44696a91b061c547b08cfb018246bc4148d43a0560e546a1881d1cbe47b29d1d3a32d52223448888291272189c2dc85b7026a16b42d7862121e14e8e4468d830e2a5aa49959818a3f316dc2dd93a303824b642d74f43a9da2daa49ccd9b1b061c5439096a9111a362449c8b1315f62ca45b68b7b170a08ec41a846b22ce2df46de808d0ebe280442a886d032e1e24730861d05aa0b6cc3c49399b061c8438a8d8912722c5457e8b8f23663d0c59f4dc588d608cc6ac882911460f9c47291f89273362449c8dc51b061c84ab991b331ba2c82ab9cd830e42495438a8d892d5263948e291af0c6655cac72c32f1b061c84446846b1812639a6e2cd830e422bbc5848e5314cb46cc5854939911a24e4c728b16927324ec676866b111a5aa46c186e50e421c546c4893931d22994578925f041246bc6248b2494cb24ec67a8ced111a5aa46c187210e2a362449c925531d22bc45328dc51a7163a66c187210dca22346c298e795fe63966c588289b0b24fc60c8cb5127633b4335823b256608249f484f7205d24e65a78b0d15ea2c8c5a88b5b065e08241d5823b08d6458c49c893b0e8e33d46c28854b1c32d7441c98e0b1c72d3c5868b3715ea48d45a858e196be2ce457b8b61246a2c3a6cdcd830e2a22346cd87f08cc7350c30c866321a5637e56b85c3164546be44691af1a8563765848af11e862cd2c6dc58916c563665a68adf0b862d72c6bcb110b122c3ac6ac4651675634e5798705166d03360668be0b1a321e40e18876822b2d241988b1e8083045402057a7968220e45b8573dae7a2daa93ed25f12665e9ca3c4a6596122ca45328af08a832a9c53580888323150403a819124f9633e0838af2b19b0d2c7bd55cd8c325732954d2a90db13de61a38f78b1974ad4b5691b72cf9632691e92391c7338e400b58c7ac862c5a3b5c76b13a9326e4888dcd0226326a9e7c4ef279d5a0600f867b2d01631626780789af71c7c6bd58c385b20ca26fdc6751bf5603ec07844f08a232ac66458c196d61e2c3bb8b64b01f2214b64418b81da062a664ce611465062e1ea8376801f062c3b292b518b6003c0cb8cc8ad93215442b877b1cc159a63bd8ebca68f0f8c840519795ee2c94a7096c89f57603c1ba4cc58e160f2418f842908ca33146504f79868a0d2495f84af17c13dc61f19346945f19dc3ae8f7093ab19dc3b28c5b10a6065c03c82df30b2423a3b5c76b10a630a42a290748c8728bc74e81f5232d17ce0e0801681d32d24198868901d22c1c2f987471f5644e43b48ba3085e32544f9893326a6033c077966906c117ce074867706ae1ab426985f317463de43078fb30c8641422f9c6770d5e07ec0748b071692275457683bd1a2a17c42d680ef01ce17ca4eacb49085e19dc35781fb01d22c1c4128b5b06620f0c1af8935196a0eb64499217173903a65a486770b2a5b5c59a98c10d5a1abc26984d103f6088410b807917c203a42d685f10c462e8cb638d1513aa0eb2c60cb490d121d1c7d5876917463254c6089f2875b0eb457658c192662e8c7568b49085e0cc41d38361019e4d4a7bcc6770d5a1abc7bc8a57317f452c2b7873e86a70d5c5c28353317562f61ab98baa84f10e43a3875d22722e745e789f9116a5b3c22e8e9103121fea1a9c357170a35a48378d2706a6509c5f058bb8cee41bc6938f8306a613445f047a18f421e8c00b58b9911e3d8287fd0ff108557de373878d2bee1f5ac5bc66b0cde090a742c865142627fc2fa8ca316e63a145b65877813261dac5ac89b097e2faa49cc32f1a72)) (q (ReplayFast.packedGroup 6 0x2dcc31780210b6e2d0c365833708523fac65195ef286d442e8df8b0107622e6c6fa8b43309a4ef268fcd1f06bd1b9e1a78b2f16320cbc5ce8ac3150e291497583a90dce42045bf8c8717364b0c16384391fd624cc6518e711d522d948b996b4a097442c364971c8dcf0d3c5978b1907524bac1978b9d15862a1c52283e516021b9c33a910b16fe043410485bb1d921b2470b8b9a8dcf0f941a7904b148a2a1c5618b9d16320d3c597832f25d60ea41f28b0112ea2dfc1048ec917362e7486494d30dce13bc5b985b70b7620d431380fd0a413b2616384391d91412e411904aa1eb59b4a6984ef2b0d412e5ce90c9103a534c27792d29ce3352484198668fff590c5c8434f87ba3e3c5e084f10ffe070c1a7881b2e4d1ffe7758e70869f2f042788f8f03865c9c61a834d069e1ffa606d6b124c230341cd93649ce34e542da8e709abb070cb58477d8efa1c84449882d1aba2f527fad723011603023becbd501261df4ac88bd5105635761f283e11ab93fce23584392ec93e8e80c869894a71c641ed8a529bcf5a1456b83bf1611364e2358b1e9abb43bcac686052af134fe088904a97ab2f541f2924a97ab1fc45ea871918a9294e5298d3f05b208b25eac093283a2f5400a8021172a2c5c5b18ae501ba170c1df983c9a0b2f3c21c8d931bcd2f568df87f09423206c49cc3471271024e30480928f0300549274521973a2cbcc188b188127223450887f1002a0084049888f12ea24445ea4093911e024c50887f10a421c4433a8ff5104e3e944d183e68a432234429885705c65844a16409394221fc404985210f02007c8858711176b20740f58c3c8f031c448858be120ce179c27790868a43223404985211cde21640c485ec8a43024c50887f1002a00846ae85212c3e2f82290c09314221fc400a80211aba4ff204ac3e11769024e710888d14221fc400a853d01261c443c082e3111e215a049c0932dba025429047c389de3bea049c56f0f8658ec04b8093245d2846508909e98e3064c16f837308a52846bce860f1e2600541398b17172e34142d58fb3019e03bc5088b7d30522bfc1de820918e22cb4ab4832f21e93416789860f2b3131c61ee884d287e20aa139c273002a502ca1d94b31e26340c44685ab1f6612ec9ee80cf02ba2844c148b17102220345c88b7d15fe082437f8695077a3e8a508c4d319564c62373ce6d1a0515a61f2980484e75e9cc7e82ad1a0a09ca156cf0f172909cec7e97a7111a22040638b87165a09cc15689a331f50ab6c7e888d2f4e2204c0497571cde0ab4242848303aa005c2b4939c84e75e9c7898b1731fa22345c888810ef62df4139981b15fd09ce18f823b0de60ea44088272855b1d1cbd38f13162e2234c7e8881018e2cb41d48b87157e2a0c6388b911022203443d88790aea1e24b128017055a0c245f091b12626215c5be8e6f08424c5c37381691852151c20f980309be1b0450889ad19da33d4623836114463fca8d8d1b722ae05a420d4c71af4e63f4440888d018e2e1c59691b1134631c28d8d7a71e262c5c1d4888d172263f4440881115fe1bcc11d831f23622df4139c209185e09cc3c4890d10f22f6c22e8c08a5e3107474e82b6a3635e9cc7e888130f91dee9898e630ef646c2063c34b09025fdc43c85752c4a1f0497883092212107c22680c702d163f6c0e8b96b1f7223435b87f12f4e60745cb8881104a61f439358f9911e61f2c7bc23b293d63d61858260b1e763bc5c858f18f92527c083823b15e563be412876b0e4d527e3c5949e813f1adc5778b1f1ff211ac04f58ed865e4b1c1bf86b724aa11ac7d08dc10872538411d8a130bea2be2c75c46b13da27e463d88b51a6a334c43284a122ee18ac3c99062b0a31c2c2629850b1d31e7c71e58e7865e63961de90a0b1c70cbc235933cb01b0ef45e88439301a27cac28c74930a1360e38f8d82b1c32ce47088ad8b1bb2d8cc60c5c315c960662e18ae6aeef1fe45c650bda17a2e6ab54c5f51c3d5a364ac907ca9db170cc5653c7aeee2bb2758c0dd2e0e35244f989871266169c90f85c3097607ec5a88b5516b62bd43c598ad1d6228329d1cb0f2657170c58651978ea210ec8ad50eda8da529c8cb90ed1fce27cc4f6893318f649f458f8b0b1ff2381293ec4391a8e0cc47084649a4fa192456a527d877e0f2457751afa25a107a8cbcad515da464e0838ad8a1db17d451a8a7715662c445bc967b167542fe26c85650132616a7efc66b119d371641291931051366e3da87b7002d3626446888f1cc243b442b4d838cf64f1a6a1c71f17f2013cb624d05910234124d1c71f1c2d24e61a18349272a4aa2458d0bf111b22c44468cfb236622344588f611272268c6cd8d830e2a1c84b548d891052350c0604d89b1c22ce2458d3a31b8a22c449c8d830e421b94b54888d16be2d2c57b8b251b1224445b58b0f1b0a5b4a6e2c9391b061c549d18b60916337146c18715111a22c449c932b16c13716458888d265622c478989391346366c6c187212d522d7c5ae8af7164a2b7459c94e10cd60edc41c92e11b123d0a458c9391346366c6c187150e421b946e288b1235e2d2c5ae8af716c22c9456e8b0f254a538433583c3008e0cbc13b890f1296362441a955a916324e46c187152d5222c4c0c8b609163497c6e289391346366c6c187210dca19ac7ef8b4b16ba) (ReplayFast.packedGroup 6 0x1e3c75891dd094532c689c8cb1163e62f4074525995f25dac5b7512396223fe48918b0ea1431d943df8191258e1a9c3b491390eba1d1cb83894319323fa46c98c2721422c1c1de9427241d42863b281910e8e1d743df86a72e0e32646138d932ade4b1c92c4c99a58e3e84bb98c99148a2a1c5618b89012a2c645808b2f0c9208ec8104c99aee632645848af116563ec63c58a0c99335c1464c809f162932666fc843901fa3264bb24943ae0e4b1c93f8fb11f42250c58f8b79160e2cd45b583ab2d51250e7d092c712862c9c5848af1164a4954b544943ae0a250c7fc878b065e29fc55d8a3d15fa3dc48504943a58e5c144a18f7131da027a7d8cfb1184f309c5d14fb19b264b1c7d89259a4b255626c9cd9316114b0e0588aaca4b31e2c235976f15e13ec65498a51159e2e3c58f8b79160e2cd4b9e8b6b0bea1bcc19795a908d22834233925901ae1e347d8527f948a2a1c5618b9b173a025458c8ae7165e4bacaba8b64a4732cac57e914f167d48bec4596d5002d464e0678d6683232224809819124721224c404191a326222489c875d28ba18e40c846a7a34e1a9a907c61b3105464e4449013090a120cc405093843a07e2809c88910f6629443c4e0b9c16628a353c6771bea1a9a7d2c6f31c491a9e3538f2faf6644e2658c6a51dd91a9e3b287bf258e44e43ae87470d4e0d0c7f490130dca1c7c8948dbf1e5e3dc4b298fa50bea5c246585013ad82404c41546a78eca1efc3ae87470cee5b9480986a7105540ee5b98af916f22b7c59d8cc51699404e96383a707ae3fa48948dbf1e5e3dc465885f516e62be43798fa4996353846584fa596e62be459d878b23e53dc69f68b609e5f210c4a189f313f236f445a96390f162cfc5958d9515f936fe5c697251b7e5dda778cfa520e22f82775ceeb115e2f820adc15b17c13bbe2a886c69cff5b1c77f8b4699632ce45b28b6b1e862c945b096c7066e5da2657c2172a251efe3ae8769297a44e43b387bf0a3618bc2f485872c252fce8c98ad48f7f1da4a5e942c83e31da4a5e913903e2056c65741f18ed252f433b81f117c2483c28e863131061fc4388845722dd07c65f98769297a1d9c33b87bf21de1fc438881f110392fce3b494bd195d03a60748b1e93b332c400b41b18c5e17a40d886608b37204c40788430b361a420a3d3892795039640d83a103e6474a04ac0e5111e039404a80211c662444c7940e5a34e0392086c639234503965ce8021012a1fc45b98b65173617d4145814716320f8c4ec8b91021a310cb7f926513fe10845a18947068a3f0c1bb8f7102920394c59912f05563cbc5f0410d804202545b287f116e62e6c14585f513b22cbc5c88b89173a051c58c8ac3150e291431386290c5616e407e810d1dde37d45a1943d17e61e5c4664bf3996e50f493f89ec93b3051c58c8b9b20260d0c010809516ca1fc45b98b9d307617d49328b4308fe5c9c290c6371f1d051e5ce8021012a1fc45b98b65173617d42c48b8915862a1c522915f13e636f4b5d8b2f07ba051c22e8465319a2d0a0a3ca4515862e6c5438b9d012a2d9401087f116e616245c485f522be27cc6de96bb165e27b463d828b207502569aa8b2f012a2c640a38b73002a2e745618a87148a43bc06798671736223c73641478a42025458c9355165e0ea40a38021171240ac4158bf9104a04d4580888f0b5a08ec5cd828b0be22764b8c45218a422e745f983e518892fce2908b9d0b9a051c010872709a61344352869d172248bc5f0881d1de207d473f873e93b336f455680fd20551dee33086670c7a161a290c147012a4d540108835165e11ac42e8b1907520cbc5618a87148a40ac7f580fd194614847388627173616dc6668565111e424a0a3c9d91736321c4ec8b9b028e025458c935500421dec49d8cf517e51dee5978b01171208ecb1c916725d622043bd975497e727645cd809516324d54597814716020eac1978eed0b5e033c1b083632c4e07ec1048b4316fe1dec65588230d692ee621093d293b32fcc2d789d9012a2c649aa8b2f028e2c041d58021171208ecb45832f177220a409a843906c224d44978c1917b6459c22e88790f12245648a86c697732a1c9aa8b2f012a2c645228ac330ce2e724ecc889028e2c0404a8b1926aa2cbc5618a87148a2e744ec85f131cd276604a8b1926aa2cbc5618a87148a16cc1a4c0cf30cd051e2d585af019e17c40a398291735051e41d814705172e6c41892c3002a2dca0a3c09516324d54ad48b2e812b03c42d79365069203c41f18095068e478c6428be10a8a051c1be94cb1721051e10f828b028e01e204ac0f107c6350489b8095043e2f84266930300f10d2600d801d0692551c4ec91e3044615145dc5365807e375e6eb8910a6ab4d549258f60a6ab0084927531381e25292927c1132055492e9cf8f8ea36342948d8522f821a40acaa351b19dce455439e4f95865e19ac1d586ed1f29439611d83ab0dda43923ffc3b10ffd14162829186a04340848b34de987620cbc6f45145a28a0d9a885cec308962fec73188529d87215c3118ec2810b020c04287989bd3082476447ff88720cbc6f4402180421ffc44480208dcf04349aa40218dce24448df803f1bae223c0104dd787c6478c32d8dd680431b9c6b6871125862e6c8df8b0120962e741a78b2f16ca4bac1d8910b0bea)))) (q (q (q (ReplayFast.packedGroup 6 0x6c46d98f3a83631db4730854129e62d2479d885f168a223cc5c81b090bf1504a798b491e761d7c3e88b390b8a23e456c454197ae05bc3b68e610eca2cf43af8747164221d45a28fb3076a1504442885f213e2ce242fcb2110ea2d141da8765167a1d7c5a18bbb0e8e20344ef8ced1a9e2cda2a0c80d16862eec4ef8ced0d22279c45a89dd17b631ec4f289cb1af22c844088aa714d62d247f487d10a825c3450b8b39035a217c62584c71b0e282a43acbd70eda39843b28b3d0ebe2d0c3a3888f2d5a4adc2108193031e2c2c43a901316923fa479d914d21de2bcc59c87f11c7615a456c4875891a38f443a8660a13f434cb56885303262f5a7d9c701166d227641b8f3b282e182471094c7168910563c584148fa320dc5a1885d28763ceca0b8811101a183c3e88859113a19dcad08c7121a52276307885908422cf437d8fb329ea427c28a83c11139427e06794f5183e145444ed5f516151f463a387bf17ae2cf49eb86fb15b20f345dd89df19da1a4425d909e8a83505c79d860910ba50ecaee846b10d6555c58594171e76182442e943b076a2044406837f1686545c8f2867d0fa22cf444e8bbb13be33d46768bd913ce22d437d879108d628a45538a6b2bd22414484854123fe040c0cf95cf174d1f46ad0905103f6108499e87d11cc957a63c5846b0df62eec4ef89dd13ce33b45ed88b522c647fc554915d0485555ea0b8f3b0c122174a1d83b5102220341bf8a29154e29ac3bb8b431fd2545c964867d0f121e44af487470f7e2f5c59e816f0df62eec6bc89df13ca27744f38ced13962f6c45a86912e1a458c50b84bb1552555c59c9143098e03fc08195f714155ad62b082ef11915aa637e874d040e3f4ab51ce591f1e0934874568b8c96193495e56278f2e589a5f6d5e315422fb25ecc74d086a082c88a8bd8ad0b1e4cb13c46d10c956f61e08bbb194a2f4277fceff24a6210aa5bc6270b6a52dc4315519802a50ea407c33501ae0d8a2cfc80f1026205c2cf54f3910a632279cc90904852e9e4ce86930d22080cc5a489d90ba3fa492f8ba72d0a3ce444e894912b6280441097912d164b7449d8cf52a322a1c5618b432b7a589c6ab85611ce653ccb6f812d2ff9546642e8fe917762cf4a8c87d10e515a2e59486fb165d2276b428a0112b625245d3885d1fd2497c4ef89dd19ea2f6cc0f970d1642299c5948b09106e355439490df08463074101849d07ee22748c04f39ad0a28045d3885d1fd23ce43c28b43167a2c845dd8bdd25b95a165d3925f10ba36f4671981f2e1a2eec59456518cfe1a04a8156438d924812a24d139267d31f6679862f0c0a31f4a24563b992a58e687d94c0ac3f434c30c80ef200e32ac9ad977f01cd584e0e0937cac2316b480380e68acb161c2b286370b6d57de1d897eeabdf20bcb51431587920c52ad5c88d31dd3a164178e84aaf30dfcc1343d19dfe0f42810c3a9204155d64179740aa8f2174b7f40c7802a031a672c32f19c9310e42e8c42a7234db49c84ca1ae0e3282a7bc3a931c552ce33595f6a94b0d5cba15475802a56aaa1fd36d29ed36163828d849c3f0ef470f4fcf87523f3a926c66b2499509e0de9798a7db460cb284d83803e360a9d0c837313d487e1df921ea7374e845d34c69869a31a2811c15f20454b5ebc497849a9b3534a685093868e424a0c5c3430315185630a80929eaf005496b47d586961f526d4c34330752f863d78da882cb00547ab40eb81d62f820acc15917c1057e0af8be081cf039c5f040f982ca2f82065c0cb17c103260648be08187030c5f0401d803a03e20b4c01d02d1006e00d816882db006c0b6411d80360472650cafd15c62d446508b88a72b2e6c5828ca116b14e4e56e8adf1fb62baa9c4caf90bea2bda9aac3433076044c72c8487272616e2981d4fb17154bae5df88210dee2c02891c677311a21fa875d65920b318e474a418d8c3616b40c690ea9f631d940c88b9f22723ec430d85ad01de374a7d8c76516d20644aed8b9e9d6331044324d0596d220c45ae46a7a9a2349a0c8c1910e3e3794b3c87650eba20ac92483a72dae1efc9638bf90d4e1d9c3a386771d621ac40fd90591f6234146935059963a2ccc5b48c272e520cbc82c4d05adae0cb46824fb19b26448a758c4d5003a12b42db987f0b7537960c8871f0d4e44e45fc80c12dae40ac30d85ad30721fe696c863b0b6d0d4e1a980e883231d743b28191214232c43a386772e0e21347588b8d2cb21fe46f2973a9d631d7489c90a11d621a9c3b4920f1f624baa976cb11020e2cea975c01b0c3616b4c1b85b7273606342b2865e9f63428433b875d0f7e0644426876519624b1c35387470c4e27447d289ff19464bb27d2c86320d651d2758d0a10eca0644353875d0cee3ac4426946c9d6332c43df86a70eba1d1c7588b1916222c547fc8aef161e4a644fa89cb2ee93ac665887650f7e0644963875d0e8e5c1c7588b6516c23ec457b4eb18eba5c1c01f8cb121421d943df8191258e44e43a386771d623e9408391dd1f62213457951dd812a2b9a7d2cae303a63732758c7470eba1d943df819119624b1cb8385c316aa2d447d88af499631d943df81910d4e44e40b7875d0e8e19dc658973d16d62de45d185f5163e4b1c5d1884313f222d44fa89cb173a2e3c58386f3159e2a4c7d28439141a0ef418f8e1f0aaa) (ReplayFast.packedGroup 6 0x5d3a8facaf316860c7c0d88ad9164216541a48a29154e29ac59e92530dfe4ef44f989f513f2269467889cb116a58f471291190aaa3bfc8fa8ecf247a39e45f58047179208dc6c6523d8afa2cda8fac55516420d5435b8aa714d611ac2338aa49dff11a40e484a0988b0d5459b90b716862b648f2834914522a9c5358c45237e42044148b491fd23bdc5799237111e0c7c0238b4724a65d3c77f87910f2627cc4fa89f919e2272c45a93811b9a12848bb857d26e531f61a195cb103a19fc0754349869231f48f2c3551682339e1a18c0498fb0d546738b390692462c5798c57168606c42f88b0b18fa2d1cc068b3d200e4db46cb4d899fca0e9263ecb0b18fa339c4588b3898fb0d241aa8c57168606c4b07907f31722bcc3888b47301a2cf21a4cce7167217c45148aa714d62c846c4888f11122d1c5a48c7d06922c2a63ec35519ce2ce42f891e30fea0d546738b39237e315c2f891e3246e2b642d584bb1642362457983b111122d244478b4703622a9c5358b3d24a6429463e8b41167617ec2fc91e5140226946de86910d322054336839301fe5c328f2c67d0b56315cc1087892361427e78180ea9b130d546738b3918ae17c441287191b124d9481bc5ab2f6606dc7d9c53f0ac936261aa88250e3225d459e8c571b122d0a1a4c3490b5937363858e2499cf0d5467385f11b9a3ac45a385f5167618bcabb85b709de590ca994eb1911e4ad45a04dcd86aa339cbb89183180a2d02673c35519ce1c4459e871516861c646c4c5f115e62c2c0d8980d168e223c5a096ad1cbe38841718d8917ad339e585835514522a9c53596791c2e5dc45a48b470bea2cec67980fd185e2c847f483a9206e0b1a617c3550232046c34082570db64df45a04a338de627366048815131119166b68b0a86ab27341aa87f116762ce43228c2f0bea2d1cb308a32985f27341aa87f116762ce461783d719ce37342108fdb190e2d1a6e6c9cd185e0d0c1eb8b3706aa2ce43228d6b280e08748e985c302262b62673c9cd07ae3ecc5a18b3706aa19144f98cf11d622d244448ce71af62b646e68df29d6327b463d89f319e227341a183d703623ecc5a18b3706aa191459f878b10ca117465c8da92dae481c56c8dcd95e607ec90b4c2f83623ecc5a189cd06aa2ce43228b0b14662d1c4e88d4913e627e449988b524fa2b646178af3007e0c7c1de8dcc939b2c847588c2f15e60ec40d88645167e404c5a189cd1616497cc7891a7169127367588c2f15e619148098b43063e2c841d88b3f04762cdc37c811f03620d543f88b3b167228a45538a6b1222339c4478b491fd22d1c3c5949f31d6465c4e6833b067248c48be8d5109c22262758cad9166e0d542e18b3886ab427c1aa8eb1249e492a758ceb10c8a2d041aa80c10cee1344a9a509f8c8a0d544128f61105233ec8098b410cee030426984d10d5240ac0c680791ffa0e5c154936d03f1404e38d8c549b9b128c0e38dcc9ffb0464815435586aa3ac632297b3168221d633b8f0086ab2cfc7588af316423ecc5a18b0b06aa2d24326c78b0de621d21aac8891ffa191442e8eb1168232c491e835509b216dc2dd968b0c9a56bc3db95009ffb46443224fb3912633fc3224eb19d6245045a14eb19ffa0f845859829168e2744322871f104a15047d983e515b22cfc4448b2116923fa43c58eb09ffb3ab43224fb3adae191264ed85d2c6e471c536c67901d519168d38fb3111a15045a38b3f16922cf45148aa714d6191459d8a6d112633ec7b08011166e599c585925715b2192457980d910be58044f98a01058e1d4c6a4908908de11b49944a6d967a3ecc59f914115e61bb45908fb3167e2cf411d8a6d0c4e16dc2dc84df01fa224c687882913660e9c4a08fe9071929b659f8b2104763ecc446854116922cf453680fd0b76137c6878c1914063c22536cfb3111a150459f8b2104762d247f48f0907625932322cc9d1f6656b43208645257a2d0453694f119124c127d9cb49167e553c5a38b3f16861e2c64e88b1167e62e4617970e993b3274c704e119c222ce264ec7f1193a2d2459c8b3b0b122cf47d98b3f0cd628a45538a6b185e2bccaa88b43111a224c5a389112ce22c2a7d9cc9d167e2c84c5c8b472a9e3d164498f60905b224c4164c9d9672327459b85c315b259e44449752993b2cdc59c8b3d167e170c56c888d168e221c64e88290e420e9c1f183dd15e62c2c4e8925f1ff938f62e18ad89b671c7c3574c2f967e30bc5a38d4f911e38ca617c83b2e462d1c1f28c451ad2553a519d6d7111e1dac5a049d58b0e02642b391f4913b4db46934875877a0cbc235823b1812370449f880d1e89217ea438bce8b3f080c2cf896c836315040d887d1aa325e9a2a0cb471cfe005477441b1836215045a488851c8a53cc95b8b4316422c2c3e88b4510a65a8471e861d0c322cfc3c489d516722cf471d8c2f15b238cc57947d18a822d24442801503621f44730861d10be2cf433b8c5b1c7a0b5416f87b50e86616428f485f8fa2186459c8541169222147228b43256e2c2ca798b21075220444068a29154e29ac7d98bbb13be27944f38ced19ea306445a8fc92d5a38f421087890f5e1edc3da8e65183e2cfc95e820301ae1b04ad19697033602b446484e511311f462a08b49036228ca2a0cf3b0c1206c47108b450a8222443e8889c8a83)) (q (ReplayFast.packedGroup 6 0x9cc3688e351d863bd45be87551fea30845cb80ab2ad21e5c3ca972d0c560404b268d349feb09cc617963125c130864438c21250e48ba627d8dd0d1f3bd43478e3d162d1a3e65986d116fa1bac99d8b2d1c6a3bd49c084bb098a1a3c5b191c31fea16bc49a8aff019e32d462784f721c94e0621c8cb30da22df4375933b165a38d477a8ff704125c8c57f533b8da24cec9279380a05340a45e05381a6761b4477a889326e647b48158829072b0e5440e537380ea16142a281b6a6773bd47a2933b0da22b9406085c316c54cee77a9329912633ea948c6d11dea1d1c94887f0a56f0f741eb80c0a523564462a51619b462b9275ccb631b47170c5a94ce58bf63ae2659c6d1170d30ee1978cb31b451b4677a91610da22cb477a8c3b172e1e9485d8b4108be3bd441d8c3b172e1e9485d8b4108521b445968337002a2dc415683b519ca256c4ac8dbd19c6328c49694111e2a0fe437285d300b1339677a90bb16820ed467286e5104227745ed9243a3362ad285dc88b1c8e622c43b4ce59dea222c3a3880310020c4c2c18f2d31622d0261dc6d1165a0ed4417956919ca01a461d495f887a3b845098a0702f6257a672cce51402338c61dcb530da22cb461d941099cb1b44ab48b2d105e34d466983b51d86490c724862b144e06b45b88ce5162e2d4c2e085c716c642ec57252438da22cb44178d350c4e0b9c9218b52a4af42ec5b85243a48655dc00b52438b8e2b9431d92429d871d4c5be46d59fb62d8a368c6d50da213bc9b68b531dea073c7f283a51d86044c38a91e5a3ca2b92708c84d06911b5636884f10daa005c0e1920a8dab1b4422e8ef505ce121c23e8b9728021b5492b8ef50e2e384438a8b929c2320ec7088aff16a641144ef89dd13ce01a46518c7b116a3c5466988410a6a5d1c72452579d8616e236ac6d1090e2e5ca00825908ba13bc9b68b531dea189c2da83a1074e315c5c986d510cd0e6e6bb8119073619fc37152378c6e18ec00b51f59aee1f0c08c91f48dc31c5c12886e08da31b446bb8b531dea16ec089811915ca1f0c38a91e58b8e2e4a36aca0119c630ec41046d19dea1e9c0e7c11b193d010677a874710361a0433f86d5100a1e9c36886d30082073c1d246d59dea1fac33f868110363bd43a3811923ea1b541d28c9f23c947d63708259312d47963d39291002d458662b8b92a10f5824bdd4f338c7216da761c4ef09e2046c78e81188dcf16ec2db81110dce421a75ac4ef09e260b2758d34509de4db2724cb7d0eaa5cb2708caff1c220f2c1de8b93162e507471ec8931221384657f83c915c9337666e81b90035337685181b902d101be66e879500dd35d644898689ac71c4c01a4c87875e0cbc23c4c4b8f2a31ca622c32f075e110475a8ca6911311acc3747ff8c5611bc433435b8cd633b4651894b199e0d6c422468d88723f6a322c68d22c10f460fd8d1e86930f4459c8b37069238f21aac88f256d0d261a48b21069e0d522a0c719267641fc1a68343009e294a1a4cc2f16860d542a0871915e60c7c1d883d116722cdc3888b3d098a1b941bf88891fd22d043228b47111e5ab4210849b12b626941a486950d22495c3a3967c869306c44448b4906fe3fa41aa85410e322bcc1d88c2f16860c7c1e88b39166e1c4459e84c5168219145a3888f2d5a108424d895718f6334cc10895b1b7a261c1a48aa714d6204c40a85a708f25c342e18d748c8b0dfc4448fe9169206c46178b4306aa150438c8af3063e0ec41e88b39166e1c4459e84c50dca0d245538a6b277a47bc92989f313ea27b44fc881524f636f44e58c7b116a11e4625916322ee170cafb45418a822b641e88e108a8319142a08e17168d15066178b43107615043ff8b3d301a2bcc1f28ed106a91ffe6b487ff15e530be62b835487a30d5462b83d115e62d0c18f8355190e1c4470b8d6315b2311458583bf168e27441a496791692457c4fc88b5094627cc4998cf10362387c22e908107ce2cdc91b80471b1a04b41188361065a5dc461783a487a3321c4d18c4516162d1c2a08355190e1c441a483d0990f3114585834906aa321c38c8e49168e15041e8d67923162d2459083d118623822724d829190f2cf46b18c4524ae3ac41f38c8715e6358c56c8c4516162d1c7248ec313e53bc633e8ef09d8728a45538a6b1e653ac662292571ac62bcc5858b3d15b228a45538a6b1d623b0c8f28b471c9227cc799cb3731a60362761c3550462311492b8af316162cf46b18ad9077e27e4724888d16865c845a0890f0cfa33d4a9a881d065a0e641b180cf1e653ac66b18ec313f222c4724cc4516160d241aa8b471d62457c5a18e4916913b0e6228b0b06aa47947588b430e2a3b0a8f2c1ab1ac62b644468b43242e2cda761d0531681358e1aa834f1ac53ac65a385413019358e59083552c1e2bcc6228b0b18ae2d0c18f87ff168e223c4ba925711122d24a7b8b4108423b0a444cd6306a91ffe0d8834906aa28a45538a6b0ffe639c59e8b49111225d2622c355188a583c9b24c45988a18647584c4586aa315c62283e1074e47945a391f50e2219d492593290ed22d02994d1e5188a0e9c1f0835518ae2d1c8fa86750e22492c35586b109a64af6bd980788d570dc411286ab256b4b3c2d9524b8d5e4cfc112821d241d48f602386750e22485c6c681fb04621abc70d87470f12) (ReplayFast.packedGroup 6 0x2e52424d1a7023e007470b882b20fe02545fc80511092250c49883a714f220bc4c7868e94f350143298b96931f13e44c78b150ca62c5a4c7c84910db0cbc4364943874e2e1453c8b1317065574436c82f08d640745e74849a83a194c93c973f1f421d249ff8afb0c9a2dea329d771026f19f4a694051874e02541a4925f1fd239fca3689d100a248443a4966280a327cc4fc8ca3126622d47798feb2d9d007604a91a71ad2007470b882b104a41fc1d380510cea4194bb884f11a7a04dc963886d0ca617c432892cf0b7203f408895af002e5dfc10d82550e8e6104abe8e1b065a0d243c488491286009c1a4898f160e2a6c52f8b05291e2bc24c7cfe90692387c7b78ba32af22cca424cb0d15de2c7438588488ca7385c8d3882b0cea5dc409b92c720ca13c41d3907f1ad216b432980cf01de039c31d935b002e5dfc10d82550e8e6104abe8e1b065a0d243c48943161a2bbc58f870b23e5250e7f4834930662e8c5828b332af23dba436c01d012a35a483f80510cea5dc45da93828ca75d242dc41378c5e33cc09b81350cbe43bca5e8d2f2e89014641583a71c2e469cb8390cb00a20f4631795df05af18143f8405180a2250c3a3886d0cee41ca028d8bb10d900766b4803f012a469c3728711003a223c4118cd101fa044c4c783d100a21d1c85093412dd6326466e935b08ba3fa416b841a87a31c4437291a71f42263c02892c7013e194c6b88b97166a19dc353843924aa0cbc80384d107a135c68d386e50e220144963809f1f42194c963843924aa35c459686770d4e349c80384d1065a0f462f883d10d6535c67d08653258e382443685f1200e1a9a04fcb1516125c1404f498fa34e1c447d087f112864b1c329886d0d4e349c252832d131e35c458f498fa34e1fc4963898f160e2de45b5843924aa17d4423909130213e866138fa0931f1d3c4c74d71962a2bbc584970531ed263e8d387f1258e263c5788aa3144a299c5938b25087249542fa90111a3e037c06b9008931f469c3f892c708d638349c4864d1ee121b65cb8b17165a2bfc3268b868ca70d24894946d020e10a4aa6401d8e221b946b4803f234e20a47b083a710da33cc2dc8c9f0b764f8c3138637011e333426c8017003e263c00e81d30276194c0b485af1ae21acc6008a5705be216c86594d708362e5cb818b17165a1174500832f15fe2e1c6de8c089ae31d1c6558942803b3d8438886e5234e04fc33385f1032a05a400e8619259e432c1518d710e8e4284bb68c9908ba106a6b8c7111ae1432ea6183489ae3535c5ca8b9729de5c0a4c7c5870a8601dc600486d905204dc436862721ed21b64148135026e03f41d38f610e221b946b48095234e21b4c7c898f162a2c2458e8b1f105e027a4c7d1a7012a35a437287111ec203f44148137026a21b4c7c83a7023e263c1978c2b17462e3c5498acf16b62c1cc0884392ee60c7c49d893f1b7a11a42338cf51832256cc159835094623240bb8d70985738fc5008dbd2e19263e38886e50d122bc45958aa3144a299c5998b350f1610e471f8b2d2a8e28044ff8d270d4e17c44998dbd1b5a328c19684a50b5a30ac85495ee90db469c41483a706923fa4a6190cb21a63d44ad58b9728fe21b45008a071b7a22d47b5898f1611530e73f9129020e2c5404f8b08a93f17ec46050f7a1ee16daa43c78f2d2950ee59385f51649500618794c2a677592426c52e18e924842948cb6f22222d8292bc87910ee120cc4551e590ee575cc4551a3a73a6344aeb8016a26f4c5c2d9813b2fe934f669e85869c87390c34851118bea32da3b5c00f0ed540a62568f82a03f08ec5324ef5884262a2724cb1316321d2472492109d87170c5874e698b822c32724c9f319c62c4c58c8aef0dfe39247c28b1a9c9327e445a8b1915de39246ca8b089c9327e445a83f11632217493c8aef069e27443248e68996758e46e54a8d8cfa2132368cced19461a4442184bb22211a3e08f83e507c62bc442f8a8c87272d3c57a885f1619022e445810c81032d4c368808b1726421c2e08b6301022084a08868f165902060458b930b822d8c2e38ae51dea50045cb8a4113ba338c1c98c7b00f60204237986f10ce2c5c3159256872732cc0458b931dea50045cb89dd18f6589c36890871c6a279460c8c4b2bc2277c6518ec31c92014c21e88470bf62dc4316862f2aca3e3c1c94ef58c723bd444591a29feb15148f64e538d8a0be43604c4f88de5d1a443c3d5226d1a3e0458b930da20f341e08ae5162e3e3c8148bb287274794045cef504e64a445b8933b165a1a3c57283b301162c5c21c832f072616245b1943b1b8a4b844438b9687272cb458b832f08722b9413986d11c6a30ec46a8b6313e650ec6a4408ba6762cb43478ae507664a445b8827319663bd40458aff189e50ec7fa8817072610f49708b97184230bc729845f0296407a970cb2d2ad240744234ff5a6761a3c627943b165a32cc57f823b15ca0ecc13986d11c6a3bd4970843d03963fd46108b972ad236766ce8846a8771b44a03c5f10ff316b42d598390ff240aa1c9c68f15ca2bfc02386d12cce4cec59683b325222dc46598e351dea205c2c7859107262e5c6108c2f18364e0626f8f3287272cb46598aff04763b0c5be9163127e2a0c55f8cb5072609da970d33b165a32cc57f823b0d1e2b941d9929116e2))) (q (q (ReplayFast.packedGroup 6 0x1446b686e51222223c1f18095234e06946b493472ca600fc1e887f10c7e0d243338fe9225236fc30a81910cee3344347821d044a1aa4ad780790a2612e426f886d0f121e2c3a08afd165610a414d953090db36fcc108a0113fe281c6d68ca3116a4a4436394e10852284c7ed93891b2a2c9a347c09500a2244444781a51ad24d1cb2987f1007e0f4431f8349234e199c7f491291b7e18540c8868f07c619dc1ba86b3230651dc5e184ad2a3616dc31b87c48d1f108422c82251f7e0b54a3b87410f12284c9c48f711eb250ea333c3e3022632e472c83591d0d18fe9a38d69012a469c64d8df70c2b0af45cb449f9fde2dc215ecb2d2ad251fc54a8a011b7a36b45c38e0115fd06960288911111e469c0d282bd309e2e545cb82bd069e01446b687191222223c8d381a51a064b1c04a811f093e1854c278b628c2b469c68192c70c2a17d4c278b708c2b1d246818615309e2cb230ace29309e2bfc5b88abf15060c7c1d898ea893f340c1a283e3023e469c55b8a7b2a462bec5948b5f16da0ec42fa98eb10863f6c3a38b7d0842449c1ba940931510af60d28d0300a20d146b686e51222223c1f18095023e469c39396cb09c65cfc14198ad08d6127c15e8b7b2cae3a142108b7d0c7e510c77e971e857b340c9638d6d0dca025427c84c51ee247bc3348df485074b1c5d18b85171e18cc5bc866b0bea47ba0d2c0511ada1b94488888f07c602548d383491cfe069439387f12d96138cb9f833705062e8c5c28b5b171e2de43a48fde85070d248d381a500a2244444783e31ada1c9c271973f066e5b2c3f88e7f0dca025408f98ad08ca127c21482831d0a1e2c5bd8a7f147a2aec5b792911ee213143a4866f0cda27b4aa38fa318f6251415e44e398d25a8a24fc88f1706352c5bb428388ca10a4742878b16f63dc493941a586920144488888f1ada02548d38719069e06945d18b85166a2b3458341a580a235b448883e3234e0d3c7f48719007e223c73f83490dca025408f81a505062ca45918af123b22a8c5338b33164a0c7c9708749098a378c4f989ed13f21e443c989a5128a22d4348849f102a5ff41fc428387622bec57a8a1d1536297c5828af72f464b849d784c524ce49c44f981a90f221e4c4d28bc90c5a4ccc34841a5869e1c641a4888f012a469c0d2952317062ca4796828312b506960d2831f160a2bc497089f3050736f414141a59fd239fc08f81a5085247642138a8f15960a0c6de895b1402128466990df144e418a141cf6b01fa33420d2c49b12b625644ab8dbd194624b463d92e1151e2b2c59983371ed61a3c7394051812a047c8d3801d00a21b940d2888f317220a4bab8e33074e412c14184e30c2a0d2492f8fe9106e199c5778a63153e2c2418f8feb125a5184b56842114c20fe44ad89571b7a31ecb86868f88f2381466998468ccf62141a44615911e601c30a96fb302a534c27785b71e92199a271c88f10520e9c71998b9234e2e145ad8b1f160e08245b588bd1292138c7e989a9191e491c534842116925ab46b998072df6534c42b84ef0a9216dc333c4b90c6e148a271d1a7166a0cbc5678a511526223c3a3874d0e9660241a48fe90846214c6da8609101a19bc33693b916f10a0e44790d30c3204ec3338fb30b550696028801d012a469c347871924f20694436973f065e0a0c5d18b8516b62e3c21c83a90e920f445e7918d13e6033c4d288bd17ea388a1e8d1a707a24b1a141c01d234e0144347871924f20694436973f065e0ea4235828312763fac1c497ed258d0a0e00e80510d1e1c648d381a510da5cfc235927907521b9465182830b6e16e426f808f01fa04446ac893f1b7a3064ac4906f2b5e1a0c27580170562546c3a287470f123b94bd04283a34e5cfc1d48cf5065e317c651846b012a189c3178e3f258e28045038dc31b7a0a0c45a803b17a257e42718b7a90db073c7c786371afd138e4178d492d7639c4c33859d2d950a0e6d68dbd17062e344f884df0b762f0407e973f184e35620d2c01d234e0144347871924f202541a48e7f05062e8c5c18a4d15962d645c6977729fa28044ff84df09c613846de8dad125a2f0468681a52e7d0a0e1a4801d234e0144347871924f20f9471986e513a221b4b9f81cf02262f047c78cd1011e189c31b8283199a590c00b83a3273e117461a8307244a1d1490895b313e627fcb768ed890db0d241988e7f012a0dfc7f48927075221b47f5874919462adc53d8a3916f639c4b2b87f11d0a2d7a493c331170a2d6c5c792e107521d2433589f3231a269445e80cf17ea1a42347c051003a1c9c1a78095234e1a3c1a48fe928da21245c28b1f288e2c1a424c1071c911a3e8d38051003a1c9c1a7904b007e1b9404a8849124e20bc347882919a204444c7882f2e0a29e4a69937d103a13bc70986e3065a189c4a1498f96522bc4584874910bd1a3e8d3801d00a21c9c825834f1092249c41786e5012a263c59487490d1d249e8d3801d00a21c9c825834f109202545c28b1f160e60345cb92c729a618bc6798d3f2962249a4c7c3a7234e0074028872720960d3c424882f131e29e6a0e886d162d263e1d394d3103a13bc19685b70b76189c31d937d0dc6250e1188dc290932e8c58e8b3329a613bc2db85bb0c4e18bc07e92c73061014600e91a71c2e20ac5fc907f00a221245d195530ca6) (ReplayFast.packedGroup 6 0x49458b829f04e60994c068e1f07ce2df4a4982cf8cea2132092c29f1ae251fc4158d7f172a09cc1f08aff024a19a433a867f0d022df407586ff17ea47ba092cd7128fe20ac1f08aff063e0f5c5969569053e0e9c5728d7f172a1e2413986db04620b3ca0e8b7d10861bfc4f989f919e236f445a8d8d071a049425042cf9ae251fc41583d707c22bfcab4829f074e2b946bf8b9504e6492c5a987470e1648f448b8842853f35c4a3f882b074e16545728d7f172a1e443c98273053e0f5c1f08b2d2ad22bfc18f82cf12b2255c6518c7b2aca189c3e58a4f116610ec3a88ea8949f05bc21e8ea9286e1d1c33a933e91672afc5208d5d20491f2e3a785f91d522dc45278e56859f4a2424d91191dfe5cb472b85f9068a2dc440e970121dd0a7e2f88d7110560e9c5728d7f172a2afc5208a830f221e4c58b84390f9627cc4fc8933116a430c459959916e217e46da85fb2e5a45940448bc925122484235846530f64bcc102800b053e0b3a6dac46f03924e32459c7cf0e9e1d44b0e911903925cb23e5cd7f172a10e4a3f8d710f1209cc77294370e8e1f343e58f690cea326426f8e1b0d5e2d4c25d827d03f62bfc90b8047116535fe70b8d719ae651fc6b887110081059e44788290c32059c8679137116135ce8d38b969ae32d8c6d1809515c935763ff972c9a9705dc7cb469d92861a742d74bc5978a38a269fc11928f650fa67cd0711ff932ee1a58efd19753346b2c8b8c957729fc55d8a3d165655646f44cbb909a41c4a4480f90faa17b489e80172852377265cc88f3029326e2db85bb0c76592264cc7111ec9265633e881d230624e428e84ef132a600a648c79d0e7d31f62608694981f1a2440f8f250dd2010c5c74bb5976a3a742f485ed0ada005a5dac163181d091e04d824728412b3621f90af222929e64f48225197616bc1bb84d1230527a61bc89e906f929b607180072d25298641a87910c523742527c3451a0643bc302958d19224ff49f980c2943f53446cb49eb868661d24f4c81b30ae460a311ce63089e188a4a1c67b14d9188e3118e63195608944a1837b1036460c4c7c4d10d65250e73182250c4632ac2d486b32c8229b2486d815162d21269e88b168e4f2214c6346c9872e2c6c333d28f15a90e5e1f3839715aa199c85b8b188ccf1f249d1908100810e5e1cb8b0f0c7f4cac56a439796122bbcb8283e7072e20ac41488930e4d0e5e58a823b15aa2a7c5108a63161a1be402380c1105640ac38d80fd16320c7c6c6890d196a2f6c974895d071a0e2c77f846706760ce4c0543959402338ca0d409f962a2bbc42e8b190de6027a116c21b0cf6013c08e8099199a1c4484086af07ce0b749a5824b042503d611082928083025419583970082194430b861b0b7216dc77190f10b5d01061958397111e025402791a70b5616b4067905d045a12b426b807500ee03d476e8e1d2a0633cc2dc902b193e4b1c313936f00821c648c597c3049e379ca0e8293143e27a420d834924be0e54ab28a0113fe24cc65192111f122c721cacba31b4a2c7a020c5ab045a12b42d680950656135c03a8e1d2a0640ac64f936f072e223c8d38cf3258e031429f9155214a01043338b1e8083223c0208b1d1c920d248938b16808319242dc8c9f0b5612b42d680cf111e469c02083e710561b24a69946d10920d22020c637111e3f941d083a51046117423e8c35060e357485e83490e8201046d2422d812a0cac2d685ab214a0e5c44791a70b6e16ec49386370c7601d40398193002e4b643c384d723da007c116863f072a20aa354c4f9301a2bf2333cba3170a2e74c068b068c7f033c02788230c7e1c64920824d051e49e49e3834913d60c4c1818741283a199cbd48ba28ccf0cc42118465077e0d8467c849a8c7f417406786490e4e4184a5d87b32d3e106c5ca941d0c7e0d221cbc0950cce16dc2dd863b072e185496c9860872f199c2db863b0c6e005c75285bb104a1b94414832b012a469c1ed83970e4e1aa430b861b0c324b1c49385af097647b483087b3285652dc5cb492794563874a8246a9812a16ac2d6929d149d199e87980950cce474487880750a7e06da333c825065602540608eed0d9213bc70e865b818a207231fcda51c922c7a195c09506562094414903719f60f8430b87270c2a1b2431f46158b6e16ec31d92d92c92135c2d7432baf660254027832b0b6e16ec31b863b0ca24e7c00b85ad25b20f5c1a18c5d0c2a1c9c12c953d2ca250043714615849a4d74180828f043e085403c84cd02310cae4478095234e0cac62e882b190a0e9c498861507a2196c2f886170cce1aa4436d1c9030d1aa68d38c5d111e5cfca0e8b7d1c6a2e545cb868faaea1b444ff4667ae7e0d247f491291b7e0cdc8208fea8cb716acc1c85ac8c2b0cacbb8918330925dc48c1861709ae55b42d7432b812a013c4118615273e16bc2d592cf0656073c32d8c7d0e4d196e1a1950f281e0934124944e8657563430b92b10b7203f4967888f234e4b1c411804f25b6026404b96430c7e1c9c9e384d92932087c00f834904c60a3c189865b0f8a0cac4f487408cb75cfca0e865b17460ecc968465ba8fe0eccc228f6a8c7f13bca994615812a43c425686170a7e460c0d286372c8620720d2d7b30b7259d432f409580a224441f1809523c62ecc078865b0ca2185c9f5949a812b)) (q (ReplayFast.packedGroup 6 0x3bf4075437d8c0a00543c080e8834b00540d2837d2dae03a21bec605034a005447c945e834b00547ac837d034a18245d1437d802a00d41be80e8834b005491d8f65002a3d645c78d73034a1fc45cb93050f7e0884b7041a5802a2e7441d81a50be22e845df94bd13be08846518ed92dc135ce00a8b9d107606942f880e9160e2e8454894bd13be328c76c8b972dc25dfc0fd822505be51d46b94f65802a3d9458f96e729793df630293969ecb00547ac84391eca1fc45d0860b002a3d645c78b352ff630fc58381fb0dee39927b2c0151eb22e3c59a86111eca30fc5ad80e9160e07ec5d086f91cc93d6600a860516d63d645d08015263d3d6633a801501d252f41108f589ecb4c1430897f89db3005476c4ef3a24e005a76cc7470f7e502c421437d8e3e00d20d2c1a5002a3b620d2c01506fa2c7c7a485f11eca5b841108109260a2e8c0d28ef31741069600a8b6b2dc207ec58f87f11a060d2408a842f034a27cc49997332c1e2bb27b2c01524753d260748b07078a2e821bec3a71e923d949e6837d236e5b827a4c0151e922e84b6080e89e933d247b2c22529793d261d380151e920dd440d8f599db25b827a4c015236e5b8433c867b2e3e0f345764eff8b5229e2779c01506ae0f1ca2988f915d93b663df8b969d7319dc3df96e09593188c5644e878cde3a0619e88d09cdb16b42d794cb09ad3866480820e9a5f1d9462d803310a661646974c1790360cb460b4ac18e922b02192c19703260c9428e80cc9bd7044c1d28259039e005a6b9cb0701d22d2458f9473078a3452683c0e70b5d06960d28b4899f3007c3428e0c847308e43cb846d23e12f163a98bc52ba132c627c8b768a4f38a487f89ed124617643a48e2913da31ec4f9898710c6219cc438791034e2f244b08cb10a4e13042844cb19f8e169c059899c985f4b1c6818e7e9803497ca3e4be98cee5a6c3b28a570d5a2a16c5f8742949f08241de84391a92217c68f89f30eaa0cd41998933228a46aa45ed813030d1dae2d685ab01de2f5c919463381e229e227bc5ab0b5a0eb609a902a83d722f44f941a59b962c7a074cb0716b603a45ce888d11262e8c0d28c57171e1be40f58cfb166a4d941e8901310525ecc5c2866b0552185426f90f31bd6306c1b789ad185e061c04086d08553161473641eb960e2c7c0748b9d034a315438d8b85041222345d18c57171e224c5ad8829074e07ac57680c1008e12ec683902f047626a459a8c8f150a4dcc61791ed109907ae0d280e9173a315c5c78c550e362e143358b0704122d6c37c888d1746224c7b08b3508723e547fb890f135a439427b8dea834b03a45ce889319fa069458f87f12e7a03a45ce888d258e2e3c4498b0720262e14319955b041219ac81789a11ec235cc59a41a596d603a45ce889316b62444aaa40e9972e3a1c5c2876b174619dc5ad8b070e160eb400f81a5163e03a40f5874719621d9c3df871109aa4b1c7c08a0d0f12386a0f5c0e9034a0eb400f87c9172e3a1c5c2876b0cee07ac68183510566473439f8e0d28ee15bc76e8c9923821f120f5c0e9172e3a1c5c2867703d61c44b478c9883d706943e48b971d0e2e143b580e90fe2025487640e98f922e5c7438b850ed62e8c67c81a5163e10e458383bd075a0c7c33b82af19620aa40fd8a5703ce07ac5278115225203a499e88231c31293e0f591cd0e7e15bc3e2830f238244b43fd42af963e2e14388835285530eb400f8b971d0e2e1433b96e10d66134c15482b31c190aa67438b850f922e5c33b86b309a633e435788230e225b841d6801f0ed644a41a68e0d055e07bc1ce83a1037e12420d2c3ad003e33e43e48b971d0e2e143b58677149e08741a386af0d661c44411935106ea064c5f484d301e216a4353935b22520aa484982530aca4f7c0d24be98cee1acc00f908f28ee4734a1243ad99f22e5c7438b850cee0eb45278eb92f66492c9ad8823044a29e435984d101d5293e5cb8e87170a2d6c6589139268e5ecc52743ad960e0c7c5cb8e87170a1dac5d1867716b61c2c58f8439075a1d1c65891390ed21efc388920f258e4e0c7c18e81095a1e2477d491781ce16b21d6c7c9012a2e5c7438b850ed62e8c67c8b1f08722c1c1de831f0cee2d6c576891718021acc16f82d303f60eb44878cb519ea01ac4ae835f0692126c1968be8922f2bb45cb8e87170a2d6c76c891709a21a9a76ccb5b122e2c1c5ad8b1f077a1f245cb8e87170a1dac38584d101d21c447fe90ca99f33a1c5c28eb90f922e5c3b580951db220a44ba92b709a233e276cc9750f922e5c33b91911bea44a23b5c88f1a6e1daa743ce871d731f2404a955a9d4b36fcac04e878f923a1634480409cdb185c0db4e498376006a706c73f0e8615bc28f4e01a34e3d4496381b1111e442a6f1c4651c0a041c5038aef116a3df26eece6d0fe136fe20b847f1aff11f400b4d73865e23426aed71f01992fd60758376949f2bb448bc5c316d51f2e2d68ff50b5d0a7e6b98125972251fc1398d7f172a0494b078aff0f96603414f8b7c8f9735c46b68b16853f04946b88d7f172a2afc5208a8328fe1e2433a93471c3641fc58b8231165a55a4810412595ca3ae442e8ae51afe2e5455f8a41150635c4139882b074e0a7c0928b1729be27e445a87cb30f611acc338e0d116704849c647cb9afe2e546b8947f1056) (q (ReplayFast.packedGroup 6 0x76c04e891c98a300a46518c950e9220cc21788470a6a42cc2a0892d066222a446289a711de2404490894b041e0bcc05e8c5098bf291c0148ca3192a1d24419842f108e14d48598541125a33d4198922d237a2314474891912020bcc4658361078a083c0038c5183b654aa465cca3106648b42178847192a24b4198859d01ae252c0a981a71195291e6518833085e01ac42385f1192a14d43a390b30a8224b467a833106ae38ac1b283a7078e009c0bf8f411152231446088ef11ba2484536859d01ae252c465845d08e62a4c5cb8b7928a610449b68e77148e2e3a239c47308ea425cbee48cba982345c4659096959b328c419842f0f0201ac3e48847192a14d48598541125a33d419885cd1fb617ecc4c8b6b146229cc45488c511822374490842b038a38ac1b283c714d907166518833085e211c2fd8c950a6a150449683311bfa0712035c7810a8224b467a8ca3106610bc19883f1002a2b3464a88470a6a01ac1e08c5f18a20d8482782cb1152231447788dd120224846d98db905e602cc7c481531fb6174c7e58a731296047c3458a91201631b4338887126053e2604184631efb406ca604db996e63f6c5b24db399ea0cc46518acd00d60f0462f8833085e211c8278541192a14d462882cb00ca26e44608595204a36e45438db30ead36e66518833085e211c67a806b0782413c2a0833118be325429a8c510596165481288c51242240445488dd06c224b453682f30ba6252c096868b1b722a42179c833085e0cc41fc943505e6406a035c06b1efa11747c44f7d994620cc2178781108e005467a833106c2033c7be4f898f0201ac22f8b31194620cc2178847002a62642f883a7077e405457441c5934e252a035cca3159a1e0400a8c9517321d245c08b930cee1d1c49694c11a2e0a6c0a4873f0e861ed43db914b002e01ac1df9445038a2ba27bec5f10b5a6262566c781159a2e4c5668f89194632543a3888b0f3e47947be4acd9f12328c419842f108e325429a87c90a8233d419883c11296317c8278acd22e642127c4cca3106610bc4238c950a6a00543c08541125a33d41988f8931320f046aa8c5f06c2413c165859d204a23045398dfc9f13328c419842f108e17c44458639192e19840d9929f0b593e065af85f516d92f2e5458a4917953df63c0892d10660cc4598894b08be19a482394c09d3f452c3594dfd8ba63e740ed94349b6733d4419842f06620f046aa917330e51e068d38780934f0b2c9bd868a8f0332644168ca3170a03a464a874922822e7216bc2d7105a328c21791a716f23f6c5b542d7905a005407489a70e321e04416801501d2269c38c82d719ea10bc1988e18934f32644168015170a0b5c67a8ced085e0cc45c787f10cd616ac4d38e18993333d46518833085e0cc464c882b074e32544238c5106c21d1c2f881fb019e1abc33a86770b5a1fc424f4c99905a1c7c8d380e8950b0a6c54248cb8106054a434cc992cfe5b82416c3311946457c7728747125a1194a60829b105a21a43448081119633d45348d1702ea14d482185411bfa17346d98a1d2049386641585ad074e3a7a6fecca322be3b943a3892d08ca530414d882d10d21a2404089fb1a2e36cc3448cf510660cc41ab83f1217251e42e98f469b67450441648cb99ea328c21783310b2a351c7ed88cb0fe227ee33e8c90919733d4651842f107642e4b91939290d320b43e48ca322be24b42328d1702ea3b9429a83312086150467a886918be4212434c82d074e0ef44348dfd15f521a641683a713f520b6651915f125a119468b81751dca14d4a6083312086150467a8833085e20b401380b3118a23046a889011242236c47488cb1b662f444348e2b077e038c888859d02a6020c84b894a90d3076c434820e9b672d946a391dc90d3457c0ba846506ae0fc413290c91ede406c4ab80830f2631ec0a985d110d1232e6518ee522be14d449684651a2e05d419890430a8210bc4198cf52982420c416c36106ca0ef41df802903b647744628bd11c31150667a8ca3106610bc1988541155e232c5638f651dca457c41687470be22b0c5e88ab7157e16b433b80cf06c20d941de81fb1b662a6a7b2d1a7159d20b62a08aaf11962b1c67a8ca3085e0cc48af85f11eca2a6c39085ad019e0d841d3882c9ecb01fc03e807b00ae014c02a8a69077a2adc62881fb1b9728bcb9648cb99ea10bc19888cb019e0f041b048cb994615048198aae8efb033c1b281fb2dc21ad433b95488a83328c6e5859519ea17d4559855911962b1c3f8854101ba2a5c3be8ab7202635a4083477d99ea328c3be8a6915351df6b9192e1004115062ca87f100fe01f403d80570146014c02a842f06620d841b283a721025cac1048a9b0efa15047e78aa28a8319f42a048cb8bea2acc67a842f0662171454b88cb0b3a3df2465cf65066210bc2fa85c5152e2acc67a88cb01ae3df61b083af11f22a8a465c8330662252c6518c9500fa01ec029892d119623b448e8153212e50d2465c8330662252c02a8cf511fe3554345c68b11953d9665185f50ab2325403e807b00a624b467a8833085e0cc41e2846506c2530468b80d70b3a054c4a588ef18a6425a6b3cd671a913d662fd8ca68c4b01dc0398624942b0d0c72c8a151ef50df600a82d71efa2e8216bc01501d20df438c82d69db3087c1a183791ae7) (ReplayFast.packedGroup 6 0x42455b867d08e61d94356842b2cd23de46cb442b84ca11cc0848ab70cfa1d94356969b153e2fa452b85cd1da61cfc3a185590f3a1ecc29c842b002e2a9c30486351a9a522c9fc410988e6291c56385cb148e2b1c1aa810892db11cc33e80a50142256c4ae8cf11396273a084c47312da2b0c37f86890cfa099405280a7153e43744878cb519e233d44ae89c914d25a743ef90e3154e10843a3878930ca216436c873d02124c8a523c67d148e0ee41e28aa313c22a7a523c96d15861bfc239867d014a028441089e5139632d44e7d0e315a209e24b6c88d158e1c0c1e58473014a0284410877d93ca32d413c86cf8462414a239c4730d9e2b1a239c3cb08e51b3e239867d0d9e2a7c1d889e115451b3e23983ab07862a8c1a78a9688e7015402b807b00fa01fc02984732e561b9405280a3014e1b3c563871515861df41aa8acb0e92469c06887df105e27244e389cf19e2328c45a8fe3108a12840fd842108d635ac551477d84ca1b3c56387151586015402b807b00fa01fc02984732e561b9433e90dd19e227243be8acb1146029405390e30fbe1e243a3873f1c42232e16a8e609147223cb56477d814a029c7cd46cf8efa279465a86ce904f396454b477d80aa015c03d807d00fe014c23990992e551b3e23986e504ca029405090dd04f208c43678c048ee72eec66d969c8d9f460c2afc67d09de1b8c2db96130b75142e54b84e78b8e2aaa239c4730e1e1c4456386e509ce2a7c1e28ac704ca029405085b70b7618ec9be8821276e2794118937889cf11cc3888ac7155619f43fa85c1155e37d407891e321a616dc55385f11596189c31c9265159d11ce36784df15561c3c38886e50cfa2b1c23983cf07720f1454b8aa31cb22a7a239cac3158e029405080a7208a27944e58cb512e61f7c7f185010e8e3f721e3d02925a50d4e60786fb17390abe33b8ebc850700141e28ed6844303ac2d641eba15208d4687855f09cd07165b580d10a1505d6155841c81d303a42fd85f9118903a64238843087a1d4c46240d182ea0714074871f01a105d60e280e904421c6492480e904421c640e2828303d605d45ce4283911e209a0f5c1c5174630bc5c2874901d208840e28b5b237e2c7c0f58bce844307140ba8b9d044220a40e28b6b16b603a41f2955484432e145ad8b8f0dd607143f88b6b111e0a0a0f8c6ad0d5e134c10b8221241e01e20e2c473111e2e8c0e282af172e38045ce80e9078e321458f81f117a20d4c5c241f181d20f1c41583db166a321458f8473111e2e8c1578b9703e227cc49991c303f63fc41578040878f0abc1e380e888e70abc0748825078f1c7c02042afa28203a20f8ce85170a2e5c89c81912f660aba0e2c1c5170a0f1c0f88b96878f03a4302836518a22e5a1b2c2170442620a0e2d58d0c0a1a24ab1417581d21c84068d249105502f63bf8773297d00163c0806b017a2e840028cf5085e0cc47a4836101a22c1c7d495ed00520bcc2a08ca3106632548818846800b01ac3c080bd17420d5c13281752a8200120d3caed0b8e2d6a0bac06b017a1e045d08cf5194620cc2178357108e550482740bd99463254419842f108e14d406882cb00520bcc2a0892d06621194a608d1703b605d446289b7034e252c2e980bc834f0b2c8dd40bd81a2328c64a82cb106610bc42385350a8200a44628921115223bc4968331205a02f40a98083034e3df2002c833066215040688029194610bc4238c950a6a269c4a582cb118a24844968cf506c2167481281c50ba6001481641c581a2328c64a82cb106610bc4238535005215040e2949e81a333d4198842f06ca009c1798541194620cc64a88470a6a05fc0688689210a33d46aa8ca30f020cc4496904300d611945d042c182320332068ccf5066210bc1b28ca31066211c0bf80271c5603442ce80b7058204bc07142c1994620cc2178847192a14d40358541125a0cc446b88dd11d222a44b882c120862e141fe84750ba6054a068ccf5066210bc1b28ca31066211c0bf8c950a6a009c71587810a82252c23983c701a22a2c5c08a432b3911ce41983311296328c64a808119ea10bc1b2884702fe14d43be80271c560bcc03587810a8224b41ab88cb170229ec5c2908529b20b048218f41313a0ff45bd80b30ce619c445188a711de237449084731fb6038a465cca3106610bc423817f192a14d40138541125a0cc44b8896d1152231447788dd124229b481685f511951df61798cf50f0235545cc42f38a8224b467a8ca3106610bc1988c95108e42cc29a8acd0b2a1df42fd82f31c560d9401388a9118a2374490812f14d90bce3be892d194610bc03587c9106642cc4238c950a6a15042fd8029118a248417985d312022b342f88cf50662252c345826508563d247db477d959a16546518833085e211c64a85352166150467a877d148e00a462f83c5209e409262fc77d148e328c64a8749106610bc42390b3125a31b2628c6772dc11df61f8835719461e0403587c9192a1d1c3a48833085e211c2f88acd0b2a33d41988b75170251cc6b1877d20192b3665185410f02317c524806b0f922d9c8de891911d220cc9168ba1159a10bc4238c95125a33d4198842b18a20d942ce80d71196252c23983f898bf2b34651806b0f9232543a48833216610bc423892d148e317c5b5842b18db31440ba943505e6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac2273c5c1155d126613a8aa3014e504466d95f888574c5c90043c382b201e21bcd35301de4d6a13ac50b014e028454d811311f22acc0e78f8f0c4e18e431b8acf002e20d4b5e845d1ee657e211ac24d21d2513a098c5f10a922f94509410981e2350410f9352814f0e9c0508a9b079a0ed41e08a971546138c54f40a182622b1c1e5807b00fa015403f805300ae04247cb8131158e1bdc05280a1014609d411a8acb104227944f38cb5116a09e4118823b1546029c3c48abf2d3a128423984210852117454f8aa70686377c79583a521461a0c6fa40a780f601f402a807f00a6015c0848f97014a02840988ac70dee029c13a8235159620844f28cb504f208ec551882f1ba2189c7c78a970262139c5634275814e01ec03e805500fe014c02b81091f2e04c456386f704ca2b0c3c590e31392338c9754235846a1ddc54f423580f601f402a807f00a6015c0848f9702622b1c37b826506ae08d44f28cb51fc643741bc81fb154604c456384e7152e1dbc084811327c6493c359423582622b1c03d807d00aa01fc0298057021240147cb40a782622b1c03d807d00aa01fc029805702123e5c37b80a707962082053c131158e0f2c4f388b5014e2b0c56780a50146128422e92f8814f2b3c03d807d00aa01fc029805702123e5c0988ac70dee029405383c3159608d454f83c5085609d41418bbf156e08c411d8aa7157e279433b8aa309020d2c4e587dd0fbe0e943c487470e7e1cf495682b10ada17ca11ac35702622b1c1e18acb00f601f402a807f00a6015c0848f970dee029405080a3014e0f2c5df89cf13ca279c4e58cb5116a389413c969d09421d2411a823b0852084423d894f11f50f0e567807b00fa015403f805300ae04247cb8131158e1bdc05388850786603cb9583cb015e1dcc4f284211396389c42a43c3953e20ec0988ac7079601ec03e805500fe014c02b81091f2e1bdc05280a3014e4c044f289e7139e272c65a88b5041238941bc969d0942108c3ad847b12a626e2098cf6502622b2c4468ac3021201ec03e805500fe014c02b8f970de61e2c1e190e3156e271463d8e0531f22a9a1e1c07b00fa015403f805300ae04247cb813115962234561878b0de6438c4e28c7b139236b467882650d1219ac686898904622a8c1e18a9f077a43721e1cf1310162a9c22e883710c904c61e18a9f02622b0c03d807d00aa01fc029805702123e5c37980a50142126467891a7159e20bc3c590e3138a31ec04a8865152e117423583c915465afc13c449982622b0c03d807d00aa01fc029805702123e5c37980a5014e27243ee878b1ec90f0e098809500f601f402a807f00a6015c0848f9702622b0c555842b156e0d5c1328a970786170c55791a701822b3c21c84d10f162afc6f186a7154d11ce21c969c885701ec03e805500fe014c02b81091f2e1bcc05280a704121d24667911b0fbd0de603d807d00aa01fc029805702123e5c05280a107565f7a098c13107920ec454b8f45154509c60f38e58826310ac54f810904ca04c4b4e95f9084210a422e8aa704e22a8c2358c21159d09c61a28d6b1016079c12e809b060a36fa098c42b153e01ec03e805500fe014c02b81091f2e0294050895b19e204c437286ed156e0de462e81fb154608ec138437980f601f402a807f00a6015c6e5413199e2239c54f807b00fa015403f805300ae04247cb80a50142028c7f1827903f608c411d8aa306860f5c62c837901fa033c0988826885701ec03e805500fe014c02b81091f2e09941ab83bd08725a744ad8cf108565cac37690dc88572afc21c83bd2d3a256c678807b00fa015403f805300ae04247cb8a2f03f63f8c37c8aaa821301fc03e807b00ae014c02a81092e5908ae2778c9a821311cc33e822b158e0f2c0848ab708562b0c3ae8fbd03f6273c3868aaa88570294053870908562a440fd89e50d5e272c73d410984562b1c0848acb014a029c057870313ca272c24c8f9b15851266052822b158e0f2c050870308e61df4057425b90621562115c47318ae2b0c2e5825b0456315c56191a7159e0424565867d12da5a74afc8421085211742358aa71d22476c7054275814a02841e290cc845708ac5618a9f02122b2c05280a308720ef4251896d04b71c2c555422b8456096c7dd8ab684b7126454f84730cfa0994829845703de096c0848acb08e6414c1188275121e15045468aa68dbf0f1484c44998f3a2a7c0848acb08e619f403f807d00f6015c029805513f65cac3ed86df09321b3c13a449988420294051890f196a15044ae8aa71cfa11741de84988fb7015402b807b00fa01fc029847313f65cac0848acb1b3e414c61b84b30462534413a8aa7000a243a36fc05500ae01ec03e807f00a611cc4fd972b0f3a2a7c0848acb0cfa1b7c1188275121e1504553841d186e1cfc762815d02c109d610480a5014209d43828aaa8dbf11cc829422b953e19f4132807f00fa01ec02b805300aa295c36f972b045608bc0f382e10fb6324456147db82122b2c239867d014a029c3a486ff0db61e243ed911f13911b7e1328a5703f604245658a9f08e619f405280a1014610e41de89fb1586291c2518ac712b6256467889330f0209c48e1835f154e08c4551832d0db6498436f8dbf1cce46ba4fdc75d13f5291e1e2842b8e1210ac54849cf904210ae6378fe28213) (ReplayFast.packedGroup 6 0x2a4c03583a714c6622449d87810692207468194d106a21f6c1e3406b807a420453f403d871e01ac5ff838f00d61adc01d803d035619a43358a8314f6064428086c70f12172c549878b19fe2a1a2e5c87910ee504cc4541ab807600dcaf089b30356140453d87730b961dccaf089b312820e3c47c83a707b6622247cc38f00d620a23b9c38f00d6298c558838f14c657844d9806b14be1dcc67d8a668ee701ac1c7891114b625040d5803b006e00e41db838b071a0cdc1a48d8d08d62a1c6108a928a0314044d9464b8b86296a280c1ab071e01ac01d8037104a20a438d871f074e2a1c6c68a5e89135fa4c45438f8912296c5458501152601ac1c783b52756299a1c7c48914b62a2c1c78501152601ac31c93ab0ada299c535845f0c951226545850115260e3c97c8a8b00d61404549838f023e11743b98a670912121cc4580170b06616a3b9ca8b00d61404549838f079a18e42b68a6b0c97192c5478e451505192e01c803b071a36f44ad893b194632dc21485f1232a1272200c64b08010e3e2808a93150e1bbc1c7877314b620061e68bbe871f01ac01d8039007a27944ee8c1917b61b143638a83102a1e24c64887914ce11741c74773950e1bbc2808a9300d64eac53383b5177e00ec01c896c8a031dcc5338501150e0ed44e245018ee6299c2808a5b0776253c52345018ee6299c280894f12a601ac01d8037007a32d460c8d0f0d8e2a0c53d87890eba201c40083130e3a297c1dc82788a031dcc533803b006e00f42bc8a6f0dea29b465a8973183223e42808d0f0d8a170425d8a8314f619a4539875d17664b3c3598a632c4207ec1d7827714bd29b6533895393ca504247cc6f5006e00f44b985010b8212ec2d58a7291cf0f646344773945e1adc53786f50b8229cc47c8f8f178229dc0e78637199a20d400b84d90ee62ecc2d58eed14c617c430c8169151e329c2178a830faa29aa3b9c113002e1dcc6d4939a8ee7340472c87728efb171c53742758236513a035c06b14c61df4545803b007a09d44738e5a84eb01ac531877d1516239c0358a6314f629b4533834312a61df454582751042279460c8eab2bc109d60358a6306861df454586e50dee297c11183d309c6471ca349207049a09d2536c77d1516253c3be8a8b148f00ec01c882112db27944ee8c1917b64b9caf049538efa2a2c0358a63007600e401e896d12a627944ee8c1917b6291c533838b102a253c3624a478efa2a2c01e803b1cb629ec4a989e5183201ac5318a4714be1bdcaf0866913c1291e1a182231a8228be53789cf8b8e296a4b6ca8b11cf0e9c1e683cb076a296c52f84e314cd01ae3be8a8b11ce2a4c03586ef11162a1a035c8e715261df454586b7007600f41e08e5b104229ec4ef89e513ba30645ed95e10d8e622433487891506207467a834b26da29ac03584231f622f0c60b48e78efa2a2c1e088e7139e2a1c448896d1505273e3be8a8b138b00ec01e86ef0f1641245df496d807a00ec3be8a8b0782396c53d8677151e254c4ef8005109a29aa4a9c77d151620844a7c6f514dd239e01e803b0efa2a2c1e08e5b14f6299cc44893b128233d44f3941126022a0c3728a870cee1d7444886af151e07ec8e1477d8efa29ec8d38a9311262a1c27c888f151d1ff65fb82b32c311df641387fd0efa298c52f83bd11ce404c54348e7807600dc01e878b0de61b1c6168d8c8ffb1df452f803b007a1ff4547888d11023c4c5438a9314d61e2c3798df11c091ff63fe8827a34e2a4a3fec77d14be00ec01b803d105e224c543878b0de61b1c4d98c190356280c6c6886507920ec422e8a5b1b52299a3bec6b70e3e1df45318d4307c2617433b8a828efb268c547877d15261adc3ed8a730fe229dc2fa89a3151e20bc01c8e092dae299a3edc9a3151e20bc38f803910565b5c1d38a6731120cbc704893b087217c467a8e188efb1c7cb3c47738782298a358c88f1bb9172e9f48a5e89cf19ec33c8d0689330ce4b77447383623ba441c8b7684b7203441886c116dd029615982ab02be055428980788147025c04c8dbf315102865b9888d16e901fe9588d1280fb01ec5e88f8080f71ff471440578d6212b461e4055b1164efa029c07b00fa015403f805300ae029456380a11536028c24c83e107ca0f6c54f8a971546096c5659829155e03747e78aa719725cb212dc0a115360294563849907c22a7c1ed8aa3065e0f9454b83a7087211cc4ad89591266328c1b08d47019e2abc2d685f1108e457c12d449989ce0294563807b00fa015403f805300ae12647cb80a11536469c4478893159e2b2c5618ead09f25caa273c0a510522b1a24cc49909ce2b2c41780a1153602945638719231632145518a9f065e583c6f384732af2194c55f44e781422a6c0528ac70e32385a24ccacf014a469c5634275a1d216e2052caab014a171c54b40a589322aac273827515460294235845f159e2a9c053c639223a4efa052c2751546029c0508a9b014a028c250895b12ae36f463d85cb01fa4b741c48a9f065a04222e5cc970b72172c5674499955601fc03e807b00ae014c02a8f970dea126455585c7152e09d4551845d00fe01f403d805700a601542358acf0c72325c43f81111b365cb23b7c86710d6204475d45cb8c4e18bc4338835156515b64458559a176391c3d5922e8a83250c2d8450b9286)) (q (ReplayFast.packedGroup 6 0x37f62778f6693d303c41ef822313d137c69018ba6990b134c6424de98f125f4a6f1c08912560c826eec5b926ae3b8a6e5caef161a1c2c58c40f585ba03d26dcc0732fca0b6461f4db381e20f5453c4c9d8e3a0f4c64e4d81890e5ae26b5c249281d358e549849c9aa3171c5d98aea9a9b03cc4a1963f00f1351663886b29a871bdc57a4d1398c61e9c93680168f0b1e1458f4cfd838213ca66dc6850e8532565888e8f1675324633c867b2e3d32163b886b49903472474e4c6f830228ba636d5692e9d177e2ef8163012e5144bcd98528bbf177cb9c851d0d06419c98282ab29ae0b8c8ac4c69826a16ba62fd30b1bb131660408842864b058c04b912b0832184c192845a98a32e845c293e7171d177e0b18c510bbe5344735912a98a33164a6881c30382565c628906698b3534404c925d0386565c0b18d8098a3058c20c912b0a2a1fec1928078987b3c343539022985b134435393dc8f1f1e3cb684c0f85663f32606c64b11a130067ca893a97ff227c4664bed9812225a5f5cea716c12fa66008348939b31345ed89cc97cb0ea41638dbd15052f3644c8952979726b460c8ca3140648c43ff89af9192254a413cf8110ed12664138b7a81d3280440a89ae806f00dc24c405380a603a25e4c0531795269e02989a6974f014c8424889806e014c4444ad180a64fd2567c03700a64672527c053006e293a566c03700a6521a565c053006e2e9a563c053006e5ad2561c053006e2fb255fc053006e37a255dc03700a6408255bc053006e3b22559c03700a639c2212c05308490b0e01b8053058502b602980ac9563014c7ae4aaf80a600dc8044aab806e014cc054aa7806e014cc4a4aa580a600dc7c54aa380a600dc5524a9f80a600dcc374a9b806e014c8a14a99806e014cc334a97806e014c84a4315806e014c18a4a93806e014cbfe4a8f80a654a2545c05323792a1e0298f98950700dc02996ba94ff00dc029916494f700dc029967a851b00dc1464a2380a600dc511462d80a600dc3164a77806e014c640402f80a600ba539c053006e3512537c03700a63d7a163c053006e0b1a521c037148529b602992e494d7014c01b91009417014c01b8a0a8887014c2214a67806e3e72531c0372301297e01b8e8a81b300dc02980d89357014c4d5458b806e162a52dc0371f3d267601b899c948f014c01b8f62945f014c81249cf806e014c7a748a7806e229a006c0370019226e01b889a938b00dc0298f76913f00dc44f4899806e22624d9c03700a62f22466c03700a62332464c053006e2322455c03700a622aa461c03700a6230a044c03700a60222454c0531151231602988c480cb014c03248c180a623024b6c05317d5254e0298d50912f00dc44b494f80a62f3247ccaef0f025a9243cc053006e2c345ac8a2d15ea639c591487780a600dc5898b292aba28e457d98e51705209e58a8afd15762e323edd5a71f262bea363c6c717011df6403938506511b1e5c5866b0d8e2e2a3b9c5ab26e6135a363cb45160659cc598464baa422d122e5d209171d15a65d08b4517162e04598866b1e95149e63d8bdb1e7a4712280c1ed1d5d0f8637b8b88857f33742dd427780a600dc496833717a63c1c2388f6b22d611e42b08f4f011202e449082be80d72dcc2fa8b64807b20bcc2a403b80a600dc2fa8589105e1d2429340398c6e55da01bc03d04ee299c0358a8b006e25044f394110e1a29ba01bc037150e01ac545827714ce0ed401d803924562ad42358a6b0ada2a4a01bc06b151600f413b8a67076a2a44637803d00d62a2c13b8a67076a00ec01b87091b1906ae2249200807b297c0358a8b145e01ac545827714ce0ed40d5803b007200f453183e1151e04248f1832d068a17c41c5953f14d50f8601e8a63278606aa01ec06b151609dc53383b5035600f453f98891b7a250450089e707c22a1c38b8501152650443738a6f1d6a1c042dc8a7b0c4e18bcb0f92c71a6914061f08a87007a29fc280824f00a9140601e8a7f0e2e414c54143e180d62a2c13b8a67076a62244a089e728221c1c537427784ee2a4c01e8a7f0c7255dc8fb8a8284ef01ac54583e114be0f2c51781cf14be00f453f8bc10a4209dc08984ef1fca005c33a936d1cb20e945318c0d08fa1c3c0838a6a84ef06ac0358a8b007600dc53d90990e06279465a90e704ee298c0fd931287c301ac5458a6f07c22f044e743e1807a29fc1f0850114b60f64758450180d61df454543e180d62a2c5378113139d0f1e31d87a6835729cc03581ab15150d3e31c85b900aa56bc3dd824f2f2506ae2e08a6e80d729bc1a78a5b078e00f453f81ab00d633f402043c78b8629ca1a7c03d14fe06ac537806b14f600ec01b8039069e24445338a63065e15a452f83ab0e0a082454c41ab80d629ec8d38893111e2a4c5438a8f0e9220bc0d58a5f301a298c195809514de192c53941ab807a29fc01c918b237e299c6fc8a6280d700f453f86750e2201ac0e7977120ca30347f2936d0db60e949be8a8280d700f453f871100d6385c547406b835629dc533806b074e0f1c53198891276328c67a88311a921a344c185f11f6a29ca1e3c82700d60f8452f803d14fe1f8454383a7007600dc01c846b071a24fc65a8d8d0e1629ba0d5c06b007a29fc388867503560f841c7c939103906ae01e8a7f0e2219d470b8a8f002a) (ReplayFast.packedGroup 6 0x4b1a1aac6850ff90ca62108429030e0d22098d1a7014304c41a480d107ca2be404f8b6d103e28d419480a116ee63541aa8b1104120cc41de8ab686ab0f941948b73169a224c098834915f2027c5b6891118ae2dbc335835516ba4ca45938c1b0ff2137c30b861486ab0ca45b98893122225d2194c3290efa2b7c1aa81310692294c06883e515f2027c5b698d507922dc4451858c8efb1f2409880d107ca4d9497643298f9204c406883e525da33fc194458d96ee10a44cf4355884204c41a483e515f2027c5b6881f0b1a2c9c3be80a1229e256c5b8893306aa29a4588477d87ca2be42c68b27076204c41a4833701a263542108a53013e2db45bb899f16e6315c5b78b4d0cd6302460d8dbd09be280468e85b68b1b1084098858d02620344c6a834907ca2be404f8b6d103e028444798b9063e2b7c1e4849b12b624cc5348b1131962dc22c6c45501a22ddc09898d514a60f9457c809f16da4ca45b9899f07920ca66b68ade8263294c06883e515f2027c5b68ab316ee2dc40988b11065228ccc068b73112632c442f87470b1a11fc23e87a1002e160cb55877c8b1b294c5598b77013e2db4068813116220f9457c980d16e632c442f8747112628cc1a583291dba2dc46608d7b1b6a01e4155912b30f233e466e87a30b1936d65598b7701a22dc41f28af9013e2db45298131162260345b988931962217c3a38329146633046bd87530eaa2d341048a3502de06243fd87d504ba5b641ee8adf01b227cc8af85c3145d33061a582db2ebe116c0c487d4865303445598b7702622c4451983291962224c1f28af9013e2db40988b1104122dc45598b7714a628d41de8439169a217c3a38cc108ba11fc23e87a1002e160c40383130936256c7b080d915bd33061a588931d22105c20c82ab05625e3c6bd825d074a06e43d08cc1002d35ee38a879d10050ca60988b1115662ddc52983e515f2027c5b6980d16e504c65b8809f07ca35ec1f1818701a235ec1eb8b27013e0f945b88fd107c60e9c5598b7716da294c57c8421088a111c8e4899f16e6224c62b8ec50b0a2dbc0db80ab026214ec3c4832905621d024cfc749063e267a6bdc09f16e22db45598b7701a220a44498b7309f2613c5b74d6d9222353e449809499630f9457c809f16da1bb462b8b6e956732e45b84a5381a209cc9638cb91e7528ce04f8b6d07ca2be451a8b271fa22afa4d1c7911365202e70994d28fc3389488d8fb88c9b572c52943e58c9a0f945ae464d813e2db43268adf1c66583c5fc8b6f0e422dcc8d3888f19620342326c09f16da469c068864d1126223c5b98b77258e1d2427c8b6f237e462c5888b271fa210e46fc8c4102025a14567464d813e2094390804087cb2acc56f8d4f15662b7cb918b73234e03441f2809f16da2ddc27c8ed116dd0ece966886481d312cc7a5409f813e469c068409f946a217432692c716ee0ecc57c809f01d22dcc38d880b13461f845888a3320fe2c9a519d1a51576219411887892535268e0748b730e36027c1d98af90c9a2ddc5b78d6d10562c441ee89a2901741fc7e840e98f92025404fc3b315f219345bb885d258e027c51a8adf0792224c5b9831f14662dbc379878b1af65a14432886301d232d4678895d13924464bba87dd21161d3c4b68a5e81d32b7c1d98af9013e21745198b4d008e224c5b98b6f0f1619349638d7b10ca11747028349079203a43798b77242e36340fd823110165b645888823141a4d845b84d7b813e19341d98af915be0f244498b7314662dbc3c586f3063e2ddc51a8a011406281c6788dad139622d485497750fba422c88c874f12a623144808d7b1b6a468423688c90af62d326bdc09f11262dcc3448211242e2d32074cb6f0f162be43798b271fa208ec92c80e910c928ce56f8a3319ff2d74559c5c3169928ce3888675013e224c1d9864d16ee21748408a330d5e492c0fd83e7109a40ea519d0810e2219d41d9874714660f9c5b897b3289128ce84083b315f2027c4498b730c9a2ddc1eb8b111dca27e445a907d059e0d224d1ca35164e3f4411d8aba876735a41d998d892eb381c5a643b3adae35a4027864d16ee217496383b3162246fcb6243b395be2c9c1d98fd1146a0cbc80e8ab28c9b223c04f4297809e0a5a04fd1a701a233fc4ba8b6f0c9a268c04f464d9eba469c0688b77258e25d45b78cff0c9a2b7c1d9846b0f1621945008dbd1b5a28cc57c8d7b2e2a2c42326c64d12ea2dba326d6af15f2469c0688cff08d628d411d809f16ee2aec4888b10813f1adc57c83b106fe207c050888d1e923d3c32683491e26027a67fcb271d12469c0688cff19f64bb45d48b709ebb33fc5b94f4f866e11c492c4f4b89d6552a7a4cb7504e6469cc0a8f3b01a13d164108f3d8e0e2d32769c5c116993b2631c887e9d7b233448382409d7706dc0ea921511293ac656389529857217407e8c2b0c4e59da757d66d0496093c8748091002d3a9e6628b0c9d2f4e545754e8b87ae08948e483749ae73c0c6b94e479c8e5b5c742867909a227840604e85a6da04648e94e7bb02e40aa73bc42920b539c61f186329a4334842484e479c8e134495b4e47a56e41b47fe4e4581e2398c4288e189c4f19dca244e21842a52ba443c343110d38661ef93c09baf375c3fa4e01a9463a5a53ec4d129a11bfe70086ff14f9380658086ed1711))) (q (q (ReplayFast.packedGroup 6 0x17d40988d0317aa0d2408386c8872f469c0688125010231b213ec8931b89064641d8595234e30bc0688397026217d447c901304fa5d2c13e88f9202602546578de70e3e0e5c09885f5107616548d38c2f01a219dc0c88c010d5e0d247f3925f1fd207ec68a8ca31fd62c2213ec83b2026469c47c8595195e3ab46c1871f012a0e5c0988c2f01a219d4bb8906504fa1e2436b898b0a024a0c64f498b8bea537c4c58da315ad262e4f68c7b131532be809809511f232bc1f39080995f469c06888f9202602545f48c0122c1303e3a78b909803404c8d386770322534c0748c9a91f323e438f871b072e04c404a864918021c6c28b868d13f222d44fa89cb13e624cc21c871f0e361b942fa883b0b2a469c61780d1181e0d2c6938d71245232bc70f831f141a11b423787dd09461d3c5a98ae50af6072cb964caf9b462b4a607d1a701a20d2493e907d15a5300647c871b012a18fa47cc397026217d48d380d118aa20acb6b83a711f22bbc58c831f162e19dc42683491fce274423291d491f331548d396d720fe034408383490696349c8b043978b2a1fc4388839720fe300468183490cea0f6c8d380d10c5e16dc62a805721920a7c0838bf303f63a9c47c43978b2a1fc46008d0306921c448d380d118aa02540838396980316543f8871118aa300213ec6750e224ed47b4827d00ad30062ca8d0306920f6c41d91a7185e034414f8c0113fe5b5cc104c018b2a0b5c58b4a69865e11acb3549d584be0984c7a830d1e5526a60678dce927f00ac01385a6923b0cbc57848b1a11a622a456c4f1073616fa434c34b1a4e2c5a1edc7f10cea0f6a358c0b302e605421f9c15311d626ca1eec9ff1946211c50083f107e626fc83d949c87b7340c3df8868814328ac8aa4093836a0f7404988b10141059e86d853f13a9028644780a1161a632c5a940a187ba02847618ad48143223cc6583dd31b9024e0b381b501260d248d380d1111a596c70b409382ce06d41ee88ad11620f7498a8349234e034444683db053e024c05086b11c6a0cc441b8e051402636c46a46b1a34e0344c428e1687b70d248d380d108460cc41ab846507ba223c70b8829074e1ac448e83db254a597457b491d95ba108c1ab8465164a0f9c62087191d323812358c88f10520e9c1ee8e17234e0344211833108ca20dc48e90691a8e0f6c38c8ad70d622b8c7f595730cd63d4a48ec88f10520e9c1ee91a701a20cc4232883719ea25647f5907d1b160f6c71d8ad6915b06d41ee888d23ba2d5445885c316c9059e0da8cb916a622b465c816716c522b60da83dd197263021eec88d01290f4644f891c876f057c20c41b5876e06d404a422d8ffe621c4d941b5836a38f41db41b587a208b40da834b076e22b47b041b5845a0edc1ee83d1007e044c7bd8bc11f1e0e840da926a8cb709246074271995e0732116c3b7045a315c04a422d876e2ccc116827116d260fc5c18b8d07a22c1496a8d6d16390f4632d83b784e25d8a11bc793046e3702138cc0118aa1c841168271135230046c2889310522ccc58283b707a20cdc5a388bd17290ede4d48b331b0a2e3411d827115d60edc5ac87f9045a2e0c33591a71746458c30b893f0c2a306426f92b2935330044498011160a08b45c18d852652524458e8271171a030425d9373205e47b44d48c8f14d221345a34dbb8a36005a6dbca430d29361662b8c00995f230c47b4c01845a0102350cf8f1782189c26f8db710c509c6138865b97f21c8404a43ab8d422072138c3ab1ec209c4456834b0cb522b68d3889328d9196e1d583dd1f1e2f0408996f71ef5115e0e18d0084e30eac1ee822d068603c4989827114e10eae1d5936507a32c145998b8d0476469c5d1822d17062c745d58d8516b10eae5999365163a0cbc58283ab07a21c545cd822d170652448d38ba3172a51ac33e94d308ae243cb9082310abd115e38a8cf506c6033c2d78ee70d9a157a1e8cb33160a08b45c191a71056309c1d383e3163a52445ac8705045a2e0c1e88b8d065e469c5d184571fd609cc329941688af08b45c18cf51b7629a433490f5168d0f461978c01181108b6809822d16d22d6404a9760845b469c04a822d0e221c7c1e887f91f422e5430d869d1e010f461168711012a41b4723422d8cb641b432d80952d0620ac1d391a71666309c12a85b90b6e03f408e84df013206cc1e88d3d0cbe4b3cba2977f045a16a48df893925e90956412882b009e194431b863b0ff2005c22b82ff04aa424c1f3934b195d196eb418825115a19442d690070cb522b6b41882b0b7222b41ed83d727160462456c5b709be16e407e968310560e9c8d38ba31666309c1e897712506540c064936f21de16b49a98457258e186c4568a011b7a356458e92f5249522b64328b950f125d6a1e8d1a717462e6c5ac8b8d19a20f443788dc9115a2192703d5030b7136d6b1b91d29af70c14bf04d6783ce097268ec4811e5533fe00f84ed279533e633c8df49983151429c85e6868f0d1c90e4cb1923626ca645c18919b9306e361922925152f3606b80df17992ace90893af13e6175446a48a7914e3ce2519cf511e762d22275c4eb1d0525d60679310903f0f1440f4185827e061406648a3918a24aa40fc7030412322a3fec43906ce44541af80cf0d2a204425d8d668efb04c47698b748b1b2b1c25043e5a4ae) (ReplayFast.packedGroup 6 0x5b5c59242d9807620bc1ab883b08d621945fc971681b3469c01d883b2d96450401d91a716be1fc45ae811d0bf217ec0688b61087228c4417835715ee4a9448983bd047258045a588a912a6237412f8a011266036476a425f8ffe42244644229877a19ac4f989ed134a24cc6d68c7b1a4a0d7c03787ff154904768d380d100762d843f88b5d087228c441783571076457c4f989ed134a36b463d87ff2112047434496cb11262d2c375822900222bdc95283bd1a3e34945524229a34e03448af89f9116a27cc6de803b146220bc59296d315063824ad4846b07525c8c4599572823b00ec5af91a701a22d848098b650f1650f45b18349012a2ea460040d588d62c9201dc11d012a00ea069c6810cfe5c7cbec403b81a608a401d81310b2a340c33f867d007233cc31786468077035406982290cfa02048d380d10b2a00ec94c422981aa04744504191863a465a06ac1912d82034c33a86790cf603541eb8e8481ab034c33a822881a704740c8883b0b2a469c61780d104be025406981310fe2340c679862f237e0d242db95771262265427781252306035416c89f3140250dc5e9842123b204644f5935713b50b6604080fd0322469c0688595134a36f47ec81fb240e0e9c1eb94dc81ab02044988fd716fd034e08e809504be165416c803b93e627d44fc8987139622d498a811d0322469c06885890bea209c8df8931127e20ec2ca8c2f01aa2b6c5aa8af50e920c7c1e48e751c4a44643c987910076131c2bf897d12fe23244b6846f251100ee1e4831f0bea162449f85a723de034c096899d0942297c01d40d5823a0354c0c42d98bea064408e825f107616548d38c2f1bea4ef206ac4c50bea162408e8191107616548d38c2f01a21d2437e85c3253247bc50c93c713e627d44f691bf134a261c4e58c7b15a6169c78896850ffe5aa473a857d0aaa23244d9895301aa2672058c0b10711097e0c8825f04521c44b60838e8453047404a822884bf047404a819107ae420408e85170b2a1fc4098825f19464444708425f832216541eb811d2d8237cc0fd91a701a2243c4ff8ca10f1638147084229823a145c8d385950fe204c42fa883b03220474b608c2f01a20af46fb8349222210a4a1e89f90f1622d491c411da0260644449891118ae0ca467d93e10452047404c863b240a16da114c19118ae469c4498cfb0652206c2ca87f102622444726883b185e0344886822904be026c04b920525b259242db837b0d0e189c2108fdb13da31ec29388670562278a12fc893072e160c1c94229912633ec488910d18ae393412f882918aa206c3f891a706da2534114841d00e60b64312848d036e1f942c183110727481400b8c9b25050ca61c981911126393462b9667122233ec1ee85850b06005c0cd8329134a140431f886d1c6a390c5be463fa34e03442ca819118ae1fc4098889319f60f742c283930b06005c0cd83290a024a646518dbd10520e9c4888e4d107630bc1a48fe9299240e447c4501865236f40c88c570b2a1fc409885f511262444726883b010221b4a64850113fe328c2e187748a03469c7f4883b0b2a30bc0688cd330420d240c888931c9a315c41d8595234e30bc06885010f2e0bbc17a8afd1cee2caa280c3290322224c4888e4d18ae1f2445589c30f3236f48d385950fe204c42c4883b185e0d24a6497110cd6170c46a833715ad0ca60c88c57234e16543f881310bea224c4888e4d107630bc4f98fdb065231621eec3930322224c4888397872e18ec4048664872f005c31b985a8727025c04d819118ae224c4888cfb0726189c2db933b0b710e4e8d3819101a20e4c6fa965e872716543f881310bea16240c8883b234e30bc4ff89470bb237d41ee834885af1cfc93b8806821f07440878144832316540c88501262a18fc1cb81310bea16241c982d711260044280864d13e6261c4998d8b0412247490f8ada923b24fc41d8595234e30bc3828a4e8c9b04c42fa91a722be034231fc5010c7d0e5e1cb839385ae06448d380d10b2a1934498891d0726340c1a490c90c5e16dc2778ef1010204947eb439383221934498883b0b2a469c617898b16aa2d3c3a48392931704c42fa864d0a0206448d380d10b2a4c542e18ad515a661448ee491d8a020644450d1a701a2209e41d88268c9b140402782d70322469c068883b0c9a209ea76974c8a030b5c6a78f60872f165462b87f085af0b5c4498dc505ae224c2808191107616548d38c2f01a2315cb4387f12cce126441381310cd616242fa8439108e21e44f984c531550b5e28083970322025441d91a70b2a49fc61780d11bce24743f88d030cfa0d2492f8fe905ae24ec4ff898b070e2f4c450810693172ca456b874901ba60ca48ec83b0b2a469c61780d100fa328c53498de91f3170c56b4501961a140464148a18f1208c49554501812a469c0688b09161a06445898a21072e20ec2ca8c2f112614043c4827d18ae5a1c3f88b152c56599c57797050262635cb0082390f2a17d480f8bc506922f2c959906f09be16dc2dd8627250a56bc93d82b10d062282280c893234e03446c98191107616546178865140236b46e2889318ae5a1c58a962b2cce31d21cbcb17072e02541cb8191010220ec2ca91a7185e03444498c572d0e1fc471a8b532cce209c098885f123a233a1cbc191234e03442ca827d072e)) (q (ReplayFast.packedGroup 6 0x23dc4c08a8b12a61d4421d8e251d52128c2bf8aa308f6073411d83ce833f20ec3c687911ee2626c0cf849e8a030f2c54889e51396277c6518709107620c424c8e250ea2254c4b6849f11922b345308f713136067e31c93d081070f2c54889e7116a27745ed8c7b13ca272c4ef8ca3063e1c2424d928922ee1284420883f1b0e389429685550a0228c4bf9895312da26ec47a84f70106289c0cf838d04761e6a280c3cb152227944e5870913ce22d418f849b1082361c7128555107e277c65185f5146a1704bf944f787962a444f28cb513be328c18f8709039a126417c83ce898b25b4b1144998f9a155442288c90876254a1eec1cd09450f3e1e78fc487272b742fa8ade86c72b7c59d83bb08e20cdc8c28ace815332449e64065872609941ab930b00ca33d4bd5406584ca4c2c054874700ca2dec10483bd0be242641b189df171a33b41ee8b611122216c21091152b910f7642c8421222a0d9c4ba869486c70ef484c89df19ea33b410485f1147a10e43aa835f222a0d9c19983350d2a033c0bf8a9b097616cc5b041fd9f6a0d9a054c0650be22dec10483bd04ca0d5c054911713e60d8c49a8cf51816277c86b8f8503f90d8e10483bd06be4454408915d10be07f65c5888d171902a65bd842108722e344468b8b22ba02a471a406596f608241de8265147a2e2437f831f03fa0d8c296838f171620844ef89e513ce33b467a8cb5116a2f64b90827b098a0604032896b07ba45747dc88150cda13f432284c887bb09941de82090a5a20844ef8cf513ce22d46768bd913ca32d4b9084c515821d1c8558b8c86c72e2418f8b7b04ca1bfc10483bd0be20f741b1893519ea272c65a89df0fba38945dd8fe10e8e1d2429a874d17162e34429885923fe22042108b8f28ce1e44237817b1f2d0d8e1ee81fd17120c7c5bd82650dfe08241de85f109321f7c3f089c90976269434988150c8a0d8c84e8b60893308241de82650be21d1c3a485350e9a2e3424c89c919e25c8442c8421098b01b42624499863e08241de82650be21f7471287470a6a1d3424c8b8b1042279465a97211fc235f4262ca3d28ce0d9c0388177048a241c46044998e8e214c42c91ff1102108417d8b8f28ce0d9c3c8846f1a950f765c48b7b077a256c6718bbb07270e3c5c541fd871e0cbc1bf83bd06ae17c45c48265147a2e2c3848f3f13be27946768cf5139638dc0fe8b7b04122b0440f8dc7171a10841c98d611c490e4e0bf852d00ca254c4cc8603101e16946db41fd86ae2e245c5870906fe099479f89e7116a27944e589df19ea17c43448b8707ba4ecc6e3846b08ce11a40fd83930a5a07f21c9cb8f002a19dc18f87dd1c4a1e2455187470a9a3a7c39e41fd96f62e2c197835717121c241bf82651e7e277c67a8e3713ce22d44ee8c7b13ca272c4a383bd147a0f749d99467229e371ca52846708d205dc0fe88c5118222a44b68f97136e23bc2aa854f0d62361c3ad8a5f147a0e4c00a8b6f14ce20c42ee43dd884210e48288b8c87272e241bf8b8f1c7e11acbe29050871f0044049422981da324461f411d9b761d0204fcbb70d4d00468d380d106ae20ec04f822916f6004424c8b2b22822e243a48df918623fca008c229147a027c8d380d100d60d5c08e8f230082224c008882928f20e9c1b6c933058d0476035809f057a01ac04f811d04522dec8d380d1105e0d5c3548b8906963bf419488931ec221343b986170c364b3c8f68ec5055616bc82e841f083a11fc16d87a130f108a61c7889300d608a47b091a701a2027c1ab80c126e647b4878884d0b6e0d2431387812d6d08a61b6809f071e599c03588931052209408e91a701a20d5c13e8393026208a42f884f6845310e441783571076457c43c887713e6328c4d28a691a662bc410482288727224c412959127ae3b121c7c09f008201aa1b6c06b2282027c02043298c0a56348778cbb2a3d047604f806b023a0af68a08040823b2e1c8d380d1013e020477289f3134a2df469c8afe813f10e48d380d100d620bc809809f04ca35a4b6b8ead023a049638f8de50cee07c208ed87b2ad22b946208a94813f01ac8098439234e03444178357023a0ca40838349057a027c5d4812506da0e3c5208aff077a0c7c379819122b61d3c1c989ff1406281c6518947139622d4a6f87dd241a46842fd846f08da22a4460972d11de23dc314854f039a28044998dad2152299c2ee92fb02a10e4e3ff90892d0a218cb96862702de16b47c78ee30b710e3e08e91a701a2404c083834917522e421b6d1a701a2404c092810706920af404f8439105e17c4967915f1426376c15c89f313ea27b44fc846d0c4e33c44e58c7b116a097c5c88aff08720ef466b831f2eea128c3a78f8f12a6072c5724329823a404c8d380d117122bf416c834917522e1a16ccc992d1904760359013234e03440838349023a0af6302958d185a401c78680f8823b469c068806b2026041c1a48439105e04742f886170c364b3c8af95471946189c2db8a6925622cbcbac82bc823b0344083834924aa401ca68811d1a4e2cb208ec439065e11ac06c8029148a597450e40d99f6a2a62035d1a701a200ec51887f116c2047406c806b05b22c94a70831188d62aea16cc06b00760b648098b6485b300ec8d383570f92529c5d48b6280d700ec8d380d10e3e404c035878b05b2) (ReplayFast.packedGroup 6 0x204440a81dd067622dc3488a9b0ee714c4637472193ba2f6c4f289cb13be328c3a488451d5220448b884f715451bf60fd8a3502622dd437d8b2714da2cec1a284210efa2d7408483e8882b1bbc20a46f38d522b7c4f48af90c7e2cec1a28d2716e11aa60988b750b8e2d322f9c417083e113466e44bf86960c2418687d5082e322c1d243f58f121f241a586270aea218cc7e82e90f8a0c243ea93a507e7322c20b42e98aea09443d985f30749031e44294f324ae031c43d87bb3115054e1f883f313be00145bb815331aa117c5bc8b2729e62dc20a9c13116ea0fcc4ef8cf51aaa07ec0028b7707820cc4211836113ce22d44f28c19125a33b417483f1183a127424d8f6f15f21aa418b880d0fa212fc5b686772d361d9401986e50e262dbc5a68153150a0fd20a9c177033a02cc0a988ef11d6230c5668c72897f05dc211833102622dd451a82030df61bcc80d83f5033a02cc0a988ed11de23a444f88a9015a12fc34846f382622dd437d8a351242246446280ad0d22130c5a646a9884604c45ba83c107e6279c45a849d0662277c67a836102ee30746aa892d07ee55c4a3143f385d204c45ba83c11e890ba60988b750d522de41f88a3331aa09bc7028423078241ac66982f505d2127217ac4230662256c4ac8933125a0d841fb946305ea06a4059817307e50ba60988b750d522de41f898d5146609bc6698e0508460f0451382e912b2126c1778ace85d3108c1988cf5125a0d841fb9463025a0bd4549426f88460cc41e08a0113fe281c4998ce3125a22d46aa836110420fdca31849d183a126c137817705d206740598cde8d571bdc5b746a981162dca34ec88b275519965b786f51699193649283208913193444184888c9b31946118d8087270e4c77446478ce6227a271c13116ea2084a0883a707820f342718b268c8b00540988b75146a29b4593864513be20841d383c1079a138e58884e315bd191600a885d194600149708b1116e256dc2d4463f885220cc0988b75146a1c2418f83cb194e208401289df13ca279c2ca8ca3139622d485a82fb08f628ba2d4cb6d002a2e122d2c35104fd085e10b871324dd063603a818c8a9f0704aaf41f5903a21fc39f840d0e7e1cf4aff81f5011e134406485be8a17460c70544f3910a18648d643e394fa305a157c66b1a1e394c75e40998bf2153a010c021234e2cd2010c093013200842d2940701322cac157883b2a1a224c5918829074e2cb4594803d10ba095457886ed0cd6008456b8a2504fa58041f186831bea2c847f49265287a476465b8d9d0f2a27cc4fc81a3134a22d48cc831487c7026459582af10765434010889307c6189c85f85b687c7095404c8b2b055e20eca8680210b4a09f44498829165a499445e8348855f02648d38b350af22ccc01e85a5165609545788021055e1c6c597878b07c61a746fa8ef7304247647f4831f23ad0f8e157871b013216940108255234e2cd40608be909a21a9c59642af8042095441583e70b4a026401083e31cf640ac27987f923a2142c97a82af1659142e96785a487c720ac06085af06e2142a04cc5a501321c44195cc570081026662b863f0132008432283e3164a08ac31d832b193e5ecc8c18675249634f40d9944926b64bbc32f85a92e89191612a80211b4d18fe62b82550042024c01d8b250456010401c87110cea420400b83e712725ecc92594490d564bbcc2080ea8c4b5c0440e42558c4a315c12a80930076010459242558c4a024c01d8b25237e1c6462b80210cea013c0f8822b00723abc07a92cf26a6620c12a8ddc8c4b024c8d3914110765cfcb6080111611014601d8092804300843128b08804316949b285a51ce22ca4078802100a2208c37287211da22cbc595866b23c616bc2f88e4509762ccc01e91ee8c4b008402888230c4a3b441c7462580420144411862521020e3a312caf100422ca431f8b330c4a224c597405180a220aa31fc88f0041189601e980c804324445848e3315e22094049838f007a1c540108711301a2ca22d2cb2507c700ec2bc8b3280a30f8c62a80508aff401c2d685ab01ce03bc269867b295515e641d80928aa7134c564455195f20054583454f9062264c4f998708a4f247c5334517847e119c1c345018bfa25b212dc6b7159a26cc3eb855104b513de4f388b513ba2f6c2348c330939127e3be8b5c87cb04c479e8b74879f1f3c56681a189360684251409da4521b0c46081d901390e4e41d92c71e1e222c3cf83e4833f17145ae408387961bdc11d882117ba48aa012c3cb0e122a4418f89e513ba279c4e58cb518f622d401282fb08f6067c24d92890942020c2108841107e10e4214896d2876361c71288f512fe1e242aa857f09ee289c0e4989b07260f3c5878b3906860f54956910909020e74182988a879f17d459d82f78c724ab20cfc3cb063e2a444f388b508f61c244f289cb05f632d4012819f211644846c3896d108223d425181a1039a127c4bf8a5f0aa60bdc1e7857e893f0f2c18f8a9113ce22d44f289cb0e1211ec0cf8d871082128c0e3883d22423744c4d85790be2485223dc43d2619067e22e870907962a444f289cb05f60c7c65a8025033e11bc82c989a85f71d3cc494025804a00a413d419f85f611741e58a9113ce22d44f28cb51396277c651831f0e1214045ae819f0112230c45588c912a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc3de94650e260c0ca2d83e5283519663c4813116ea189c17486dd1402338c6d68b3b02a62c445b68659164e4dd41a183d316de1ba4b02465982622dd40a98b1128221ddc32c42e982622dd418687890c4e0ba45938fd1076a21ac5008ce3097e1b945b887a316ee31ac3be8b6d0f3a1bf23d1c6e50c4e1e240988b7510d6281c45a8a0119c624cc3d18b6f0f3a1964404c13116ea1adc1da8a350d1219d43e28b110fea0d1489847c588722aec1979482897f04c4a088b7485d304c45ba885d0f12189c1a587c5258a096c4318dd11402338c17484bf0cca09448f487a685d31e8c1748b6e8f47096c0988b75177e2dcc3d192368f8b0c34c0a8b70897f04c45ba87bd254e19621fac77726ea1ef2186c13116ea21bc3288b79061a28cc963981d07ea0ed41e583c1079a2c9c57c8b1115be0d2c9d843f590de0c34963889116e62de4c0e8a33102215d43c486270efa277c4ee8cf518f64b24593834b097e0fd43e2801715f219f40de81c11d8e331c3fd957b074a10844278b110d9a0d7c357820916d90c364378b790f12189c4318a0119c60c340988b7504b6208491b87a90cc90c363c4813116ea21bc5bc862710c628046719237061a0f94a088dd1164e0e9c1e683a302262b7a400c30f315d0f961f28b728fcb622c3db8b708fa7579c70647cd861e070c2ba801681ff3dac8c280ff129d0f0e0988b750e022d32052c2b10556029400b850f255e0f0a3becb730eeb04c47a28b748e433d145b946fd8dd22dba27ac13109ea2dd2300c5c715bd16863a9896c89eb1c345a6439b9aee0e6cc4b436396762f6c63d813116ea0d8c19b916a84b7096c3be849916b9138e6568220893f0dcc2d6449982622dd41e583b5079a2be45938adf0686042224ad0df11922a2a18ec66b00de2b0a12dcb1102620f045ba4201a46e3e3a043c56d16f100960988b75076a28d437d8749063a00940438bbb1816272c60c866b001608f419c89df13ba4c1c6238e931a1e328c5ed8201070e11a45668967092a463c24f853104b6165427a84c8892b10f424a896d0a561f7a12dc74902622dd437d831d13961f5c3c48e2515f2302c62381dd155219ac12d8b1103f64c1c27c8b790932277c4ee8ca317b64b8459d84e3164e0ed48cd838a89c70f4c9569241311512660988b750df62004a0885a115be2c9c5ae83431a810c760988b750df6279405784e315f10c5e8f18ade84b71d241e082031af1021e0988b750df61d24a0889df19da009462389e513963064a5982eb0cd627745ed8ca3076a0dfc51a877509320c5c71287df063a021c298918f10961254588820d0dfa0e2447d8adf02022322043c6fb0e9250444ef8ced188e27941758c191396328c1da8601107e13dc12d80872f8d18063a4918f109610f454743178eea04c45ba86fb0e9250444ef8ced004a311c4f289cb183252cc98382eb13ba2f6c65183b5146a14ac18b918f2276212c21e8a8f12da3024296c46913650c5e3a4813116ea1beca0889df19da0094983852b09321dd462389e505d619ac4f388b51832272c1da883f09ee096c47e8963010e306c24f87d30b2a11ec30040878df650444f289cb0e923064a5989dd17b6277c67a8ced076a27f45ec934902fe282a012c13116ea1beca0889e51396277c6518ced146a0ed43a4808724523f543ba8025101a1a4c34883170a562c449a4884b144605fc517402582622dd437d8749146a29b459d8b6f282227944e580870e423f541da88b70a5a009218bc13116ea1bec3a48a3514da2cec5b7941113ca272c04387d90e421dd418b8fd524521f344ee8bdb13be33b41da883b0d261a4429580251e1e4b1c3d788088e4304c45ba941113ba2f6c4ef8ced076a19bc55483390fc21a4c8b1845d04062de45888b71068a19f43d787e4810f2dbc0988b750df650444ef8ced146a29b459d874916e219f404381d70cde1a4c1018b11068a382a043c13116ea1beca0889e513961d2439085550fbe0c7451a8a6d0f222de45b880870f121f345b789dd17b6277c6518ced16760ed43ba8499101a1a4c348880916224d244258a2302fe14c451748098cfa0d5c1a2820d11f6240c121838708ba1f9643f8e7d0562622a24cca3502622dd437d8a6d2822277c6518ced16760ed43a48bcf116e2c441a280251d5614c2012ca3502622dd437d8a6d167650444ef8ca30e922f3c5888345108a10ec21083b5116e06044f289cb13ba2f6c3ba917119da0dfc4b68905004a311c3e68243070e125423487d909321f7a3e6c13116ea1beca0889e513961d2473a8e250aaa1c823bac13116ea1beca0889df194633b41da87491022205445b88450d2606043ba472182622dd437d941113ba2f6c63d89e51396277c6768a3514da2cec1da837f0e921c8421c843d08762c441a287cd105e5a147e887e10fca20543ba86928fcb20bc1da838708f22a9c0a1c14311991f865548339070d1f3637d941113ce22d44ee8bdb13ca272c4ef8ced076a1d243e688b7102245c43cd8aa3138630cc234890b09420e1c18f87808f9b1bec1da94110e4210ec21e8439084227745ed89e51396277c676837f0e921f3440a83390d2614c4012ca8f03f609941f480248f9b1d248b8879b154626f44e1846912da242c1c382fb0f032aa4121477582622dd45dd89df19da0b243a486fb146a) (ReplayFast.packedGroup 6 0x11cc1568393068a2dcc383882113ca32d41e391390c36111c079831706f50f1e33b8b5d078e185c967861b2f1a13443e943c78cee0d145ae83c7062e1acc1bd84d309a203cc3e94317969a2d740fd822315f2485c18b43c7a392134c35983730b61096e0988b750782096a0b8c171164e003c3548f8f15bd0f0e55586c486c70c7c7dc82091c1e37320b8c13116ea2d7451a83b508d60d8c1e18b6d177600944ef89dd13ce2ddc478892d18f62f6c45a8b71078e2c441fa8bd727a62fbcafa842116763cec292849d093639cc19b8cd308f205c453f43f5878e2c441b183c316da00945bb985f16b90f1e0988b7508d60d8c1da83c316da2eec4ee8c7b16e22d740128b7717b6277c67a8ced11e21f240078a3502a62f646ac8b3b01fa0f1c9e984150b5a16f45b784f126ad0f1e4ee8bdb1ab20cbc4f388b513be33d42109317093a0d8427b8525024205dc26243c3969a04c45ba83630e0e11ac1da8b5d146a0f0c5888153065e208459d89df19c633d454f8b7711e22dc433b876520a2108498b835f09a630521e1cb4d02622dd41b1870708d60ed41bf8b5d146a0f0c536882f10422cec63f83c713ca27745b78421196a31ec770878916e23cbc33a8345169a04c45ba870716ba523439f8af907d20aac18f81fb259e3a8418b43c3969a04c45ba8b5d16ee6244300436396e60d8c5bb91b31676054c1fa436382622dd45ae8b4d076a2dcc1e192cf07260d8c2f989df194611ac4ee8c7b146a338c54f8b111dc21e241e3863f1c521d1c5b885ad259e03cc03c8f1b0b0a03ac2898bc30a9518fe21d8b5d259e28d463785252bfa01e21e3c36302622dd423583b5169a28d427a83c68be704c45ba88210e021bd45b68b6f200e287a27ac9df13ce18fc65188b5240621121b1c13116ea11ac1da8b4d16ba28d459d836302a60cdc2148b1109ea20844ef863f194624b482144f582622dd438084f50dea2db457c8b6f093327a43fa43c3878610a424c8b3a87870f0c2f8807305720e4c0988b7508d60ed45a68b5d146a17cc5b6877f0c7e208437285c70b5a5dfc80380e715bd18fe4ef806919464b2c51745f38e0220844ef8069194628bc3a9884489330f0c15c813116ea0ed41bf885d169a2d7451a8421087231bc588834509322db4380882116e2277c3b182ab19da560439f866923310f0e1c9813116ea0ed41bf885d169a0d8c1e3842108722c441a28b7107860aacac04499868a01cc03b877f044a0fa4a1789431a510f1e0988b7508d60ed44238ca713e627e4372870109ea1bd449988b5078e2db21b1c13116ea0ed45a68b5d1676054c2148cb71622329c4f6870109ea0d8c5b689e915f10f0e3b180770556104c3a0881b0cfa19dc341851f210e026c77a8ca686df08243fe430d915642b2181c2b10cee39f2174c6450c7e2be212dc4991621067e3b580e6801f189c31c8b7907864b140078b73033e277463d906b10ce218c59d8b711fa21e2c1a58c0516dd067e12d877c801f0f0c31c8b79258a48dc313819f001e2c9c69a8a0119c62d3412d813116ea1c0437a904516da2dbc57c86752351003e1e18b7704b604c45ba863916f20ba43138a35001e2cecc6a906b02a610a49329267140e2c4429a88b51b5212749018adf0b8a072c517400f833e48dc174834b001e04c45ba93a5074a2be412c86aa801f067c372800f02622dd42da91f50cc9067e1e1825b0c722de431b923705d2189c1818fd131aa067c1b7830d097f0d2c6df8c8b083d0dbe31c8b7907864b140988b7516ee096c41089df19462c445e7874705d248dc31383031fa263541a58637001e0e941828dbf0b763b749d68b70833f0ba491b863916f204c45ba83c304b6189c1818fd131aa0d2c31b8da915be12fc1d2839f060a36fc222836f26a6067a25fc63916f20f0c12d862706063f44c6a85b516e237d4341943e87eb1ddc58843e59f4e20821e1c3c307ca2c440a991b316750f963bb83c382622dd431c8b79246e0ba43138b7307862cec835815314022c4467183e5164e0ed439043e582622dd49ae8da915f2571c54843c396e618e45bc923705d2189c1e18b2706960f941d2830d0be50f961f8813116ea08c412c8305049a2dbc7478c950f161bbc9808f411ba227944068cbc87870fc40988b750c722de491b82e9076a11ac1e18231060a32548b3894113ce1df21e1c63916f211ac31b9237001e189c1f284bf13ba31ec1e1830d85622dc2174c00f0c4e04c45ba845d246e026c1858307061a18e45bc83e505d22c9c1da8e15078754ec5b88b6f0cfa4e1c6d0430d8c7248dc185800f0c4e04c45ba830d07862db494d8664878f2be44048b6e861b04c45ba8b7908ba0ba4593848d076a46cc181c13116ea4b146d542e982622dd4185847d1676054c8358b1114023964671951515bd003e2ba8801001e1f945bc400f861a1e24313800f15f20ba41818b7302622dd438483cb10ba3744519981530390c0e57c82e902622dd41e5885d0f12189c1818dd1236628ca181c4f515f10ba60988b7507961e2431392c51ba21c2437b8b73078e2dba007c13116ea1e243138a3505d22cec36e98d513fe281c65188b5001e2ddc12d895f196e49c490185351da628ba007c78902622dd431382e90dba28046718dbd1676054c588885d061a1964111800f07ea2c9c1da8e510462)) (q (ReplayFast.packedGroup 6 0x14438c960f00d60f5c0278c57008208ac33a8eaf03e20ad407a878280fb60a4028c05116c601ae035807d0e22194a03ec06b1bee01fc049803b0d5501ae049803b1972469c03f80c100fa5b2c03588931c9a2c3a03ec3d70042469c0688093007601fc060846b1462340c529867d0e3246fc5878abb04624aac3c4905310ca2d944ff8ca300f90306049803b00fe2d7c57b83d71a06061c5b080c116ca469c529980d012600ec03f984f161d030633e879d11261c5439986d901821b6a0c3c093007601fc57b8b5f07ae00848d380d119721adc39a889300d62c3c05589110f12061c43684470ec216140db8807072e0bf42ef40c19af64ac43a2407f80fe10341eb906f018209f40ac84ae84fb3bb4039807509a212b4a5f861481830304837807f081a09f403c9861057e1024257d4d11b62534a204c27d00f2133496785aa857f030c77e86830a26378213ec0c120de1034155827d0b5616b4379881b29a212bca6b427d881a030415f83d704fa44ac40d94d129ae532c25985bb0b6e326c6348dd484fb103406082bf08961114837807f07ae102477e8d27026e057c6cd827c857f0aac20b841b10365344a6b8be709660afa060c07f081a1cc49a0841b01823b1489c8040818301cc8ab92f680ff01fc15582b10182206ca68840f056a01e477684ad246e16da207c73d1786144cc2140c1881a3cac1eb8efd103a19f406089170ff10306206840f083201fc155819700f215142d7807f081a3cac155840f0832065c03c8545103a19f477e909f01ce0302207c07f081a3cac77e82ab02b2030c03c97e7081a3cac77e80c30b5901fe2068f2b00fe103c40d96cd29a1103e77e80f9083d01fe2068f2b081e01fc379cefd0186107a03fc07f103653443a284af0b5501fe207840d22ae177c03c86f305c62f5c7629139082e106c40d8cdd00fe16ea379cf2b19de1cfc8e4931710361a0c061923e881f16b420785df8a9214ec3a0440f881a16b48ab8079081e534c96f84131dce16ba207c40d00f2484c79583d710361a0c33e86771d82469c13e440d881a103c837881d1dfa349c06187ca881b41bc37983d70bbe3bf4341840d1cd604f43a284af096616ac77685af0b6e16ec49386512819177ea6894d30dfa1cec20e85df22164c5c42885390b55177ea6894d30dfa1cec20e86f30bbe1c8476e848331164ac42db46fda9a61a9c3b586fd10e6381c3e546fd8ed61bf492b476b8dfa534ca6883d730ee1c8455e8e630ed6005c0df93d9304a2f5c9e984030e811dae1838e9d17f61d02390c3d729a619f435386f304fb06d4008927904fa245c8608d068dfb0f5c735813c8de70d1477e83d720de37d46fb909f019a06fc379813d0dfa0aac2018be28dfb62cc3a08a81239104f66cd813c8de71cecc5991c90a7614e42d845dfa0de177c00a83d7092604f437985ed0a3a534c48b867d07ae1fe2379d3051ab6534c321867d236e53a479a46a980e60624bd7445b832e116a1ebc3d70125169634285a48af30d2c77e906f0231101620280cc87af1aa41eb82cf151a2df21ebc0110de621a42bc83d70dfa4b3cc41821d26b2472a37ec34b00ee3a2a379c57900221aa4589932900811aa63448579109a01049948c5711263d84060937323d915e68d386a90af206d401d834b0dba1bcc37e8df72d951bf61a58c050d511bce5878c05071d1b7601d889318ae33ec355c011161d1aa62bc81b500762d8a351c84d20de1a0c69f4665b1164ab232cc331029a2354b234645804e00a41b3463f86922d12311c0d11741067e0cf85ac8c0307ec019456fa3821d0c39f98a90ade36fa2f9c3c122d915ee104915d103e0d7c0be80ac892f1a1456243fb8a662a1a058c0b501610aee2328a63092e23ac4b682bb07f5152e1ea8343226a062c7d5427784ae29c4654971e800f334c19b8277000e273a2a0c9430d46559a27ac62309a61502279c67b0cea324408583d51b69131690391fc88571c2413d43f581e2510a1e3c68114110ee633c898e87270cd444f431782ee0d82179c66910990ba623b921a820727745ed89e5183208ec95983b909c2226419d81030715096e1798dfe83571b9496b41718312006a0b2c78b1022205419983352d0a2aac360415385563982098c57b0f1a1f5a04fd3c50b6d021e0678e18804b0204908400f82622dd4769817116f2021c58881531676003c2b68b72801f021c5888131001e2ddc0a98b3b16ea2d7412d8b4d0e0e20844ef8cf516e20594593802513062db4067809e82cb021c5888153167605c47ab8b78801f021c5888b5d02e22de40078619264a22140a98b3b2e6e10aa043cb5d02e22de45a6813116ea021c5b9870702ca2cec1748b77264a13cc5b8416587262db45ae825b010e2dcc3ba89df194633b45a6813116ea1c1c18b817116f2003c51a81ab16ee1d2445b8025108a2c9c21d92ad02ca1dca1c9c08716e62d740b88b79301e1bcc5bb408796ba096c0b88b79169a003c0988b75010e20842e386e50dea325c2db8adf1d6a2dba043c1710726021c59d439393be328c18b8b5d04b605c45bc877716ee222c0078a35085232dc27a8b7108ba54da18bcb5d02e22de418b8b6d07ea2ddc1e3839316e50fd6992920109e611243e843c782e22de45bb8473004a3d5c593431796ba096c0b88b79169a04c45ba980f16ee) (ReplayFast.packedGroup 6 0x9ac1398d5c823b00540f88e7f023a049e22291c9088e14541aa94bd132104760f880151cfe534409387d504d609cc0668193247e5bf4201847f023909ce00a8e7f03e20464135cc390ff6146c144412780222c745cf842103e2005473f94d1184e2ccc135812706aa125c0cb87bf170605040fd8e6504db1c045ac4141802a39fc3fd8685284633542f44127824e005473f94d1019a03f46ac8dbd12b6127409695af15d5049e0088b9f002a39fca688811183e0d844978cf517b625641c392dd0936127411880fd04da071c0938b0515d6050409f82870b4a0332135c011163a2e7c2108811019e064c91f8c1f2dfa100c39f867d0cee58245c641f1802a39fca6881f10a361ce420f94010f9a16e212ac0150c46069458f8b8506a6307a0f8c5ef002a39fca6887cd083e0ac4a284019802a39fc28e8c930bda52f46ad85750d060aaca6b82e3083645641878018836b005473f815d0bc606d407c8683030e07c478c964483e3004400a8e7f036a03e40c38b830d06178c0b18b9f0f425de40f880190f660c3ca8d8b8d0e8e15243c38211236e57c4af9822b90420d2c80b4211901a277c4f28ced18321a4425d8bc683e3004400a8e7f036a03e40c38b9f02c61e84bbc8b9b0f122e0c34185e302ba20343d88573171a00d452e84bb0a8a01e4a6b82dd05c21d1c34889a1181633b462689e5138e1b0c41087d904620e9c1358291160906d600885e3002a39fc0b1815d174620345cf835105661a1461c8cdb0f121e843a38549236e1efc5cd80792be22e0cbbc82e120be08c468096f3171a34344d68dad19da272434887d709f62d620c3c16302ba147434190572eb2546c03c850d002d049600a8e7f01f21474a164107856211f460140f590fa10043d6801681a700445c940d1976615141fa8d412786472497140c39746030c8d98b9c81872bb45d1862301a22cd4c488b1f065e514c0618b8521a6587c30c80cf01de1b9460f8cab1af903461a58f8f1782213425a90d327be039c23e959281872c7c31186fb15da2e8c19786190c4616b406780ef183e2ee45cb40c1802222540b34095866e44cc55a4093a14e1d0203fd6a7103901ae33e8c052a6a13bc2af83990b75014600a800e808316dc67e85ba8077206c0694021800a27fa00ec95b140245dc2508cd30ffe09c2008c09300760044010801d161e46fc049803b1076469c8a096c12d950076010809300760044518838f003a583c56e401d812600741a491a701a220b44ac893b085211941df849d0082462c12a4041877e3dac0908a988043024c01d8011003a0d2457b8021161e469c068882d12b241f45b28c57071d0086008809300762bdc00e83490852469c0688465146220cc1ab8b4b1ada2b741e4804700422d944cf831f131a1c2c6628b5f0936256c4ac895d19e2328c4e58d8d196e0bec0ec8b6304220f6c480800f0bf62312010c011012600ec57b8d6d15ba0f2400e83490852469c0688465146220cc62b90130dba1fc45b08b5f0042003cb0580ab047658046de87950caa256c50087530ffe0c52008c041112620a41d380112652014401040118082224c41483a70126315c008914100d5010600e8349012620cc8d380d100fe025402096d70e3e35a4010925f1bce55e47968313009e030433a822b03e23abc07a8293259e0d92060c07f012a024c00e8349234e034441980412dae497c7f480211ad2379c7f5882d024a2c5a04ad6c1008101fe03f8041003a0d240498833234e0344864809515de03044168a690041030657780c1071d025600e83490126469c068804105b20254324806b80d62c5a03fc04100fe0104738801d0692469c0688465007e024c41980211dee0cdc0618b0100d60a7c6e08dd720a9030e0208e711dee030c0358afe818700741a491a701a2008419b80411ce23bdc0498429106655e48a740c18e2219d4bb8953480ff0d0c34d8c5c80d701ac049883b234e034400e83490082025433b807f2f664d6c03b85652b6e5124bc680210e2240ac19b87f91856208c77f407f803a0d248d380d10126041c4e88aef161a2fcc58c8dcb008e0c7c232849b12b6255c6788c7b1b1a381411887891c363fe2035c01d0692024c41991a701a2315c62a90131126450400886e5105201440108329256e3d8467d800f26e643c456a8b152c562c4c4e88aef14422c342db960108ca189c43392651bde281c2fc88b523f60c52028c8931052315c00e8349012620cc8d380d106fe0cdc2388feb00a2328c2f8801d196e0d22028c5ad0b560eb43fc404d83d25f5a00ec06b003a2df4035804d170e01fc03580c1184203440268aff00a2007444681b501020f5c71a8273004208ec37695690da20ec449d89ff071a30c4ab240c180a201fc026806b003a38d413983d70042469c04980d116fa020437f868e80ff007415e8050803b0074028407dab5e4f8a00ec07d003e19e4268807f1ce235a47c1871b003901fe03e84d10b5e3bb433c8df5145501f6786807d29a201ac03f95030b5a0304039819725e1030603f950330c201e4acd807f2a0616bcad794d107ae0304ab58da6818301340359829036a004458b407f809a346a03ec04d1e1a030c8519862809b0f5c62b804d00fa01fc840801d07cd01fe1958050809b01f41eb805126ca01341a28dd7103a5c04c17407d80fa))) (q (q (ReplayFast.packedGroup 6 0xd2c2408139074a05c40f783050816184a0c3c251284e0494766801682e30d2c240841f027205c4c4585b882e304e40c4834b09020e9400a809b012e09640b4944c82bf09743d297e30e1e4ab42b88f31261104e609c81190cf221320a0c613056e01cc66e4035a7e200d209cc34b184900d620b8171083d006600c82ad002a502a00cc011101a006400792c708e620c45cf80350f12366c3d7879f090a2e3414586ef02722e0c0af8141069633e458e8187074a08c43618c192c29061e00c92c7006a366c08d81418022057c00c800f10624b1c01a87af08e6366c242819702722e0c7d8879f05162e343c48b9f101a2ccc0c38141068a377c20b8155055601e426786b3044632fc582414180220064007883102be04e45c18b9f034a00440c38019001e20c45cf8b33163a0ebc0af92c7006a1ebc2398b8d0f3e0a2c3778d9b090a065c3db8789101a20844f28c190d82137c0a084b8830f006400788311666061c0088019001e20c458e8421258e00d43db815f003e1ebc1318b33171a2e7c3cf828b0dde366c3c4880d228e32fc7328c79160a07ec26f950702224d320d2c4d116b2170468241878022057c00c800f106211cc01a92c71b3612140cb813917061ebc5c68b9f0f3e0a2c3778789101a4724267851320f231e20afc019001e20c4963803508e6366c2428139170653440af87fb030e37dc91f80cc82bf006423994d1258e00d46cd81b902be004400c92c7006a1ed4239800f10621ebc6cd8485032e04e45c18fb1239a452c7488421171a2e7c3cf828b0dde1acc0fd81e7043a0e94bca41978d0a1a0c0af84ae82c312ec54e41418e72050420d413da9a20eda09cc13900221a2400c800f10624b1c01a87af171a2e7c3cf828b0dde1e2426f97a1183227940cb8161002200640078831258e00d43d78b8d173e1e7c14586ef0d121e2426f813c832f004400c800f10624b1c01a87af171a2e7c3cf828b0dde11cc1a2822a830f006423994d1258e00d46cd93f105664a0a0b0c019001e20c4963803508e6366c24283a702c2004c599416180220ed45cf414183724d3209ed3e52f4104e600c92c7006a62942db4035806a006431c92c6807b1cfc052873c806b004400c800f10624b1c23992ad166600d443f845d173e0ed4408803d170619f45c686e91abd00d600c92c710fe006401a873d08e61cfc15892c7090a005c2b585b6807b00d400c8473258e19dc39f873d0562304c00b856b300100d600c92c7001e20c401e8fb1006a11cc0748c130c724474093d36f279503a61a584810606049201ec01908e64b1c17b8019001e20c401e8b3301d2006476492c6824b622c43f411db1164f42074c0110032003c4188b9f2ef2204422e83b5282227745ed838901fa325c963403d803211cc2b692c6806b004400c800f10622e7c23992c71022203415986851a3a30e424b8f2b16661d1c29e845d076a00d4897842117ee472458e803d17065cc474683c7171a1ba4a088e6513ba07ec5ed8cd90b4900f600c801f08e60acc3428da118724b1c7958035225e003c41884970a7a472458e84210ad6120c22e8d1d16661d747d8828b028e47ac5828231146d00d60088019001e20c423992c71a3a2ccc5cf8f2b076a30e400f82b30d0a36842b5848308ba125c40880350eba3ec4145814723d62c141188bdf152100d6008801908e639240078831173e0ed422e8747102220345c19731006a1fbc0b08b8d0dd250444ef89dd19da2f6c349838703f608c42d2403580324a1c9634019802a39fc00c8163006a534407c82b30d0a00f43a28e7d092e49a428d8289092500f600a8e7f003200d407c82b301d2178c01e8cda81d3005473f801902c600d407c94d102ba03a4397942c81d31a144aa8a3f00f2005cb7c8f1e807b00443df80151cfe00640b187a10f1200d407c94d10b9a06d48db9539105e3a441708623027a169432d823104ae15441e58c50806b00f400a811d0c46173473f8019030e03a41a9851d0d0605742f084110e8e3b141458631056245bc3a28b8f0f1231dc2a881251042504401a9541166a0b8cb1441258e8e1474341880d13ca084460c80790d82151c83c411d905e00640da801f024903a65c1882f0b5100f600c851d0bce06d4417837c806b147434180151cfe00640b1815d00f218bc2f38cc10a92301c25c87a109de03a200cc019002a39fca6880350c86106420e912f05562ed44ec81c3037e17bc14280cc806b07c400a8e7f024e005473f81f1023a20bc3118421163e00d41aa849704d6065c3df803d02822e140fd83531cc900d600a8e7f03e2047476e827329a20694a4496f1006a1f5400b81c303820c9201ac0112de2522400a882f163e188c21094d10b9a204401e803500f2064c06680fd0382005c158841f08ba356449d894119ea279c1af948103f60d4c75c85a8806b004401e96f1002a20bc58f862329a2173440882ab22560b6c16f82e30e7e1174a148d010cfa19dc01a8b8f170a40f41a9855126920a4414980cf07d604e406641a5802a04744178b1f1cfe07c4139862308425344408845b236e069412a82ab22562e14067874108ba0d4c066851b104203f49f889dd002e2f6c3ea92dd007909ce00a811d105e188caa0801503e2049c73f411d802207c400a8e7f29a22e7c08e83cd07820ed45758b1d1666) (ReplayFast.packedGroup 6 0x1ebc442939d02be441a074cb1702722c640748b1304c604f45dd89dd17b6040ca798b0904ea490c585427582062214486413d82062c5ca79801082070fac0748b13162e04e458c8b1d0e9200641318b150dd258ac510805117761bf46bc89df13ca17d42fc85fb19da328c4e58c1905d61a4442294b313a210ec4b68953136604f413a85df02063d5c584427581d2098c58a8b130dd22c5c09c8b19163a1d245dd89df19da2aa49c08e5a827b23044b497f30992002c2ef40e98e422c5c13a8b0b0e5a2c7400c872b04c62c642008689162a288402880e900222c245df89df13ca26146518947139630649148e930e6a2c3c2c485f51fb648c48be8dd90842254c46086390e8e25dc4b48f0d0e7221fc6cd813d094a226400485a70b82132a39cd8a70d4e1ed45e184ea8e6b18e42db86a7200e12cc2e692ce81d309d45858481069603a46cd8efd187909d658c872d163a2c5c5108263080229b458486392572325c83682748e5b2c5c44296c90eca34dc66482df1a5d0fae1f582628a0717d42c48ca3128e140a395cb170f121cac33b873d011e3cca395cb0d162e098c3b491390ece18e48a892cf26a6159494a472396321c8609c8b1684eb622c13a471f8b1244fc7ed43b18e4a0a1c1d88290807719d401d452f8fb214bc3ee430b9cb20c2c6d4471b8c0a179a0b2c6f102c9103e341840e8e330f4c76c41eb8dda07aa029c83100a5000e1998002836b205c0da4715a756286a2f6c411305500f624b803c81371ee404d4147a4a2051a279c67909e5031e24080c68b9b01ccbac401b8b9a006a0b6c5cd02d905a62e681688a471734291451f8b9a147a007c5ed001d179e2f3800e8bd317a400740f981f2003a0adc15b001d1836306800e8c23184400745e38bc6003a2f2c5e5001d055e0ab800e82bb0574007416382c6003a307c60f001d1446288800e8c6b18d4007462f8c5e003a305c60b001d1826304800e8c0f181c00746058c0a003a28dc51b001d1906320800e8a3b147400745158a2a003a388c83b00322f4237fc83b0032211a37ec83b003222da379c83b0032352236ec67f003e13bc954409d80520272369c46b17c907ae00581ea8007000c5584381989a0e020dac811036908b641a822c846f11dc11b4167a3a2059a368c81517d91b1e8bd8aca801317d400446ab8fa2539a0e1c1c30c7d097e41a825e855301d415446a987822f6234dcdd304f9198e44886628d1f5f34135468b80325cba332c0192f01196e746827c8cab585c0fb4653ab7e0a1a017c02f0621192e38e97c882631bc409846499aa209f204dc09b19fd190e1878d208c63009c5e6461587aa2852309c8350ffd17be3db9122828f5f4c0a345eb80522aba2f0c02b1535177e0148a8e8b7701dcb7a434da46e513a0ddc34d037513ce8c184f286a30d4432d40c7a366031a275c68309d515ce33f938687530ea44c145698052269a123c097048d159e33a8a748aa30f4cbff454991ce5a8a0f6c67d03d9143633e919e897f19f48b743a387b20e8a052c2b3014912e6165868a896b22148d1435386a6188a257c67b2125124e7fd8284808704e402144858cea5232239d77904f9116eb1980d288af531c31f441ba1c2034a208d5410c45103699a80d288172fc413e44099e4a188a201cbad04d510065d8826287eb12b49fb43f39e820a421d1c11307450f5e97e845707ad0fbe2f5800e874709449a283a310364db427793870f9a16fa1f6c5ef001d0fae0088f41079a2b5458b83e982263e3c5e09237049a5af41eb8307061e206c9b684b30e890f9e58e83c104f90f6e2b992190f8e0c3c1d243d782260f641d043af90361a0412c867f075d0f1e37786c2876f20dc43341e183c222921d7c11907490046008979e875b00446064399802254721cbc0111d750e3e008864a86fb00445e44365802215a21a4c0112afd010e008804286570044be543298022400a022c01100890c9600897ce86130044bbd43038022580a17ec0112bf50bee00893fa85ef00443f342e18022560a16ec0111e2d0b6e008947085b3004481a42d1802254ba15fc01107d10af60089390856f0044a39428180220a0215ac01107d90ab600883ee853f004444a429180222c0a145c01114910a2600883ea850f0044598428580222e6213ec011173d09ce0088b5684d700445b3426380222c6a12ec01115d10956008872a845700445c5421180221c8a0fbc011170107ce008872c83e300445d241c3967e396c59e41c1842a544a0ddc11b1a3106d62eb85db035249d20b5c0eb044252542d740159e0600541e983431dfa046484f80cd073e0ddc0dd816a834b4c2c7c2419780222e7c5a38b831f222c120c3c0110d8d05c608c85b882bf005433e932c8283004499b946f166104e644598e8806b04e4240834b002a00d404b8141074a5eb41828259082e107c6b7818902d1050601a809b0902005425f830905ed00d61a580150902057c0a081f700690506309814107e5057e09c8481069600541d2815f04a20924309856d284e35bc354816882bf0d2c24083a5103a07cc12e86d30cc904e6240834b02720e940b88e9b22120c140af8d9704b9057e09c834b09020e940b88e9b22120c1475f82b700ee01cc168815f030e34220afc34b09020e940af91fd2f9219e461e80170f564ab42b3880482e3)) (q (ReplayFast.packedGroup 6 0x434a24fd13508921de426984f51a8a16c21bbc4e300f10c06069861921a603cc9e9913505533c0c27142999dfa427c1bd4295868608541804125879a2b6a072c61923c60aa430c849f053201d403b83a710ee0394ae3804f05521ddc1a18a4b26b6013c1088125052a09348a342a98c320a6403a8877110e4f4c206429981ca21dc1a183a7226a221c1bb837501e601e410f95c682d322441544125809e084414c40e590ee03942a5825d07920a44b1b82232d12250c0798f2122690396072816905224f0c43b80e502d20a449cc8343074e013c092887b04225a64440416990ee0f2412e931301e2221c16f91351cc616cc2a3932481cb21dc1a183a702d2207426482910ace03941e4811304b91326307887706860e9c9e1804f09fe112489a84c90b62388485284cd0232179c1d0824d09f513261a18c7109920c0428880ea89ff21dc1a1881d074e0ddc9d4884882d321dc1a183a710f603cc078825d009e0f2414896351cc621e422495e51df20dd49e98849224a13fc0b4487990ee21ec079887910ee21ec078825d07920a441a183a718e20c04440c0eb1dfa034a180c249115e0e8414781bf0602124243dc343074e51541bb82df2b1521e69e980d290ef05049e183b090e70d5c3118c1f06ce364408a832f03f62c1c1a88b3490df19ac3c68c728a4b108498b849b093a1494296c1cb14fd119e233852c90db01e473185ad03262162434d69f2971215e85385e690a322a44cb42e390a6215c17185e70bd230a4b16484f8a36179a425c01f1e3630e403a851e9093460c99780ea908f206c342868317e920fe28a8742907b17d4c47483382ba11dc78d80f888ef1474341873c876711dc3cb823f076520c63408a54897f0014940441d90361a0c07c841c837b1fdc28a92bf001e179c0de84be905f19d4701482db11662948b446c39d261b0c360823f155520ae5338f7f113d20a689388008db719f428686db0496209e91b9771117d2096a8d80170c6a179a411c51b0b9a1f9a406c79313451fde33e87b10fed202639e84130a2a01e2400d23722911c9e3938e728fff1a4434c866f0592177a3fdc6e71d6a16e23fcc13901a512fe00b9327097d1eee3dd92508a87150c2c347f78a361cf23f8c67518c51fbe03c815d0bd11f9e3ba87e58a3619042f347d78a2a179a1f9c15d001d0f161ab83c507e5096e5c8825b16811f4e00c827d171a2e6c1f38ce08f9b48dc26c8587236a005a3e5d7d32d3e4a9a3e3c6090bcd1f06a9e971b073d1efe7c785ad039e401c2db929d263613623dec6370b5a16ac8038ccd0f7341b4a82467b8cf65fc23dbc0f90bd11eae43d91e50f5636023dacf8f039e4dac33043ff91160ffcbf48e388f5b1e9c685926d002e160cc6188048f47256424d479f802e1e9c830479b87aa5b8a146ce8105191e1e33f98a08f0719d43878d128efb136466683b90b5e089451547758c0e182c03c477382c618d42f4476bb18a03e239dc60917dd1ce64c381770b4d1cb605985a68e5718bc393c1490bd1154e38e85528e470ddc1bd822305691c865e094191f1d14ee1ea91c70c29049608581248a4714ec29146e384a21fda35ac67b1c9519e633c84d10d59199e210843910b209f22a9c2231a52150435a454b8aa6152a2f7c3b901d50136c598e9d009913fe04b804d014503de2248e8f198e03dc1bb837b07a6253227dc6350c82005a13bc34307aa36a41858e590226397413b44cb84ba0e8c14844c98bce512c00744b58d0219fc073412984c60a1c008812887b31a04a69417194ce2302081c1030e8e01fc0b8962f283a18e495c4171820604f403f8171283a0f64608820687d717d46d743d9b11605c4a0e920b1b3505c6c458171096a56ec3e04171b1160d0c838881d0d0605c2103d0710699040e09c84890205057ebe888df160104f609e810b9b021ee445888ac80771a0433f834307aa042c9a2803a827b01fc1a181259162443c43f92a326ee005a081c081172901fe07481030cfe04f458b815f182201fc3a38be109661464830801680ff057c03f8019162e04943908b1904c62bbc3848f8513be328c58e80e9242221141f58b0b08420474158910882bf01fc09287211632098c57787091f0a279c45a8b1d027a03a45848d9504ea2c2a03fc13d01d2040c33f8885096a495c03f413d9eaa03a2092c0e91eaa1c8458c80e9020619fc2528263144201440af86e30db254440a3823104a21b94c458b1300222c248ba8821027a006458e89df13ba37646518bdb0bf217ec4228125087611744608037070d057e08184ef01d1040e391810316262c3458b80e904c6171c56a86390b6e17bc02a410384c603a434486fb027a13245dd89df13ca33b465189cb196a0f6457796651c4a15540af820702061c9c5108019218a2c72081c55515de13ec27f94032162040a1ecc26309922eec4ee8bdb13be328c09e80e907b22c242658c97007203f4c538ab51615132e074863910910f66074826326da09441f5839d07b2199a1f5c0e90902360458587b907d51326074826300223d041e683a315a90fae9ce9211163909d631c9366827b03a458b87490279040e07486b71442014442e81030f362c7402989c082bf098c4f289cb0df6389418f8cb513be328c67680e914421a4c34c827b101a2c5c27e81032fe62c7209ecb1d0207) (q (ReplayFast.packedGroup 6 0x17141f4804b1b1a2bd202cc0a10b822d4433e8178806f1e443c988cd120e1e2c3c4803700b20ed45d74059977617044ef89dd166e2d445918bdb106e0cdc567858900b100de3c58037076a0044c278b2a806f1e443c988cd120e1e2c3c4832b1776277c4ee89e719da2f6c45a85c1145a2d44591867d30ca39841f288350b12016440a803709825aca024c78b06562d2c5af8b61015a2c9424f89df13ca27744f38ced125a272c4b98c7b116a118459c842500920f2c1e684b0884b41ac41b81a928c6339c58740498f261e443c5880d119a22ec4b784250afa1d2c0e384c31c4a19b42748048884b28c421293b306d612c657b83e915b9127e5af80af065212261f48af688c31e243c58b610cfa2c940bcc179106a219c31384539f1e0ca20bcd86506960eac31a8641002e0ac423e8e7c815b2d2c19583b52822277c4ee89e718f62f6c45a80ad167220dc19b84790b8e001a056c78b16c233b433e8b5f169628c43c987910f120cacc3283951cc22334464890707ca20d422980591026164453381c7139e1f841b587cf015a05e425044539462205401b84bd2d6501661c3894b00b262dc13281f287cb18bc1d543d9933a20321d5c6090f8e145428e931700f21edc0ae912e874302841ced0d516a90d4e33b8765104618241a988250a2a4c5a1cac6130c5e0e4e30483070bd214540ae931727a50d4e3048858862f19d438997d3254e0c3c37143078c5e1f1a182c0a10835006e42c8e610c3e006a180c92d26610b56198842d062d0aa6199839284a720e40a6966e8437139428388c683f3118487e41df83be225c006889b063e26e456687d90a5e1d6a0eac4370159071e3a58d64833f047c156418fac12208208ac20314cd04362db85b909de0f64ad740e78d06144c39e40e58a2a003c063c83302c61e82050c0e50c32028407384892402031c96088851cbe01e40c78e5f0ef5039e33180a10c32434c0e785ab021a2f042908113095a005c9b680e704a653e4183811506f24f8c10d81f8822b028408686190b562f04256936d039e148400b90d301ce094ca7c8f8f07ae33340f984b52d61043686986190b5602840e780e5253a04348038fb326da197c69392370c6e045426c87b882d31b9435a815e822b19d412c87cb055a0e841ce85b510d1043607280a121a6073c94e811502d218642d580cf1f66197c3139237021a188c131825d0c7e20d41df8331084611946658360821b0cac072810d106a045c1f288211ba227743c48c7b299a3e941828c050ae64db208bc3cd1c5d0456869905d0c3216ac0e7834b109a3ecc25891ed0cbe01d491b8e1d1dc6249c23e87d51b121a1a086cb1f08222e1408a8b49022e2e5a077c5b1214a003a050c0a10187221408640a1818635d406980c3014235d45cb80e51aea186458b85ad1aea46cc3e880e524be224400880cf01de33acae684211c82307c1b086e5125e200c63d95088187028407286190186188c13180d3033e18fc2d685ab01de4f4c5eb84531cbe0b5409990070cee1cfc24787430f12147c3958fac8187028430c80e50b5a16ac07780c327a62f5c0cf8e5f08a60b5409990070cee1d0c247851f0b0e18bc32f96070bd104ce85291ed0e85030e30c85ad019e039400880c324be04cc58f8b5b173a2d24383961a8267028430c80c31fd203942d585ad019e00440e3857f09a61b9470a87d11e122a5431380390b0e04cc2dc41c7a4be00441958b172c362d02061c619014216ac2d6811f01ca004441d81c701860cac41089dd18f6075441a95650c4e561425a85b7095a534a0eac62f10ad067e30c906f033d071e2d5857f09a61a9498c411786a6586a050c6630c32039405082f70c46434c0b485ab022e401c26980d320a219dc3b281d510d9045e2d58835019e0394131828504ba0a1c145801109ea21642108193188204a4515861319a633d426b89590a4a397a050c619038e028486985ab022e414433b8765200e134c0c9807903ab0b543a1848f0a3d045e2d580cf009e039414480110656506c4ef8cf509fe10840c98a2b1c3a135c97f8e5f026e0844b6186c9294a0d9c19794eb2ab9028607280110c32028486980cf0b56134c08b842103264c5c771925f0fa23fa49f194ab0dca506c60f89dd163e31ec0ea41178c32028407290d320ba045c42c8fe90fa2039492f86190142401c86980cf009e0a240088cab304a0aa41ca81d5163e586c5a442a9af0a057c10b97b483ab2a54ab280390c4e377208bc6190b56134c803982329a261dc6cb8e9d0f99028607280110c320cac86980cf0b56028458b88590842045a050ce6f0141071e07281698c32434c317905d0bd103961d591350c42478c1d582a9075644d40b483ab226a188424f832b038e1144224830101ca13242d581cf0a7e0754266436b893612740e4852c838f071c1d582a9a26a18842288885222658ba0e3c3ab038e44d431082a8838f0eac89a8169075611243e88fe9226a188424f842106020394195836b0b5614fc5cb83e5152a189c503865f116a071c24e436b8756434c1b586248a8f24dc34c40a3801e3c2c2f4401b854e5834051801a8a23204440b85da875718641d544cd8cbe189c5cb83e587ca2d021d5c4cd068621641d585aa899b478c26684ff8b56216427ad155095a47e2266d0d301e64c82264c3431ae6) (ReplayFast.packedGroup 6 0x381450089ff126624b401982630662108c6a383f704ba0a6c1f48743050e51dc3008dc68067012401b82850c4608ac3c580ad0c7e38144ff892d1402261c232801b01420c14b488255015e19dc3b2826b0362088c2c48033097651dc39e8643019641442f88e610b4e021c19440cb8eca19dc3a1829b0c7e108422783f7257e0e3c4738164815b00dc05083050c46006c024828504561e2c33b876506a620d4056826301ce032c5008865109a0bda073d87d1cc21944a2b85cc819724cc3b290510cce4c5c06582270651032e33b803303f6371c4268286815b0d142248bef02a615ba024c3050036028401b82850c460124b48871305220c7c15b96910e260a4405786770eca02b4a3b81692a361cf43d880170e860a6c3c4863f08ca1084227905b257e0a1c0dd83a71eea126a056c765006646e4bc681251cc24142024c0a1309e02b4a3b8049059e0bda056c6770eca1d0c2e68e611b2e101c828404986a619dc3b280330d5a20bc83a8a57091e1cfc36680490c3a157c28f40498eca00cc417826305220ef418f81fb0cce4cf41968d968037028401b82850c460c140fb801b08ba0bdc232863f06963b0473083e5015a20d407d822b0f161a84194401b806e07dc050826b064a0cac142862304e60a2c182804904561e2c00d826302aa182431785e902923eb431f80cb01cd0556335878b106a16244328a011406281c4d289871b5a23544e588b51892493419a835d04120b0c2d340e78c120c1c1f2862f0bd2213c28e844b0556058c00b80f929a2105c1879500803700dc0fb8049045619ac14286230f1602841358325065609cc1458305003602bc31f88651402281c4d28dad116a388c62481c7249a27c443787470e9a07ec0ec823109c206c42c488d5071e0cfc72c9469113e09741d388c1084e0daa00dc3450892032c39d8bef0036398415598b30ade1a0c85193e081971e2c3a3876d1c460f944d088351919012601b80a10c460c1402480af0c7e039c13180cb056e0ca401c83e9050e108c198867d100229a43d98300819700dc024863f01ce098c21183310c4602bc35b81f7014209ac195828504e60a2c18287470eda2f5c8a68e610522032c194803903a60fa42a182870022197c4678627246e19bc3368dc305ce0564453892f01ae04a2065c305006e098c31f8623015e1db47308bd708460c1c065862f0bd2213c28e848d002205240ab815b28c6612c49683130f45039e024830501420ca40aa8169226a039c31b87b10a1e16042bb41698cfa215442c8651013e20720aac1550eda2f5c7308451031603b40e9819902d200fc0f986dd027e06e40b690a282d3510cae297712305039e07387b31001039e33e80e72a65055630483070c5e06c4a8585e90a3a056c5eb4049860a00dc0fb80a104d60c94195862304e6613c13180fb050e004419485c3009200e44144049865e012441a82850e8e2f5c0e9815505220c7c7dc8237134a00720aac76d1cc219f401c85430cbe48dc127855f29a503ee33e80a1069607b40aa8169224e125c01e923708323e3c98b844d01f6039c16041ed88fa0c0c3d884f1073607b20acc83518f62f6c66996850c26050c5d541558cfa0d2c5eb8bfb1d22106420b815502b21cc4158801709da1b641408edf03e500de0508037272d089e33b9477099e1cf4a8d954b239a56bc91b8eca83d3460c6cb41b18c120c1c28a95f481ef0ed472840498c5e012201bc0a1006e119407b94c682cb0d0c1e98223098903de18280f70cee00dc426846b0142393a07bc03708ca0e8418280a101ee115c195846b08da11bc22e80a102ca0ca42e08b4f044e2c8c4f2834b07d2044c6d48cb515ea3d041d28b0d063e08247e0416581422c9424f834b13be27944ee8ec119da33d460c8c7b1cc202b458783c102ca19f40b48e7d05620804194416596be1aa45a58a3106562d845f58c4b249a05940e389b3119215ec4b68ebd086e01c20b4c7b30f621f0400b8deb055a046c6a940f7806e119405080f708ad032e3178609060e17a48388c050a3a032a07bc0a1060a0e8401b846508d61e2c07b85c116462a345a840f796722c945468b60815b0d2c22480f703164f4a01bc3a1060a028401b8765015a06c45008ce3065207a42e082270dca5edc0b48827224e5a42113c82128220f2c02c41e996961c1c41094110796122459241b19c0a219441a8353036102b633b87650f121e2c39e873f28ee00cc16981e91cc24144056812502f317045a841259b2e20bc1b48226815b2d846cb882f06d2101ca5340a582b617a201bc305006e049486c8305006e049405080ad13ba31ec702886510d620d40d886270c120c1c2f4884f0a2a1474052815d01f24c5ca688bd71d4a125a092c32b014204945008ce32822127c59241258142570c432886b106a189c1c940498c1219f40249865075501263d987b1002e058c1f785150e5e4c6201bc3a101420c1402490d9014202b44ee8c7b006e184c317845313ba31ec1ca80af0c260c1c28e85150c122f6c78481ad024a170459b8f6b164504960a083b1002244d48c193a6815f20dc0d840ad86561704a0880af0652016657a83e9164500de3c987910f161e2419580a1006e016405683cb0b8204941f48af4815b0dfc466890711762eec2e089e513ba2cdc65a8837159e162474382450652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82c4d2898707ca101e00c968507de0eaa1f2c58b07ca17fc06f839b0b4e0cd4260889a87cb14041f243ef8032313a1f2c96d0d8e131c06b85a6878b10fc1059116875700644d9880d19ee3f5218ec31d0c7d04de00d82b70c4607dc13e8169050a1d2413582631946001494c863f063a034c317810d026d0c7654680d2856f006c00c8169056e2c3c5af8b692b7a2d9215bc01b003205a418e8a3917062c4c5bf943307820adc0f88b7b194e20842fe85f50bfe277c4f289dd19c601442d48ca31396306463d82c71112595cb13819114ee25b40378cf70aba2414120c6732242090215bc01b00322dfc5c182b70b5217d4bbe8ca6856f2dfcbbe801b170628e441089df19c6328c0028889056e2cf45468b28863b05a47348353003256f41ce41178022045c1d18f408603006418e416982d2098c180801102a7054c06943078036006413e90190d2d0c0600d801902d207dc180822b0cd609ac131827d051609cc19486eb0756034c197828707d2044c16d830705210eae00d801904c609f417083ab06c24044497859711a10eae00c85a30b3261b21d0c5fd17890e6e00c84410bfe037c8084325887e082cb25417980321e5c3f14169860205e45af8beb02d22d8458783290782006c00c8b690dd228c441089df13ca27746518005183231ec5ed897116722d8c03781b91586321c5928113064906e600c816f19ca1104762862f194e031c0dc416982d22daa1cac0190882329c0bf8c1e82f305e409c841a872704e45c3436b82722e520bcc17921b10da62f4830f82ba3b140634179860239a4bde835302f23e1c4ef89e513ba001460c8c7b17b60ca42e0845716b60064651922d12e25ef46768d2d0cd601bc5618c871646044c0ab82db078a0c3a1a9c01b2bb50c9630982da861f00642fa882118be277c4f289dd0eaa328c60c8c7b00de184c9188ac286030c043fc830104d6098c194832503ee0c3c148830580360a1c311827d05160c12192c2e301a50c3e00d801904e609f414583a302260a4416d8705060f17d4527430585ee2afa180c01b06520c045878b5f16d20f045a587011042277c67a800516c62ce41718a8d254a470c592430180360ca420d8e69078217041718b59169e28b457a80190e06082436f89df19da328c67a859f12e248b48c4880f12a617846db42e38f3a1c5c36d42db8c5e16e216bc5e70a3a1eda169c51d0f0d0b0e0408ee48583006c5ca42b7803600645c18081179d006600d8018855b1c14139423f9c6a457457f4227919a299c31642018616359c72c41d589f6058a0dcc5f10bd1058e42785e902c6005a0d2c5e70bd2023ca67418b811e179a09bc67d026e2074277804082db2cbc58c8b89065e3d1a0b4c13916c504967c686471295030e10584351b8d006e061801a815f589460940ad8c7a622c6c0935c814319dc3d78be1090a1cfc6bd91eb096607a204ac79d253500ae015802700524784510408d89d6005a00dc0a10036224404a80ad0c4609ac0b6875f011a1ddc0fb8263044e08ac33581690c7e02bc1988423024a162491a88190522323c1f48d4704b905b606980ad814202b49cb41258c1218bc3da885a815b006c04a830502da170410085c5011a1ddc09281a5037209941e08821015a0fa43748ae0824b006c04a830502da17041008169031602bc046877711221f244ef89e513ba279c67a892d183231ec45a8613047e589c84489b312362c341e0812508ca093a092ccf518c233b405785c5167a5ab4374866b024a10840ea820918fa2a920dcc1b90955093e19884231512355211fcf23167e2c54539886505de1ca2100c01b044e0c120b6c08d0eee028458783c116be05b45b08beb0dd220844ef89dd13ce33d44968c7b116a46cc0578b3908ca0cc42118d551ea641aca318a17040105b6050808d16be1ddc587816d313a5ee459c408d8ebe2244046420187ee0d8410180b70baa05cc45241d599ea5c2c4a541c7879640120ccc5211bd5025600d88910332188c17b81c70ebe0254046c853011a182204ac2870eee098c1978011014209ac0fb8227045619ac8d9863f015e108c0c5858911aa20645328095187619644a48c8f047e0b6c1fb8e2b029e041480d8c5311c9071e0698199803607540e3808d049e0802046c7770ebe22448d9867718b6214c0468e5f03323982127c01b049e071c41a877700221f2405091b31fd2497c156828116522c94595866b30d50ab600889dd0d1e20842e0960916a10a0641a8c7b17b606c4c108cd30c26589cb868387119a08f435f86bd0d76149c1c0424f80360754113c75f0f3a19f439f808d9122023446596ac836331ec5ed861303610806050939683ab028487041c79122182431782e283772d7c3808b4a83734a4c58941b1a2d629ca0ccc2df091e1d0cc2c851e83172244304808c82db19f43ce875f1122449c2098e6110b64c5c2c287330e2e0b5a0b4d1b3003505961da8b3482af0d2c97e847d0401055642695b90b71054e1df83bd04ba0fa4148412595e60fa456c40fb822e0fa47a040ad815a2b8a073c8350c52155c2eb40cb8c5e16da056c3e915f9021e15687c08093128449e849c806f2eec4ef8cf519da23242bd8ebd15520754038403386663af200dc0a1060a00dc311828504d6006c3b28677009208ac3c580ad015e5a4431f825508ca) (ReplayFast.packedGroup 6 0x328c63d800319ca42cc122828314720c6a141c0190056000cade8066848b00643a785f91bb1000e00d801900561f24195882113ba2f6c63d806716b2000c122846b1a6a30c496e424580362ccc1d194b48007006c00c8b59170600ac3e4832b1042277463d89e5196a272c4ef8cf519da338c53080670d6e037c2ca8b0529223a5c08f831f0d525a1430983632e420074466874b08d6241c001824484df0064ade426d8ee61fdc779406398f600642358d3510ca334c0d689ce80bf006c00c8a4d168e525c198842304de38148358cd305ea1ca41f7849d05de2b1c492832100be018c60e90270575096623587c4805700ac0cb422f8c2207520cbc0df02e718bc0a1c60510ad02d600c847123ce334c3f081428087078c517402b8056010c5bf809116f9010e01580b5173a010c5cb40b5816a208419580b510421c04015809116a502d605a802b00ce277c4ee8ce31946001463d8173003225c46728a45168610e477282c70c2650dc3a3875308ba11b4ab7912712da26cc128834b0a9a5c6c1d2417399460b0c048c7172ee21e746cf850d10624dbc91b809082d3222459140b58056006c5cd826d00361c5c5ac80b50c4e1feca5a40b58032006c41089dd18f61c5c6e88d3510ce1e24599845d0dc2342c41881cf075e4dba015c01b00ce00ac5c18b85016a3b944f98ce30fb62082071c05f040a0c6471b836709460cd40e688d901c502d63ed801b16fe2e0c040879d0cfa1d1c57d8a3901be208414189df19c62cf4651803d0e7a1bcc16388890be21174594834b247e56c2015c06701be00ac204801b17462c1c84c89df010f328c6768cf506dd00ae033802b010e1f6c00c882113a6277a043c01b0056019c06f8b9b08162c14a48865b0a8e19a440a8b950976207c3ce80cf032e104c95a402b80ce02d43ed80190ea61d5441089df13ba279c6718ced194633d44a3800518f622d4672802b118a25b44a9892b11ea23a421c82c70c26222422e846d136615343148dd10ab605a45788af305da0d2c0e6811f010d05a600c82091b220d7c35888170bb902d600d806701be16545268b9b08162c14a488821032e277c4f289e707e233b467a8947196a22d40b980b50036480c0b48c2682e7006403085330a6a14a434a91e1102619bc33691870bb623b4059889e82d3006c582840b0e8e0ae49018f27045e2e5422e82310b4a19f43ce8a3b23be0af205ac01b003220844ee8c7b0c26279c45a89df128e33d46768a4d02d2096421b91731b220d7c34a80b502e605dc40b83330a2212742ec84a908da18a45ff4259803629345434169803629340b481e382fe06041b3416990a2180a033c01b00322c745108b13163e0964584816904ca078c3a486fd177617c44ef89dd194631ec422824308d634d458b89d110ca189c33e87890bce17a40b185150a3a057407c803d00ce01e2121c0190dfa1d245dd89df194621140c089dd18f648844f289cb0df629842fc824312da184c1d5424380321bf42fc8bbb13ba31ec9108bdb13ca272c4ef89470e921bec16482c51af21f6440988150cda11e41d588cd12c226744838509316e0e1c1c588611eb5078e0b4826504b22c7c58981e31b260adc00d801916322c245898a21163a20844ef89dd00d233b46518c7b17b657ac69a886519a6189c3c482e71bb21f8490885f1161617a40ae83bd0a62177c34941e382d2099412c8b13056e006c00c8d9316122c7c5108b1d0d6e20844ef89dd194631ec5ed95eb1a6a21940298627121216e407e922b07120be40f18242856f1c0458641698036006458f8b1314422c7406f859515de1c0c84c89df13ca328c4e581690e921bf41798845030257ac5688e2482d3006c00c8b1315de42644ee8c7b13be328c676870304b22c2458f8a21163a037c2ca8b19056e364caf58d3510ca334c03486270f120b9c6ec88450be227442f4815d02d20ef63348b171d8a00f2173c0190f12037c5ed8c7b0d6e1d1c04087530cfa254c4dd879905ce45ac92f88090c22058a15bc01916262bbc84c89dd18f6096458f86b71b261b24309803910020b9c5394259803600645898b1d04b21d245dd89df1946211415b89d085e7006437e87491776277c65188450302277463d86fb14c217e4179831b92a65a1430988c885e72eec4f28cb51396277c67686fb05920c6c34c87df085613f473c425996262c6412c870305e62bba12ccb1904b20bcec4e8b16856f2a3458b42598036006441089df194633b45898a21163a037c2ca82b71bb221144e8825905e605a212cc01b163a274458c8039039e1e9c00b825908fa15cc15e884b162d0ade00d8b1d1042277458c874701021e7415b84771de10ade00c8c7b163e1adc3098039039e005c173912714e61194585416983021a4c29882c9145d037e00d8169056e0a1406f82dd03e2006c00c827d04d601442fa81f7045619ac02291ee81bf037c00882b704c604de1de83bf0995037e0b4832b0036006415b827d03ee098c0b482850e9209ac09b80510bea210c4f983c513da248c4fa89cb1b7a24cc4c389a50b121adc1458ded07ca2414170980d10e20a1c094832f22e2037c06b883d0486290c3368e5122ce254c44f846711da141209bc1690656006c15b862303ee09f40b482850e9209ac131828b026e25644e389ff05c21c44b2589f30406)) (q (ReplayFast.packedGroup 6 0xfe2116c01910cd07f600d8b3283c7006c13e41d780362c720dcc01b15d506be00d8b688343006c5cd418f80362e320c5c01b174505e600c83fc82e300641fb416d803611520b1c01b08b104b600d8b82822b0064421410780322112072c01b160901ee00d8b4680871d542d0402383420f72001c0190036000c0118b7b1706010c5bf8bbf13ce22d458989df194642cc51c81f100f601441228ce512da2f3ca1983cf000a2cf44ee8bdb19ea325c31c8f570b6e03f4594955d09be0e2c8e18c79047615a203dc01b0032008c5c18b1300062dec0218b7f177e277c0028b3d194642cc4f388b513ba31ec67a81f11472037c2ca8b852cae218c5be862700f65a1477285f10e9e04ac38d8a2f02c617a428e847b03c603e4a9181fb0d0a091a021c01b0032000c0118b7b16262e0c021813901022f3c4f98ce3031d010e0118b7d0046000c5bd804313be063a043ca97025a4e32021c02300062decb04801b00462e0c5898005167a328c3798b851dca14d42f88cf501be50cc3e48a3903722e9c16581fc805718343b080e48047006400180df0b2a008c028807f00561ba4021882113be33b46518cf51a5a05b4672810712e22f3c3a988c11eae1ff408a808682db006c00c8003004601fc01586e9008620844ef8ced1a5a27745ed89e5183224b43358051173618e464b85b701fa137c5ca8d111ca643ac3c6845d037e4b745998f572572513c5a3868b03ae27148bc41078dd233b40028d2d16861ba40834087803205b43a4835a8087000c011807f00561ba409c888b008602042ac808682df36042c18714810f274476b8085803227ba021c01b06d6008a015c01b00322e341c980848047006c00180df0b2a00ac1328023008607c493c882113be33b46968087020e014c5ce4107803219ac41089df194625c467687490dfa0d6c66788450a62080c0c0817118dd0216ade8b8880870064011802b0006037c2ca80430dd219ac41089df19da328c67a8d2d018e021458f8005172e2f3c3798b490ea617c40b7830f145e1dcc2f48c450f42190459a8107002d05be00c86e91042277c6518bcf0ea600145a484390cd633b40638cf519ca23043fe820314ce252c197835d166a21cc0e7834d01131e8408340858f920994029c0190dd220844ee8c7b13ca30640bc89df2bc619ac6768ca3018e279c45a8053144e11bc03488a30091014e00c86e90cd601bc0bc8301011210f449589d7194d010e0018023171e014c4ef804280a700640018b15147a037c2ca8ca3000a25c4772915f167e2e1c3a387530be2014c5178773061e03940b7817f0f4217a440480791532190440d912b1afe2caa029c003162a1f2406f97bd0032328c4b88a3d1dca1d4c67288a911de014c4e088c112da33d421c9173000a251c67688210ffa27744f38ce3040631ec45a8a9f14ce0fbc236894b1f2e0cd41548629003220846e889dd010a31ec0a8822d0a0e17720bed31d166d031e00c8755108a0b24349406580321ba441089dd18f6279460c89df00ca10cc7ac40658032328c21886e90cd601bcaf18ac3148e3952021d7bd104100de30280338c5e062c0654023803600640018b8d0cd61ba45d18b1d149a00ac13280df104227944ee8c1918f605e403782c100462e6c6688c7f1a1a37440d7846b006600da011c01b0dd220844ee8c7b13ca30644ef8cf519da2c743e4802300861814317836900bd010e00c801b0cd61ba40378179163a293430988cd14ce252c1978335055e2aac5ac4023803619ac3748a4d0666080c01185f306be311c34a817d07f500ae11f802b00064c2c06f97b113be33b46518cf500860dbc5834043803200ac11f80032f62277c6518971261633b469689dd18f6279460c8cf5018e037c2ca8065010e13e40bc95e3160208248af812b0085021e1378b8880cb006400197b113be328c4b8930b19da34b44f388b513ba31ec4f28c19000a037c032808715e606e421c83ef0601019657e806522bd08fe01580032616037c5108b1f162a2bbc41089df13ca277467695e3183231ec81f8aa102e604ae00c882113ba31ec12f8953087a3d62063c02b00062c5c040823e8057006c00c8003171a19ac5d19491160a2c74526930b01be5ec432d89df13ca27744f38ced19ea32d460c8c7b116a40bc0bc806f058200ac5cd8cd1248a31fc6868cbf1ba2129c0d78aa5006d00ae00c801b171a2c14a48902f0a6619ac03781790e8e2c742ca87c900562d1c09586130c0a18bc06385e8825722ac4dc8759086a0c644d890c701c604ac13d402b803629340158fa9150d000e15d8003057a04e45bf82c306122082161c01b17061ebc03f89df000a09d459e42bd96fa0aee00c800300fe0aecade801b05762eec4ee8bdb000601fc16087af192e09d443880fd290a5d4215dc2bb00060b0c19580df00060aec1618701057a01fc3d281390ada222c0408b370dca369406785ad0b5e4b3c19388030f864552161c07f1042277c00282c317222d0c3d78274857b1f6c00c82bb000601fc06f882113be33b46518cf5057a2f3a161c1390ada2d0215ec08102720dbc58042bb8036000c1b58b9a805710b4469400380360064033802b00062e8cade8b84832f006c34d40038006065a15bc01b16b10a0e00d8019168e525c1274003803200ac3e480670656208453089df13ba) (ReplayFast.packedGroup 6 0x2e3c5a48b5b085e1bd42544059803217c401b812913a23f9c25489f313da27dc372893318f6318410483311a2a11840fd812505920ca4a54805f00b2422437a86ab0c5602fa164c61b187d0496198894518f619a433b93e105861aacadc85d51fd2345a05fc00513fe4e8405f88cc80bf047c2e2805e817f2594471842f0662426c2e480bf0a5e19cc2a14019806e04a434487c90032288458f81d7162a2c2c58686f508ca20846d789df13ce01a42fc802f994622d46f89210803300645c7818b16922d6c00286f51dad006601b802f053e063c03d83dd056e0cc437a882113be27744968c7b08b2094c84493a120d617540a78019119900be0178457000a0ca44ef882129521bd45a98059800a277c41086f50dee049402c402f93a200dc09485ad019e071492f8fe906c211844978c8f18f6251415d85d10b9e345c1648b3f145200bc59041c58f7a1efa043c5c1035d017e0028959066228c456e8465010d00de01b81290cea1c3c02f862f038a0ca416d8605221a17a20e2c1cf0f05017e8328eb505b500de01b862300be04a40e280d2806f00dc9cb841f006e438220fc05f025207163ae830f0cee18bc2f483ed0be2181c30587750a3a202415594d10f121e842b7841f0842117423f8a130c960bea02fc037038a00dc02f8263045609ac138863e873717c428f427183c600144ff8959085e0cc4145839b14f6119470283ef093a0bd43cb827080bf00dca6287c9006e017c4e8862f09ce2d0400289ff0d560ca47c784fe89cf1f2401b805f0c5e04a42738457000a277c41085592951017e31781d7035e017c13285c505f63e3c0dc44ff800a27fc49d83311fd2152c59582f50a0213fc3164559824a1bdc5788c6715ed153659f81c715e5152e00289ff12b24e841f784ea8a3f18bc3f285e7011e14742df811b28820462273c71d09cd0d4e1a981ae89cf1d7433b968f20ed131637b86f515e9129e31781a4880f02f4b08871d0d690ede6fe8a1e85f712d417d436d835e001459c43258696349c069431d84760c42182c61100f101f638e877f0c961ad403e42ad8c22183403c429d89ce3bb4b894209967e1bd459b412980061fe409480b70dca000c13181f7055a0a7410442ad8c460db4143429d80061532104c2ad052104a600180b70a9607da05bc0030c46098c0fb81e305c202dc14282dd0e921c4419289f313ea27b44fc89a5126636f44e58c7b116a101c104828705ee04a4058938d02ee1b1a104c00303c6098c14281f70e920c94170964b04061c444f68c7b13f222d44fa89cb080e246c18e84d908ca0a74b1d40b78006188c13181f7016e0824143830505221c5c1b6c0d30516078c3678310841302dc001828b03c607dc131862305c21f24104863f01be0d2c1db8291098a1d1c069867d0f3a1cf4209803d214a4b3c2d980cf094e364422e836c876f000c2a680b686431fa432f420b8d06147a05bc00304560a2c0f181f704c6188c17087c9041218fc06f80b70d46034a044c1cf0f42022491b944f002e16dc2b58c38816f188c0f1828b050e0bdc182832f07660c4454c86d3156e08f405b820b076e163c533889912520c848d089591946041c29f875312a50ede30280d884130cc4002846512b227fc1db91a104fa2adc1f78ac705de0824105864c816b0d7405a45578c560eda123c1a9048d152e2a5822a8a9b6274069454b8dd609ca092c005127612fc35d91e680330064092424f8032093a0d8c01903610ece00c83b28a8f006441e428d80320a3200dc01b0fa5150e00c882a8a7f0064672452f80321c7a281c0190a050f9e00d83e68a5b006cbae41878032061a293c01b2909030600d80c0803b006400e40078032001a11bc019046d149600d864886ab006c1aa45218032317a1d6c0190759144e00c899e8a230064559450f803231621cbc01b072d143600c8e868a0f00646ec4505803231fa280c01922d513fe00c8c8689eb0064bf944ed80323672275c019159d01be00c806e8473006411c44e98032589a272c01b19a1138600c8d1e89b30064b4244cd803646c2265c0191f49132600c980c898b006442f44c380364f1a25ec01b21d512d600d8c26896700647c6434980360d22258c01b315912ae00c855c8953006465344a7803648fa24fc01b0bd90e0600c8380891b006cc1f44898036476223ec019304111e600c917c88e7006cbd244618032404222cc01b0cc9115600d973a88a70064ad4445180323702227c01b1c61113600d84728897006cb9f4449803649e2220c01b28d510de00d96ca886b0064aea442d80324ef2034c01900d10bee00d82fa885700646214425803248b2205c01b2671102600c958e85bb006c16e43fd8036507216cc01b05b10fee00c8dd087f3006ca7143f7803240b21f2c019286d0f7600d9496878b006ca1243bf803651b21dec01914e50ebe00c9186875700648bc43938032416a1c5c01924610dbe00c91ee86d7006c8bf43698032298a1b1c019141900c600c803086bf00648c6435d803211e21adc019144d0d3600c90b2866b00647e1431b80324312184c019179d0be600c8dee85eb006466942ed80323faa173c01911a90b2600c88188587006446842bd8032252a15dc0191e110abe00c8d348553006467b429f8036293213ec01910c909be00d829e848f00642eb423f8032))) (q (q (ReplayFast.packedGroup 6 0x3064313845d0dde17140dc8113074a34ac2de408b8116007c1bf8129003228842008b1516323fe458788210322141423689df13ca277465189cb183231ec23c838b14ee2304154806f0956241c1204129803e06dc0ab812913be27944ee89e719c6328c4e58c7b116a0d341918a3d16c22bf4163843907de11e409f831f0e1229dc40682a90fb90c8e4ef8ca3069a279c45a89dd18f6279460c89cb19ea0dfc3c586ef0a0a10e437983090c8a14d40c68a7707160aa403791210645055e0db801f02ae2efca544157836e007c4ef800506662cfc0ab94fa8667277c651834d13ce22d44ee8c7b13ca306467a826506fe1bbc28284390de60c243228535031a29dc1c5806f064715a488a41b781ea007e00c801f07ce063c0d080030a0a0b241ee401f8116006400f844916322c5458b850508ca2ea4585418d88720fbc26c878b0dde04ac0c68a2f063e11ea0c6c12b145e0e5440a8333078e01bc75e401f8782000c00c826f0646007cbdb818d10424d6c4ef8077194615940db43238782000c00c826f2f6e0634410935b13be277403b8ca318f6159419181b7836e17c43794325864a18fa05ec019096a02f21b3c019162a364c2828b18869f006418ed56f058d007e0018f8f178215c4089872127c6333400f831c864700647c78bc10c4e15c4265834b07ad0c8631c81cf289d0c7600c82551f050c4e48c83f685f718bc3ba87d70fdd0a0e3898283089e0eda16dc01916862d5400289df1042171c372815f15ce5dc41a742c997520b02162c4750aad0a7638993c9104d0a0e353851d1bf90816197800508e20bb20f3ca61048a26ba0e8c5c5035d06ce63d827c833f18bc7c741958ea21f64162810682ef2ea4001416985561dd2014c0270052330c512415397522e5a09fc34d08f210944b6412995222efc57e4125967e00144ef80fba1f2208207ac0190739038e8828ae681b30b0474a86771f6220b2064cba90069031621f8e650596041a05ec18f012f14140d040198032004404b815304c5025e00c808b802203ecbed405999463f6c02c40198116006203ec1cf01e901661b68b0e803304a400c803700b201f4194401388fe004a03ec63b012e1c3c33a81d10222209c2de93c900ae00fc0f3813f25362ae40ca83210cc10166094870f0fe219d43d3801728b23c743e191a905fe04a4387867500b21dc426a8f8280b304a4024c70f100a0fd46fd40378e1e19d4bb880370c7616e40d992832a8a1c3c33a8fbd05924a8201bcd970e1e1fc478e87a72ee219d406280c926a616b42dc864f1b71006601b812900320124131862301a619dc3ae959f04560a2c0f1923700b209ac2c486d3050e073cacf87a1002e125c39e808f0a324dfa02cc28b03c62134143831d01b20a4430b861b0c95012601b8129009218ec03e8b8f03162c7c21c8b5b0dea208425489df0be217d467a8b6b0f7e016203ec07d298a01f4a54807d0092006401b8353024a131441089df19461a340bb80e3033e02f2092c283065101f602480190252073c03e81d7162a2c346c986f51042277463d8ee1162e1e2433b875d092e104c0b4407d8092073c094807d147a063caac8b2b058e0cbc54c8dbd19c62adc1c480cf104207ec07e85ad0dca4f8c164407d8092073c09480370d121f2403e84c505f620844ef8ce3194633d429f84390de60c2432285f10bf222242d68ba715e2033c102836680fb01240e7812900fa04940b642098b8a082205ec097023611fc7a64049806e04a40248b8f03162c7c21c8b5b0dea208425489df0be217d467a8b6b038a01662d680cf093d012600c8049161a454409480bd162d012601b81290092016451e818f16a22bf421c90450e1a12a467185f10bea0b1c5b081c52ab101660248019006e04a402c82b7010e02f4160405980b20ca4262882113be33d46518ce3017a10e437986450be20b1c0e29568817b1d743d080bd092e05a69a9935b081e609202cc11f00b2038c2fa8439095217046a1405986f20ae402c843902d21bd441084a913be27742fc8cf518f61914274812a817b19dc3d0841280b30de405e834b17823e3c08981c51a4e0f6c91b864f0ca20c8a024c04916a24eec094807d2951012600c803702520a7415b86f51042277c4ee89e719ea31ec45a84e90c26097c479892500b209943e4811f02ae01f425a81fd035e01241978fc903990a761418329050604a414e8125824a171c0b4ca2d164611ac21c816919c6036418888210be21aec509412588722b6c50c8ad70dea049406c429d838a185c30d864b2b724f82141c12902ae01f40bb85890b8228b43698b2282ef2d2c0bb86f51d6501f638e8407053a185c30d84d100f909c609589b30a6614a447583af0b4d082637b8ad281c728c457b84390dee071c25489df13ba279c2fc8cf518f622d4274861301c604aa0bbca3111122c920b6c1b90b8e0ada092c5f1095102fe0a78bfe80b3171c0dc4019806e04a400c81e30516098c311822b0c7e0cc4002842f12b227fc0b6827108ca41ac3098e0504d62a5c55b938d0936285c06980cf03f605dc1898ac712a61d749a982e50bf20a6c6594019806e00640c5805903ad017e7d480e480b3063c15b86f500f620844ef89dd19ea24b463d93a121120a0c3098cb0803300642f88059162a2c2c58686f51b5d016600c85f100b2) (ReplayFast.packedGroup 6 0x3a43838709003621c406240e9803612a42fa887116d5037e04e802100be0f04001801b0032217406b87090e0e031406ec15f01935f4c5de8e67254d027607a80218782000c00d80190042027406489df1042057c38392a702162d6a064c00501ba03240a940dd80362d245a088b102164f4204ec021003600644388b9c80430f04001801b00be006404e80d702be1c1cbe98bbd254e1e2422e8e671dc2008459b40d788720f0441084a913be27744f385fb194633d463d88b5069a19141f780bd89b2079a04ec01b003202740af83a301c5027600c8a4510ba09bc1e0801b0872208425489df19c617c400282c7168611742d6834b0332059c2d5405f80a2006c1e080030cea017c04e80bd0e121c1c42680c59696035c0628b0681af006c1d1938e818b0064c6740bd80be03d204ec05f00360f0400186751042277c002884d033e638202fc0510782000c00d801900be057c042c4db254e0c5c1c88c0480bf006c1e08003059e165402884390032208425489df19c633d400280850c8a2d0c5a4874f0ea20b1ca498c05145e0cb41ca401b8032006c02880e900be004404e81e305160b84142822b050e0cbc05e80df04d61a2434685f50a5e27cc4fa89f908a6138433886731b7a272c45a80d701ba226444d88fb11c2041409286b9070e031455641258ce604a410786d1024a0d8a094d289245204963c68466820b1d3c3a88630817b02741158019050a04a400d809d017a041439a80d2820b006c074805f013a0a1c0f1863f000a24ec8cd925a817b006c074805f013a0a1c197822b00320a140f182e10516004402881f7192e19ac3a4871101fa27cc4fa8dbd1b5a445c17389cb1ab2080c2c8858f2966226c233409d813a02f41a9409d817a017c008801b01d2014400c8439013a05ec5c4409d803603a421c80bd00be0044001868900a204143779301048a12a44ef89e513ba279c2fa85fb194633d44e58c1917b622d45188b25069a0c248e183a9065e007c04e84b30bd608ec9614105817a006c074843900be00440288019148a2d94597868d0bea171419789f30952114c2978dbd01ae19c433986b911360e1c55688e1018b11a408240bd817a006c074805f0022000c062842300f61cd416040c580be004405e81fd031e006c074832f003206843778c1f0582017c00880bd03fa063c00d80e9065e00640d0930113ba2f6c28b805113be12cc4968cf5053e000c39a807b0a4e0dac12780b1047a0f4205ec0c521f2006c074805f017a2cac19784390022046a04ec569013902f602f8011017a000c00d80e90872031498089df19ea328c184874707c600a44f388b50dde12a40288245069a007c4f28c19139617ec3448735103a2cb43348e65197e0272062c0192f6e006c074801900be2cbc1978a4508720044001868900a25044254839513be17e46518309018a2e9a05ec05f017a049451e8b2b167e43e45364125817a017c92f801b01d210e400886ef023712a4841941e817b017c008801b017a03a206cc5f90bf6254c5378312819f19ac97082c313d9017e02f801b01a618e464b811b2572081a02fc01b027e03a4160863900be1084211807b09020d2c95684191b32366a02fc01b003204fc0d0818f0dde03a498082c10c72279460c83c10006017c03d848106964ab406c812480bf006400d813f0342063c37780e92602014406781af0b120b044f289cb13be24b467a829f0782000c34483310756355412984b30b8a0d840dc80d707d2017c0ef413f803603a421c80cf0782014409f817702f72d842fa90f9095105de09f801b01d210e406783c100a21bbc98082450952277c4f289e70bea328c02c8c19116a28c41a68309090200d41a58639003e21fc092cd9b1c5a046c1188914819f006c07483c10006032400c8125031e068403d86ef08460cc460f80cf0b5e134444e82c0824b006c07483c10006032409f8125027e006c07484390782000c06480192602277c0428639192e1d1c0e7825b2b72366c0fa413f803603a41e08003019202f600c8b43000a277c045401b8032006c0f1828b04c60b84142822b0c460b743c580bd00220a1c17b832f0da62a6418884bf04fa284c55b859d0462034c31f8c410be207ec135825d0b4a5842094c6f104e503eeb2a85e6817b006c3118019050a08ac3c582dd017a27fc7028324817b098c0f180050649006e00c801b0022000c34480bd03162c7c5c78b9d14a22cd4377930108720cbc4ef89e513ba279c27b84a91cca0e5465189cb18322f6c45a834d0612145c3a7801f118225b474988ff1366083c11d8eef224102f609480fb0036004405e836700061a2409f8a3d16c22cacaac832f02af222454c85c5126636f406b82591ab2018c4ab413f887200443c586ef26020644282813f07f612a44ef89e508d611b42fe85ff194633d44e58c19144a23044b689ab061223fc52f86c1224212e488a40fb8252165400d8011017a0d9c09f8a3d1656222467180fa827f10e400886ef2602064428284a913be27944ee89e708d6328c60c8c7b116a28940c6874f061104a600d8011017a0d9c00c8a45069e338c045d7b71041006e00d8b8f082200645ce8b1f03164c044ef8b97000a05dc5a4401fac3a0f3c0bd896c8037006400f808b031e13940d7801b07ce00640d0850507ba0d2c0eb930113ca)) (q (ReplayFast.packedGroup 6 0x1ba441089e51832277463d8aa113be33b465180c71a5a578c02c8b390256067ca0a40858a92576203fc66b0dd220844ef8ced2ba2141c2fa805e80cf1d1c04087a1100d017e374882113be33b43358ca3018e27742838107260e10cc63784c112a6166c146405980b2017c0c7807b0316039403381fd07f25652033c01b02d9017e02c930b104227745ed805f238a017c02c930b1042277c6768d2d13ba2f6c63d892d19460aec03f8067000e2cac4df84290ba239ca03fc2bb0c4e050a02fc0590036069c0148059261620844ef8ced1a5a279c45a89dd18f6328c033842900be36ba033d30b13be33b469689dd18f6279460c8b3f15e62cf4af18aa1207e04aa014c605005216b202cc059031e062c096866b0dd201ec14f882113be27944ee8c1918f62f6c9d0806f00ce07f419b8f0723ce0d7415e823d044d019e001812d0dd220844f28c190cd6277463d806f00f64e844f388b52f66018c132952d08420f740b183ef0a0a126c15c8de280c7000c10f8215259e0dda003c2c500ca4224594869f066e11c48f38007096603fa02cc05902e65ef400282651042277c4ee8ced194624b46968063171e2e1433580c7085232dc2f885fb0bf216ac25d86950bbe0cf428681db0ba605e2031c9e7116a277463d89df194610a465b805fa422119424d849d0bf617e4901896d06d101661328010805318bc0e794390bd1009e21e84a88043183427d87d68037000c10093128033000c1e983431dfa2074838909f108e046438c80cd0312058a008c52d167e28a45a48b3d0f92014a002c3570007006c0018263000a04dc0084005800a006c014867500060084311863910150016001863f04c6078c002895900320a14013828708be3dbc14880290036000c01086230f761c4c0138c9700720154bb880170512013c10b92828053000c014863f04c6006414281e303ee132414880270042188c00d8c970c7200e413a934f0b6e044436586d705120a5a014c0190656000c010862300a2078c00c828503ee1d240138287275e053c131871113e624cc4fc88b51aae0b5417081f913da2514129845f018636f44d2832f06be132400d86b70d8e23d448281cd0f0204841c240278006008431188710035008642e800304c60a2c0f1801b0d6e0084014828705ee0cbc18882c7156e08c449982690522009c34493b504b21e240d989568053000c00c8021050a009c01482910e1609ca013c0190655008642e801900060a14131828b03c6006c35b8021050e0bdc05b832f15320b1c34489331b7a09644ac8957194631ec18486f3069a136417a835d0e9e05fc4d7402180060084014829100b2009c31f40598032000c142826303c60014b4640298036006442e8084804f0b3c00d402190ba02da001c01b022e000c00c8b1900421c1c58640218006006458c802115de0c7c03f8b1f1042277463d84d913ce22d40eb8a210052364c034928905ea08b4250835b004d00a641089dd18f6279c45a800300422bbc02c801b151a00a202cc00300fe2c7c00c8b1903ae1e14ae089d110c24eca014c003162d008600d8003003201fc033871316322c7c41089dd18f613644f388b503ae28840108d931dc201a494482f5045a1e24928814710624dbc0cd802783ce18b2010c00300fe2c7c00d97d301921e24ae0400380420d4c02c80270782000c010801b0052062c04d805080b3008401381fd065e0f0400c81a10006006c15b87071042279c45a89dd17b6277c4968cf50d121adc03d852706d6108c8a78d5505e205c2014c01b0042009c0fe83c10032068400182b70e0e20844ee8bdb18f621742358bab04fa08c43c482c10ae64ed435383be804f00841e080030032068415b87071042277463d801b004e21c40c540278592006c00c807b088237a4702402180be0f04001801b0032018c01380210e0e057c5ad8b4b0f76171414e8ada8043009c00d805f004210e41e08003104212a44ef8ca306121d1c01480510bea01645b187af224e125c609812680531d1c2f8801b00322dac0388b970bea09b2013c06300be00841e080030d12006c35b80270e0e2d2c5918a2d065e11ac0ab4027804e018c01084390782000c344801b0d6e208425480d713be279c2f88ca319ea22d4184802904b21d1c1368b2c80c703d402fc3c10006008400d809d00be026c05880630782008421c8b5b166a1c1c197811a8163027402f80630782000c010801b00322e7404dc735143e026c2688dfd0a4616aa04ec06300360f040018021003201c404e80b10dca057c38387bb16462cdc02a800508be0a24027893b244e4d7a058c0210782497c21c811a813b0f0416d801a80e32e745288b5b166a2d243838a6c80c70f04001801b00421a2435b8019004e017c04e815f04ca018c3838b23145a0cbc2358311058e2adc0ec893302b2255c12c406390ba008421c83c100061a2400d86b700322914ab78b2f058e0cbc54c8311126636f4038928d1ab202c44ab812300c5027642e80210782006441080d719c6291418e405f8782000c00d843900320a0c6cb815f065a53442548c1f09a2464a013c0210782017c01387071646081459b40278042497c42e8fe908720f044108c1f19c6009c163405f80322cbc1028b428043017c21c83c10006006c00c802101be03a406e809d078210e402f802101be) (ReplayFast.packedGroup 6 0x7c459f900108e5016e003801103e220844ef8ca3085a17c402f817d13be328c002805a80bf478c001405d9686490c597405b8206484202cc821194a0f92023cdaf16850046003813900220b02016c3371e6e0e24080894e8023001c016801101360164445805b0dca18e4245804680b70044003888b00b65174a56880080b7026c02cc003111602b43d54011800600440168007111618e402d85b700b25ecc245877f0efa4d6a02dc007027201445a08fef1b5d0166445816f00f9011e00183290b6e5ecc3bf978a8023011c01680070c72004402c94a9000e014422b83eb15ee2c94a92959480b3000c111871d07be02a402b85b6808f1a74003402fa7aa000a016d7bd1dae001c09c8ca301025392008c00307fe222c31c8bb30b6e122c66640078022063c0c583dd012e00441a980030022001c01680031b6605b2016c2d91a460b02008c007002200b40178b8f14a22d245ce8b970dde2efc33b8a6d1b5e277c59a85f10bea328c5b592110e8e02c40018db3044658dc06086b2805f00b4008802f147a2cfc5c48a6b011500be052802d80060044003802d171e2d24037802f16d617d46d786e50dee02dc583402f800629443e48689193a2c1c37b81c71b5e277c4f285f90bf6328c65a92111b662bb45ad8047174e0c64165827a805b0044003802f1fd200b459f8b2b066e2d445c380030f92348c0d88afd13ba4112016c02f1fd20044003805d00b610a402c802d104203144f686d480b3000c21487c90d12348c02c81c715e22bdc19b8fdb050227b202ec003005e3fa4008800700b6017401688210dca03144f69211196e1d1c2f886790cf6088202ec0030d12348c04d882100be27945128a2d143a32d4698405b9682000c0178b2114523fa400880071a461534579809b166e277481e8083139a31ec40a881706720cec1c087970c262aaa017c0030022001c0178b3f00b62d842fa8daf0dca171405b853b15c5016e0018c9d013636bc2f881c4805f0044003802f00ba016c0168821038e1b9457f80b78006088cb1b82290651016e001800700ba2ce402d82232c6e1c74114941480bb000c0178011000e32745a0802d098a2082016c46513be27744f3802d194631ec45a9211196e422416293a1240614d4b96402f80061f2400880070d1219dc3ae8d23005e016c02c8821038e1b9457b86af0b8a0804569405988ca10a44ef89e7005a328c45a8fdb242232dc518805880b700445148b390a9a2bcc2fa858913be277467186f70952141c4c28c7b087610f4844861309d204ac46180990a6623bc3968150805f000c00387c900221a240d5882113be27746518c7b2112184c27488ab137200bc061921100b601743ab402f80062cdc6d9931c8023001c00880b7171e29445a48b9d0dde29b40178b34816f004405b80c9147a2cfc5958b892f6e29b2064c011014b02dc7f480070d1214145a18a452f6e017a008c003000e00445c78b49005e01be59a8fe9066e40f45838d23172d00be03f8b968053118c8fd4011814a2e1c00180a5016e00a45b08fe90f92001c3448d2315fa01bc59f8a3d13da255c4df801124223b3c01740a58052029420d40c598f62f6c23e86bb168203dc59640a5800602dc7f480070cee1d740528a0119c606ac41040a58c5e11f415d82f50f121e5c23b873f0e7a18b428a851b0336005c99382a50eea029403c40b7800e02dc03f8b86816f001c03f80b70dea2d4a05bc0070d12524c05b40298052000a061c46500bd02de5a08a4100bd01fe33b807e8163000cbd982551c4d00a630291e3005102761f08b00813713145a8870d15f90216279807e805318bc0148605034901fe4f0800280cb1e2c0ca4061867e226202fc505104236bc4ef89e7005a328c45a921100b3480c017c535174d00b62328068802317fc21986fe800f00b402c805f1fd2001c5bd8b85167a28e45af97bd005d001e016805f1fd201640038b8f16d62d2459a866b0dd210a419b852f1042277c4ee89e700d233b4651892d00622f6c45a80c702e208fc0f08f36800f00b402f8fe900b200440038a3d0135001e016805f00223fa402c86e91042277c4f289dd19da306463d8bdb1a5a2a84003806500c100467f48b3f14522c8437480111042580411d808313be27944ee80690386306463d8bdb060206b43b7405f805a01640c7807b031604b40d781fd0cd61ba419b882113be277415e858908e20cdc63d8bdb00be3c1a037cb3f165611c419b8c7b17b6172c02fc50105ea017a030cb251e860cdc1ae84ea80bf0d74316402d80be04b40c786e900b206bc0c5807b1042277c67683dd005a1234983402d800a04b40c786e91042277463d85050cd6279460c806f2742279c45a89df130a33b40d7829f240601fc2c482c504be143415e89b311ae26d419f889b0eb213040308531005901fe0cf832880bf000c02c805f16f62e1459e8a3929b62d7c0178085261500be28288211b5e277c4f380690bfa00ba02fc05900be2e3c5b58a5116921ba403f8daf0e8e02043a485f10bea147c5ce405f80b2017c51e8b3f1e46026e5b097bd00cb10a44108daf13be27744f380690bfa328c63d88b5086241ac70283ef1d62126a02fc0590dd213e441089df19da578c696809b00ca067c02f808109260194374882113be578c02f87470a3e17c46d7409b8cd6)))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc5b58b5f01b20bca00ac5ef0005000603383290006000403381412b8e006400a840c80cf006400080f70e4a4d54001404180060d0c04340198002006402087248033000c00083a701ee05041a18067003258dcb4483c50326473c26a8faf0819019e001800101ee05041d38019044658dcb44840b077203cc02780eb1ad6058a00cc003000203dc0a0801900ce03ee1e684c281ef03dc00080df00f503de00180f113d2000406f91e326a6185c70c8e6d08b5037e2a4800281bb1bbc9b140d9a61e2bda065c7e70f62146c52c40b78c5e02dc30387d6819310dc2e080c189622d6a05bc4dd05a6037a04bc44b0776130a04ac6270ff5022e0888eb52b5e1e9c77d40879ef60c2c1ac8e5d022632a406e4067a6ea4da402383592801006600080191fd205940008725028201c4033807b876a393a033c003021227a407891e31766460c9a984ad0b6e0c9c70c86270c76194432780672ecd01c61da81fc8033000400c95c7007300e400140198032000c2a4832880db000c1a18109039e5ecc031837502c60c9c95d8249046901a61e580e48083000c00095c700730c2c6d48e5d1f1d0066001834300020064206801f8212000a003c69316f90006020801f0002001c15b80030cea1fd42e081af0a4a325c01c863910020de426895af013e089415092628083001c000801f00060adc2e085c7035e06e429280f123c618e48529353013e0b0497a8be0803f000403d8007031601040d0801f00d207f41fc80cb056e1c1c0c58e15056e1c1c41090df04fa1e2415b89dd19c62f6c8f38231276a039418f85c7003901a6003800100d60b02023c00307a609449b483a30ae6013c14a811880830004003801f012a0b0200fc001056e021c001800100f6062c09682b70e0220844ee8c7b20d6189c00385b709de542c0b54001800a0104003804700a2022c00080fb13be328c00f8747027a028420d40018006022c0208007016e00040838e570006011c003804101863cbc06c4001800a000c0458007008e01440208747027a121406c8b2d02be303c5a0845f066e20842148daf00d2277c4ee89e7194624b45ed88b5208605c411f8ab51e6e174c000806d0586254c48c9096808f01040038071011603ec4ef8ca30182025c7ed94d50006001c0208071011603ec4ef8ca30182025c2fa81150e8e12140af8047130a162449f80f68183001c065804081170104003870f0115007e00f81148117000c33a93cf20c901c6038808b000e0104061815f0a0e17c406040c38932000a052c61303cd01c6001808b0082001c3a3848502be20844f388b513ba2f6c63d8ce3014a1fd408f863307aa3fa403880c9018611f491087cf0039022e0018041000e1c3c0458fff257902960018041000e03fc05280b793e6338c410849902bd029605b80a5172e395c75440b78006001c02080ff014a1d1c242815f1042277c6518f150be2000c8f187f4814b000c02080a5016e44e2052c003000e010405280d709a207a207fc003000e0104387808b1ffe01e405bc0f3016d03ee001867510421b940af83290dce088c02b40cb80064f3c06540f794d6115a050c0a1000503a6823817081b31ebc07440d780065e346a683050b6102de30885ac812b1c3c04589fb1fda0252048c7a5021621f2020c0910836000c003950b00821b94bb8816a8083000c003950b0122020428385f10b5a478c0b5862509de0d0c020409181ae001c3d78091065620844ef8ca3085a17c4496867d10e2195405b80d92422115a06cc4cd0b55035e04880d7065620844ef8ca3085a17c42fa80c1012f28c404b40c18006478c2d680c10b5501862fd85f912a6018406c40918272035c07b80910fb6115c07d83eb16d503ee06b80910fb620844ef8ca301ee115c90889e7116a277463d87c9000e1adc65b82c50bea2104ae1846520d6126c2b082ef06190246048800681ef000c003879d01225ecc76280e881eb000c3ce867d00725ecc0e78ec50f3e13bca7f816a8193001c35b8b9d01922d0a074c0030cfa542c673873f0a1635ec2b940d781ae0cac41089df194610b42f8805104de18bc07d40c981922cba06fc0030cfa54ca06ec0031b52396412b8d012e3e528206bc0c5000d032619b84710a020d741de40c580061e7433e806b1e06142c2b987c30a3a1c5c6bd8c368187122432940b78e8e494c42087490e7e549c597829b066e05c204bcb6b012e2ce2056c9310a0d029633e80770c1a06f204bca6b16c9022e00186752dcd007e2fa97c0800f007c003816c8023052c2fb84271e09001e0088007003e0adc043805b800618e40788c971766478c2db9353095a185c8c195af09ae042497a82552efd007e02d832900225edc003805100b620844ef8ca3003e17d44cd407d8006152412a853a803f000c00386390022016cbdb839d1042279c45a89e51396277c65197eb003e152457b401f80fa001c0288709048a016c5b08a3116724844214831f1b5e42d400f84a30be2454c890407d80b60044003805117122d9437b85f5008d01764b688b880b70044003805b2f6e20844ef8ca300ba000c64b97b326b601dc2b2806f1e2a17c42a7839680df21d4001405d8006016c4f480112f6e20844ef8ca323c602c4bc1405b8022001c0f8882113be27746518bdb085a17c402d865500be01743a492e10022) (ReplayFast.packedGroup 6 0x1a44a7094b304f213f418d421f833e003c0f88013021608741328201022a27cc671868f0b8250445914201801e07c42fa85f90bf628c45b28b2516be1a3c5f58b61076a277c4f289dd1af233b465189cb18322f6c06394b312da05fc23387e0833f087400780c9873a1d244bc4013843a003c0008121010a051c7bd811303f2004c2408d01246e16f427880c882170004317810d0002003c100819f00a207c4225810b076a141a085c00f033e014422581f104de18bc00081210be203643b986610cba074c29b8563027e01e400b82a3082e4fbca0889dd18f6042caba8b9682170b5c08585a484030144090874707fa0bec155811b040215ba10ec00f00020484078801f0b5a16bc9a985f10c2e046c0bd815f03622534056813307f9076602481d8815b003c39280ac81df1834308815f021e01e2070c179055a03ba004c00901c10806342841c801f003c2b680008007080400142198c4a000a002c0050ffd01360268002842f154c001409f813e000a10acd4d0005083e14c8002841b211c0014207852a000a102c7230005080e13b800283f30c2c0014103800a040a0e0c1c1000505ae0b5800281a3034400141f59a46000a0f7c541000507a6bea8002815302a400141e789c6000a0f0d09f0005077ec27800283b3195c00141d799f2000a0e7cc9100050736a858002838f386400141c38732000a0decdb3000506eeb718002836f185400141b39286000a0d8c887000506be53c8002835b37d400141ab8aa2000a0d3ca11000503ae0758002834b12bc00141a3a626000a0ced71f000506668c18002832b36a40014193af66000a0c8d68100050636c5980028313121400141858fea000a0bfc0050bbd05f6b27800282f74bd400141798b76000a0bbd6e9000505be9f6800282db3b6c00141699f5e000a0b2d2130005058e674800282bf50bc0014159857e000a0abd35d0005054e9ed800282a34da4001414ba6ea000a0a3ce590005050e0028442827f4724001413da396000a09bc005068104ae781800281e703cc00140f181e2000a094c3430005049e1ba8002824b0014106412386f6000a090c3450005038600280e082371114001411986e6000a08bc3710005043e1128002821708640014105843e000a076c2230005025610a800281170f4c001408587aa000a024c3df000500ee0408fef0a41003e0078001007600be0518352801f000401d800f16b617040518b6a801f000c0008345007600bc01f800f0dca012404d400f800600041a2803b005e00fc007870f0093021404a968100061c3c33a8345005e318c36e88270116561cb8f87a905fe06143bf8048812b000c33a870f2dce03c49a9408580061c3c33a834507aa1e6c5fe8771012a1eb2007c003001e00041a2803b005e1a243e4808501461c9441089dd17b631ec4f28c19016628c457b8b4b164a2d8406a861305d208ec1198c09102a0cec1e140a3800603c45d9837909a6566a042c00300020d1401d802f07aa13cc3cd8db30ee218541008e59002655840f7848f21c1003e00180010076021433a870f2dce03b47de8dfb043a04243ba9477001e028c1f9876a81db000c3ae877f088e05740768347224902160018001068a00ec01780850e4a20844ee8c7b020a09f43c4810b15fe2e1c116827d05ea1e5c596862d035a020a085c67708260bea082c00108ba55a40018345061e44ac17d4085810a000a017c00307be088c054802e81ff07340d1819d0669026600285f50b1200041f889df19c626146518947013103de57b86f716c102ce002882113be251c651898519c6047c00083f10b1217d404cc93f25323f6c166838b174e026429985290b4e0ebc0598f6c80d320844ef8ca30716277463d861325323f6c16685890bea261449f894700020fc42369559211209c201ec775001d00ee01e8353000600f4096803b00d2039484c89dd18f6062c00080f1007e03dc25a827d0b5a1e245d993530c2e47b420982c081ef000c1ea900e807b042c9cb8003021600ec3ed81050e4a20844f388b513ba31ec4f28c1913be328c00080ff021e12a4283850f08421d1c16680f70cfa1e7401e8ddf30ee20a207bc97919da34b4a54861301ed043e08f85f50bf617e45188b5f164a57ac30988a912a611ac15788f704fa07342c640ff80061f6c392882113be328c000810f01fe12a2087c0010be2003c20d410b800600ec3ed81050e4a20844ef8ca3000203c402f8003068a17c4967850f088a4bd4b2782ab286262a42b7816b096e3222084c0030c0a478a082c03b007e041400183d5021e3964089830b02110416001810507aa00041a286151ef6044c1858013246e16f40478c351872106a084c2571fca625a082c00301e24c4c44382df26a503fe2878421061e03fc007c003068a0c3c00740ff82d262ca07bc43d0601025623f97868077000c0008345007604241a9403b800603dc000834502124e5c0018001068a042407f86e52f7a00ec0dd85f50b820b8c5918081012a49ea07fc00301be00041a2810904ca1f2403d80ff05c6106a07fc9791042277c67694a91a5a014a07bc003000203dc1a28109083503de00183451db60c3c3ba800f801e075428a8c8081b318bc2f34087800600041a2801e8077000c1ef8001068a1b94bde8edf04a200ec9114067800608541a840199462)) (q (ReplayFast.packedGroup 6 0x3c0dc83cd1776279460c800103161414686845d096a08c416081210af20e9202cc007058200040908c05000e04e400781b9031e0f3441089dd18f60164072800f03720f340c5812d00ce07f425a82af0476020c3138ea31cb50166000816d259e04e40c58089096a16ac0c9827d1d8a1e2424b801c80a719f40908095049609fa026c00f00020484027803b8e2e5dc40c9816b00c6092c34088311a76084c1499237259e1fac3f6865c804f17ec013401983be0002003c007002f003c8684013824206b410c81cd0cfe03e407040078002077c00b80510026003c0008121007600640408e35006a3ca402c97b10a4210844ef85f519da2d8c0ac81fb000d006601d801700a2004c00780192b8e5ec44ef89e519da328c4e58c191a5a032429085f516ca2b745af8b6115ee52cc2e384f48097048440e85ad0d06078200cc0130076005c00795c72f62277c4f28ced1946272c696804b009a2b8457d8b7b16fe171c00c8d86809b0004090881d0cd20172025c001001e048440e81030d061a1464b82b502dd00ee00b80510026003c0008139006a3ca401d801702720204009800f000200d479497b113be328c083842102420564026910d192d005e00b804b1c6a0204009800f2b8e014a025c04b001e130c2e380c08097005c00080130242064c762806713aa012c2f885ad0b56007434285a50566567c08c98a880cf000402ac12120e23bf40b5404b8026003c15a95c70002048429084a90e8e108410691c1315225340ac401d83ce01e415581328027004c00bc00f0651004e00e8013002e003c00080350282141c2f886390ada16b405792da802f0004090881d001e005c341814103c240c42834013803a003c009804b1c6a03ec029c05d16f9012e009800f0002005c225809700962dfc5bd80531709012e000801d001e004c00b80970a0e17c441089df1946041c0c08ced1a5a165413280550bf2012a02acca3020e10842f8800104ca04840ea80551d3a0ac433495810e8a07042f282d6802700740098e3516fa003c206805d8a0e20842f889df02c216aa02acca3020e06046768693018e14c40bf88a90b26077415e4013803a09940078001002e004ca0d814113be27742838ced194631ec2fc85fb020e01545bd8b852112184c27497be80ab141c2fd85f90be2012e8008004803b00743a48b7b0f9202040078001002e012c22580972e6a014e2358504803b020400e804b8002003c0908103103a00be34181e126a6325c015d10d02f10076040801d17122dfcb9a8a45001e099400080170fe6014a00ec081003a003c000801702810076000808102da04840158075005e12a4210801c805f02043a385f103ce16ac85291cc805701e40799352803b4d4c03181270002048408b820e802f04840458067109a15e4341820d073e07842024013824205b4015830f027e01e474e822e801f0004090800f0026068400e844d002e1c240ec80e4803b0074009802f00010076009804b00e2003c0d0882113be27944ee89e719c633b44e58c7b116a0174072807d08aa38943c485550026003c0d0831f025a01c408f8001010e007431c887f08ba120c03d8055031d01ee00780130342283c711852b00f500760c584b509b20072043c1fd00a2062c25a84d9055e12841ad862c80fb004c02e80e5001e012c038882113ce22d44f28c19025a07f40d080010e8e0ff43a5874d00f6117425a808700fa063a043d127023901f633584bd131101ee009800f03420c7c14f800107e24ecc8bb814280bb00040098121003e0d4a025c013009606f41a9404b8096004c1a9404b8002068c0d8811b010e1cdc0a340198f1a13d200bc00f2f6d004e00081210026365c00797b70002003c009807d0032028c02587250a0e20842f889df1946041c21080170bea2d8c33b81ac802f0484028862f002e03642f4826f0cc214f40ae81bb00f204ec0878122809700640008013014604840f48421020e27cc67194111c9d006600c8013004700040908d968033003c00c802301ba0272011c0190002004c051800f04aa064401181d70c7222fa011c001001e004c03e80a3073a0064392882113ba2f6c63d80230b822c945b0841516d5008e000800f00261d1c03e8017023e028c00c8725004612a441089e5196a01742c489df130a24fc4f388b5128e0b3403d874f014e10f446088a9117623dc02580ff2db602945c78d8f160d029641089dd18f60292053c82113ba31ec59a843d0c2602f203dc00f00261a240598b9c80bb0b345188b65164a2bdc5b0843d0e9e01746c740238e4a003c08f85f50bf217ec4208a3116ca2c9457b840328221d4418f89e7115222d447b80228033000400987470146048402480ed037602a40b186b3099e51dc0ce91cd0835005e09080510c5e09bc00b86070eea04fc0dd810f1c02057cc548135039e0a9c2de86b3095a067200bc62f024203642f487730cc219740ae85370ac604fc0dd8079002e04ec08782a302fa0b92009c00f0002087408580130402067c03d80ad0bea2d94053801880f7067c009821d001e0cac10f807b0a0d087e085821d001e08041ce8265002600042fa8a31164a2d7c1da8243014e2daa100c0130216087400781f1033e087c39280ad104217d410089df13ca28c45b28b5f17d62d8418f8ced1946272c65a8c191c4a) (ReplayFast.packedGroup 6 0x36c0c185c3017607ac09b402da1121e5450089ff1b5a251c07386c0803700040fb86230456008c1488003002204840c9802d050e02ac3c480d31e36006c0e180eb0d06104a016c00100aa034a011c0010006004419480d302da006a00ec007087a00ba00dd2cf032616ac76280790a72473400e40038002003c0038011045607dc335862300460a4437696010472006c13583a1003216242fa8003050e0ec417b823b01561e240698795008a00b431589b312da0e2c21e89f30e7213b2016c001000e188c1578a0113fe36f4281838d01fa4f82001c001024202140fc8113032a06dc001803f246e05142de8e67024e074c1aa80d280330064008401b80020a4409081f70c4608ac08480f100be006c9a98617050e046c0bd815f015625343c480d319de15bc014c74130ee082a011c0010022048411581f70c46099400f80df050e0064011862b0c520004003826b03ee19ac13980450dd60ecc46689b311fe00a4aa192988053003c003875500860e2c21e89f30a5e269419c81251891008e003800104d617d42c480df050e099433582af24f628044ff87550ea626941738ca300620ce41c5817f0bc209cc37586948033000400c40118002001c0088291004609741e481f70c4608ac11c863f08ca10a4016828705fa061c49d8dbd194624b44ad8a01196e39cc01485d309d500b60008007001e008c12e81f70c4608ac00882912c021bb431f8465085219ac016826b074200cc2fa8fdb069249944fc87950c5622d418a40338002001c115863f002e00441488023005a09741e481f70c4608e43768465085219ac02280330e8e147c2f88349009a4992019c0072a864842016c001000e003c12e83c903ee188c11c86ed0c7e1194214866b02e600b41a49265196e13b43ca86270c5627cc4fc81cb0b6e26cc4d28dad116a010c26f849b0d26099c362402d801e001c1e482392c021194214866b0be217ec2fc85ab12a6230425d825f140227fc5028a07134a24b445a902f005207fc18a8a6704360182011c001002218fc0fb8623023e00e4003800104560a4411c846508520a1c1d882fd015624ec6de8795125a256c6b18e72802300040038033006a0504143863f045607dc132802304ba00443118465085218bc01682730dd60ecc25385f1069201362768795039218b201ac001011600cc011822b03ee099412e8011002e188c0278207006a01342f8877506921d8c08283270f121e543cb828f08ee18b41268eeb03361242026c62f01b2147c2f4851d02b63b1201ac001000e08ac0fb8265004600cc12e80110c7e005c311926724ca1d1c1cd4011800e003c000826b0c4618fc23284290cd614bc2fa85891fb60cfc19e834924ca27cc4fc87950f2e18ac4c388b5002223344d9837d11fe010c26083070b4e04940978a1680670004003802304d618fc214822b03ee19ac31180df050e0e3c297862f04e61bac1d9802d006617c41a48cb70f2a27b43168945035239ca016c001000e0a1c31f8429057649944ff85f1125a1c9a011c001001e001c0b9863f002e008412e862308ca10a411581f70cd6008c143838f028209cc37583b3005a144431586291366010c2fd802f839613b2016c001001e08ac0fb86eb050e188c31f84650cd60aec1b282f9140216442c78dbd0059008e045806c804303c400f805f26a606642d794cb038d006601780d2802f0004069400f80020a2a003c1e3000300040078185002e1f6c00340178002003c0c28019000e005cbcb40198032008c0004019801e0ca40268000802f0064000c001002e001c00794a90dde038a00bc001002e001c07b800f041252a200bc01703ea574c00b81f516c6000600397b7002e001c00080710135005ebde800780420b0400783290002005c0108035001e05040008007024220740f781b30b6208142f88062804300040908d27000d005e00b800f032d005e00b800f0282103402c8006802f001c0078185002e00849cb805d04de0084003800f000202c403b80ed02361da47df83b902ce054a013c67702420bec08d82ab2b024a5a010c06700ba20844f388b513ba31ec010842b0c5618a4032839d048a009c26c807b0a0a01a406a40658042017441089dd18f6019c21586290c56279c45a89e51396277c651800700ea091401384d900f61414032846b144a029203dd55925123e5a03ac677000255bc77080770f124a5a010c06700ba20844ee8bdb18f600842ca839d0b2a003c2e294a9082a2b5a010c02116ca2d8406a85048043001c33b800f0002048401082b100ea04fc10291c101e644e203ac6770ece20fa010c00103aa17c42838747000e003c01080ef23a2035a033c00700b22e5c410805d000e01644ee8c7b0812189c00381550001017602e8821000e574c2ca87c90d12000401785c501324e5a02ec05d000e003c000806716c601c415a807500ef064c9ad407580ee043c09e407181da1c7410b8c850efe03cc0af406780ba2d8c003800f0002064c0e2877f26b6185c087815f23a20852031c42109510176007800703ea000402c82b513aa05dc194875d002b06bc0798015021e4d6a02ccba9000100f608d82ab14b2178c0c6402f807a046c090830f02ea00f2003c007001e06e40e880070582006400382c1000e04b402c805d0002003c090881d1eae00ba02ec18f0342))) (q (q (ReplayFast.packedGroup 5 0x2c0038001001a006413580150456188c17b878b2e9e49c42fa80270c7d006600080d3001a01dc039806e801b000c0078001000e002c00a8287045607dc16e81f10e9219ac028801904d617d42a3836f022a0cec19c84c1098e27cc4fa89ed001a36b44e582eb124625eca59837d0a12001c2fa8589048e4d0a00cc00101a6000400182dd0032048400a804b1dfa04ac64b92cf03c256bc015401980060004003800b001e0b7402881f70e9207c400a8287045618fc1c792e10852117c9d780cf13e627d44f68435134a36b44e58945188e52cc0b881db1389005600080d300fe000c003800b000207c411581f70cd60b740288019002a0a443a486391eae016c31f825d08524dc41e495a50a2500660008007001607dc13580450bea0dba00ac00300020b7400a82110252007c02781ab0641005624381568017000c0008284800700043fc80010032188c005800306520a1c00a80d30cfa1e7417183b10036189c314862b021a00040038019050e002c13580150bea000c35b87c90c7e0e3c1a48cb7061a27cc6de8eb680370004003826b055e140c4ff40198002002c001809101a60ca40008085032a07b4020400b801600dc001400b80021fe400080190002188c005825d0c7e006c14883c9003a0e3c0008007050e1194214800305da328c4969211004a32dc0b887470f3a17c414d8092803b000400180f501a5006e001871700165dc40278199007500560008003018a034a005c0010ff2000406980150212000c3ce800a802b000400a86230c7e006c143838f0762001c232805f2b6a0bb200dc0150406000a00cc00303be034a00ac0010042034a001c0010ff2000a008c0070852118c0a6823e800700040698001001e005400880030c4608ac33b875d03ea567c03f829104c20a1c17b83b102ee08ec13986f900321cf43c487a108a209f40cd8815067628046d686c28033023ca3b8329246e16f4088808d2b5d005600080d30022000c038875d01462ea44ea82b502ee0052008c00101a6001c00086230c7e11942148003045619dc3ae81f500fe0a4414383b1071e0bf411d845112761e2449680e880170484078805f259e185c08d817b08260aac0b281b10051000e0008007001e00441f8822b03ee19ac311800304ba006401182910dda580411c83c9003609ac2c485f5074200b4005846b047600744b689531366097c080964c8017003c003866b0dda16242fa802d07420f2411c9601005e00744b68953118226cc474897704be18ac50089ff05ce251c19a81b5017604dc0058508805f003c00396010cd611bc53b89b3119a27cc4fc896d12de36b4173843d0396) (ReplayFast.packedGroup 4 0x41a00ec00900a619f43c4862f05f600f416b401b80120004181814a8033002433e80ca80270024009800d8002188c00a800d016e0022006c003000e002c0068001071e0a1c31f832b03ee004413292e124e2499c9d789f313da1e4c3138149134a36f463d85e907da02d428e81410332034200ac06b001100460058007001200043a38749031207da006c6b70013000c0038001002a003400b8677003a0004003800d01da002400c826b003601442c485f5022a27cc4c380110242007c0248163135205a200fc019065100460058001000e003c11582730de2002400c826b0bea04544fa89cb0f1e04c44f689450b120054143863f071e007c1d693af0022079433880be8037006c004c003000e0004006801501a619dc00e80070002003406986770e8e006413580ed0d6651dc00480510bea1d0c14d81ad003f00040038015050e18fc1c7842908be32dc87d817080130004005800f000e00343a380d30cee03b435984bb0e9e1d4411582730de200641358015050e188c17b878b04fa28044ff89871b5a328c4a38e930716254c460897714b6236c00f85f50b8600242d3401f8006000400c800d0e8e034c33b80ed0d6651dc39e954b0aea0ca400c9477001a03b402485e70016000411586230f1617c42a2813d069100760d682d08037)) (q (ReplayFast.packedGroup 3 0xec4214831f1b2a08dc1c9895b12b2255c14d8dbd194624b463d8233156a458c73982f506ba03f41188149017212540d2837d04d612940cc80eb0199000e001800503e6002400281a71809001600480050cfa18e404f881c800b0024002800d024207640c2400d800e0004004800501da1c4c31180110cfa18fc00692710f12015c1c1400d8012030c002c00903be000431f800503ee188c008800d050e0e3c003800b001e49c49d79267029a053c1ec8510801b00240a8814b037e413402340058006000400381f70c460044132832b001a004c13580450032006c17b801d2e9e09f42fe85ff140227fc4d28ca3000a) (q (ReplayFast.packedGroup 1 0x1c0028291063e000c006863f10e20a1c1d892d080070024001800d0e8e21c4050400d8016001c00780010c7e000c00282910c460054143838f08e2) (ReplayFast.packedGroup 0 0x170012077c00580090002))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h53 h58 h59 h64 h96 h100 h105 h107 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2906,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z852,Z3883,Z852,Z852⟩,Z1455,(R Z2351 u48 48)⟩,⟨⟨(R u7 Z292 7),Z3291,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z986,Z3968,Z986,Z986⟩,Z1573,(R u121 Z2529 121)⟩,⟨⟨Z480,Z3495,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4044,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1822,Z2661⟩,⟨⟨(R u6 Z653 6),Z3696,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1336,Z4150,Z1336,Z1336⟩,(R u112 Z2039 112),Z2802⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3907,Z884,Z884⟩,Z1481,Z2372⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3322,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z3984,Z1031,Z1031⟩,(R (R u32 Z1612 32) u64 64),Z2573⟩,⟨⟨Z528,Z3524,Z528,Z528⟩,⟨Z1186,Z4063,Z1186,Z1186⟩,(R Z1901 u69 69),Z2691⟩,⟨⟨(R u7 Z694 7),Z3775,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1372 u123 123),Z4166,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u44 Z2128 44),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3178,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,(R Z3929 u53 53),Z919,Z919⟩,Z1500,(R u107 Z2419 107)⟩,⟨⟨(R u65 Z396 65),Z3375,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),(R Z4006 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1701,(R Z2615 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3579,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1237,(R Z4085 u53 53),Z1237,Z1237⟩,(R u70 Z1946 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3824,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1388 32),(R u44 Z2237 44),Z2855⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3231,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z949,Z3946,Z949,Z949⟩,(R u32 Z1536 32),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z442,Z3424,Z442,Z442⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,(R Z2645 u123 123)⟩,⟨⟨Z619,Z3620,Z619,Z619⟩,⟨(R Z1292 u58 58),Z4117,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1978 7),Z2782⟩,⟨⟨(R u1 Z804 1),Z3860,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1416,Z2306,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2910,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3895,Z860,Z860⟩,Z1460,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 Z3296 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z3972,Z992,Z992⟩,Z1579,Z2541⟩,⟨⟨(R Z500 u43 43),Z3505,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1152 71),Z4048,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1875 u5 5) u53 53),Z2665⟩,⟨⟨(R u70 Z667 70),Z3712,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),Z4154,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2070 57),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z3911,Z894,Z894⟩,(R u32 Z1485 32),Z2396⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3327,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z3988,Z1037,Z1037⟩,(R u1 Z1647 1),Z2583⟩,⟨⟨(R u44 Z537 44),Z3547,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1210 u96 96),Z4070,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1915 6),(R Z2697 u100 100)⟩,⟨⟨(R u7 Z701 7),Z3783,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1376 32),Z2161,Z2839⟩⟩,⟨⟨⟨Z162,(R Z3182 u64 64),Z162,Z162⟩,⟨Z926,Z3933,Z926,Z926⟩,Z1514,Z2424⟩,⟨⟨(R u65 Z408 65),Z3382,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1715,Z2623⟩,⟨⟨Z580,Z3593,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4089,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1951 70),Z2764⟩,⟨⟨(R u32 Z745 32),Z3828,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1392 32),(R (R u44 (R Z2245 u43 43) 44) u48 48),Z2859⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3235 u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z955,Z3950,Z955,Z955⟩,(R u32 Z1540 32),Z2488⟩,⟨⟨Z454,Z3441,Z454,Z454⟩,⟨(R u7 Z1113 7),Z4029,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1772 u43 43),Z2649⟩,⟨⟨(R Z628 u69 69),Z3635,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1300,Z4121,Z1300,Z1300⟩,(R u71 Z1994 71),Z2786⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1423 u96 96),(R (R Z2325 u105 105) u125 125),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2925 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z870,Z3899,Z870,Z870⟩,Z1468,Z2362⟩,⟨⟨(R u71 Z308 71),(R u112 Z3304 112),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3976,Z999,Z999⟩,(R Z1584 u96 96),(R Z2562 u58 58)⟩,⟨⟨(R u107 Z507 107),Z3510,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1158,Z4054,Z1158,Z1158⟩,Z1883,Z2675⟩,⟨⟨(R u70 Z674 70),Z3735,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1349,(R Z4158 u53 53),Z1349,Z1349⟩,(R u57 Z2083 57),Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3111 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3917,Z898,Z898⟩,Z1490,(R u112 Z2410 112)⟩,⟨⟨(R u1 Z370 1),Z3335,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z3994,Z1045,Z1045⟩,(R u65 Z1676 65),(R Z2591 u122 122)⟩,⟨⟨Z548,Z3564,Z548,Z548⟩,⟨(R u57 Z1223 57),Z4074,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1923 6),Z2730⟩,⟨⟨(R u71 Z714 71),Z3789,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1380 32),(R (R Z2168 u105 105) u122 122),Z2844⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3200,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z933,Z3937,Z933,Z933⟩,Z1526,(R u112 Z2464 112)⟩,⟨⟨Z424,Z3388,Z424,Z424⟩,⟨(R u70 Z1086 70),Z4014,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,Z2632⟩,⟨⟨(R Z601 u5 5),Z3611,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),(R Z4107 u100 100),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1965 7),Z2768⟩,⟨⟨(R u112 Z772 112),Z3833,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1399,Z2280,Z2866⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3246,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,(R Z3956 u100 100),Z972,Z972⟩,Z1547,(R u57 Z2502 57)⟩,⟨⟨Z463,Z3458,Z463,Z463⟩,⟨(R u7 Z1122 7),Z4033,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u107 Z1789 107),Z2653⟩,⟨⟨(R u6 Z635 6),Z3651,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,(R Z4135 u53 53),Z1309,Z1309⟩,(R u71 Z2002 71),Z2791⟩,⟨⟨(R u65 Z832 65),Z3875,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1428,Z2329,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3903,Z876,Z876⟩,(R Z1477 u125 125),(R u112 Z2367 112)⟩,⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3980,Z1003,Z1003⟩,(R u32 Z1608 32),(R Z2567 u58 58)⟩,⟨⟨(R u107 Z516 107),Z3517,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u32 Z1174 32),Z4059,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1890,Z2682⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,⟨Z1362,Z4162,Z1362,Z1362⟩,(R u44 Z2121 44),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3925,Z905,Z905⟩,(R u32 Z1494 32),(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u1 Z379 1),Z3352,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,(R Z1687 u105 105),Z2598⟩,⟨⟨Z561,Z3572,Z561,Z561⟩,⟨(R u57 Z1231 57),Z4079,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),Z2742⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1384,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2849⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3209 u122 122) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z942,Z3942,Z942,Z942⟩,(R Z1531 u96 96),(R u112 Z2475 112)⟩,⟨⟨Z433,Z3413,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4018,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1743 u100 100),(R Z2641 u123 123)⟩,⟨⟨Z612,Z3615,Z612,Z612⟩,⟨Z1271,(R Z4111 u100 100),Z1271,Z1271⟩,(R u7 Z1973 7),(R Z2777 u53 53)⟩,⟨⟨(R u1 Z795 1),Z3841,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1409,Z2299,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z976,Z3962,Z976,Z976⟩,Z1553,(R u121 Z2522 121)⟩,⟨⟨Z472,Z3473,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4039,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u44 Z1804 44),Z2657⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1319 u122 122),Z4139,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2011,Z2796⟩,⟨⟨Z840,Z3879,Z840,Z840⟩,Z1451,Z2337,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2907,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3884,Z854,Z854⟩,Z1456,(R Z2355 u48 48)⟩,⟨⟨(R u7 Z295 7),Z3292,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z987,(R Z3969 u53 53),Z987,Z987⟩,Z1575,(R u121 Z2531 121)⟩,⟨⟨Z486,Z3498,Z486,Z486⟩,⟨(R u71 Z1146 71),Z4045,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2662⟩,⟨⟨Z656,Z3703,Z656,Z656⟩,⟨Z1339,Z4151,Z1339,Z1339⟩,(R u112 Z2045 112),Z2803⟩⟩,⟨⟨⟨Z35,Z3096,Z35,Z35⟩,⟨Z886,Z3908,Z886,Z886⟩,(R u32 Z1482 32),Z2374⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3323,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z3985,Z1032,Z1032⟩,(R (R u32 Z1613 32) u64 64),Z2577⟩,⟨⟨(R u44 Z531 44),Z3534,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1193,(R Z4065 u100 100),Z1193,Z1193⟩,(R Z1902 u69 69),(R Z2694 u100 100)⟩,⟨⟨(R u7 Z695 7),Z3776,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1373 u123 123),Z4167,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u44 Z2130 44),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3179 u58 58) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,(R Z3930 u53 53),Z921,Z921⟩,Z1506,(R u107 Z2420 107)⟩,⟨⟨(R u65 Z399 65),Z3376,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4007,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,(R Z2616 u59 59)⟩,⟨⟨(R Z577 u108 108),Z3581,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1246 121),Z4086,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1947 70),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3825,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1389,(R u44 Z2238 44),Z2856⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3232 u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z3947,Z950,Z950⟩,(R u32 Z1537 32),(R u112 Z2485 112)⟩,⟨⟨Z443,Z3425,Z443,Z443⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,(R Z2646 u123 123)⟩,⟨⟨Z622,Z3623,Z622,Z622⟩,⟨(R Z1293 u58 58),(R Z4118 u53 53),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1988 71),Z2783⟩,⟨⟨(R u1 Z806 1),Z3861,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1417,Z2311,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2911,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3896,Z863,Z863⟩,Z1462,(R u112 Z2359 112)⟩,⟨⟨(R u71 Z301 71),(R u112 Z3298 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z993,Z3973,Z993,Z993⟩,(R Z1581 u96 96),Z2548⟩,⟨⟨Z503,Z3506,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1876 u5 5) u53 53),Z2666⟩,⟨⟨(R u70 Z668 70),Z3725,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u59 59),Z4155,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2072 57),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z3912,Z895,Z895⟩,Z1486,Z2398⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3328,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,(R Z3991 u100 100),Z1039,Z1039⟩,Z1661,Z2586⟩,⟨⟨Z538,Z3550,Z538,Z538⟩,⟨(R Z1213 u96 96),Z4071,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1918 6),(R Z2698 u100 100)⟩,⟨⟨(R u7 Z703 7),Z3784,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1377,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2840⟩⟩,⟨⟨⟨Z163,(R (R Z3184 u58 58) u64 64),Z163,Z163⟩,⟨Z928,Z3934,Z928,Z928⟩,Z1516,(R u107 Z2425 107)⟩,⟨⟨(R u65 Z411 65),Z3384,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1716,Z2626⟩,⟨⟨Z590,Z3596,Z590,Z590⟩,⟨(R u121 Z1255 121),(R Z4102 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1952,Z2765⟩,⟨⟨(R u32 Z751 32),Z3829,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1393 32),(R (R u44 (R Z2246 u43 43) 44) u48 48),Z2860⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3236 u59 59) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z956,Z3951,Z956,Z956⟩,(R u32 Z1541 32),(R u57 Z2490 57)⟩,⟨⟨Z457,Z3443,Z457,Z457⟩,⟨(R u7 Z1116 7),Z4030,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u107 Z1783 107),Z2650⟩,⟨⟨(R Z630 u69 69),Z3641,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1301,Z4122,Z1301,Z1301⟩,(R u71 Z1997 71),Z2787⟩,⟨⟨(R u65 Z826 65),Z3868,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1424 u96 96),(R Z2326 u125 125),Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2926 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3900,Z872,Z872⟩,Z1471,Z2363⟩,⟨⟨(R u71 Z309 71),(R u112 Z3307 112),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3977,Z1000,Z1000⟩,(R Z1585 u96 96),(R Z2563 u58 58)⟩,⟨⟨(R u107 Z510 107),Z3512,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,Z1884,Z2677⟩,⟨⟨(R u70 Z676 70),Z3737,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1350,(R Z4159 u53 53),Z1350,Z1350⟩,(R Z2086 u43 43),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3918,Z900,Z900⟩,Z1491,(R u112 Z2411 112)⟩,⟨⟨(R u1 Z373 1),Z3337,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z3997,Z1048,Z1048⟩,(R u65 Z1679 65),(R Z2592 u122 122)⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,⟨(R u57 Z1225 57),Z4075,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),Z2736⟩,⟨⟨(R u71 Z717 71),Z3792,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1381 32),(R (R Z2169 u108 108) u122 122),Z2845⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3205 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3938,Z935,Z935⟩,(R Z1528 u96 96),(R u112 Z2465 112)⟩,⟨⟨Z425,Z3390,Z425,Z425⟩,⟨(R u70 Z1089 70),Z4015,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,Z2633⟩,⟨⟨(R Z602 u5 5),Z3612,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),(R (R Z4108 u53 53) u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1967 7),Z2770⟩,⟨⟨(R u112 Z778 112),Z3835,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1403,Z2283,Z2869⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3247,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3957,Z973,Z973⟩,Z1549,(R u57 Z2503 57)⟩,⟨⟨Z466,Z3469,Z466,Z466⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1795 u100 100),Z2654⟩,⟨⟨(R u6 Z638 6),Z3656,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z4136,Z1312,Z1312⟩,(R u71 Z2003 71),Z2792⟩,⟨⟨(R u65 Z834 65),Z3876,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1434,Z2334,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2943 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3904,Z878,Z878⟩,(R Z1478 u125 125),(R u112 Z2368 112)⟩,⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3981,Z1004,Z1004⟩,(R (R u32 Z1609 32) u64 64),Z2568⟩,⟨⟨(R u107 Z519 107),Z3519,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1176,Z4060,Z1176,Z1176⟩,Z1892,Z2684⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,⟨Z1365,Z4163,Z1365,Z1365⟩,Z2122,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3926,Z907,Z907⟩,(R u32 Z1496 32),(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R u1 Z385 1),Z3353,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z4003,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2601⟩,⟨⟨Z565,Z3574,Z565,Z565⟩,⟨(R u57 Z1232 57),Z4081,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1940 70),Z2745⟩,⟨⟨(R u71 Z726 71),Z3818,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1385,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2850⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3210 u122 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z945,Z3943,Z945,Z945⟩,(R Z1533 u96 96),(R u112 Z2477 112)⟩,⟨⟨Z434,Z3415,Z434,Z434⟩,⟨(R u70 Z1097 70),(R Z4020 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,(R Z2642 u123 123)⟩,⟨⟨Z613,Z3616,Z613,Z613⟩,⟨Z1274,(R Z4112 u100 100),Z1274,Z1274⟩,(R u7 Z1974 7),(R Z2778 u53 53)⟩,⟨⟨(R u1 Z798 1),Z3854,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1410,Z2301,Z2882⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3260 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z3965,Z977,Z977⟩,Z1560,(R u121 Z2523 121)⟩,⟨⟨Z473,Z3488,Z473,Z473⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1810 44),Z2658⟩,⟨⟨(R u6 Z648 6),Z3670,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1320 u122 122),Z4147,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2017,Z2797⟩,⟨⟨Z845,Z3880,Z845,Z845⟩,Z1452,Z2339,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2908,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3885,Z856,Z856⟩,Z1457,(R u112 Z2356 112)⟩,⟨⟨(R u7 Z296 7),(R u112 Z3293 112),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,(R Z3970 u53 53),Z990,Z990⟩,Z1576,(R u121 Z2532 121)⟩,⟨⟨(R Z496 u43 43),Z3500,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1854,Z2663⟩,⟨⟨(R u70 Z661 70),Z3708,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1343,Z4152,Z1343,Z1343⟩,(R u112 Z2051 112),Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3909,Z889,Z889⟩,(R u32 Z1483 32),Z2380⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3324,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z3986,Z1034,Z1034⟩,Z1640,Z2579⟩,⟨⟨Z532,Z3545,Z532,Z532⟩,⟨Z1196,Z4066,Z1196,Z1196⟩,Z1905,Z2695⟩,⟨⟨(R u7 Z697 7),Z3778,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1374 u123 123),Z2135,Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3180 u58 58) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z3931,Z924,Z924⟩,Z1512,(R u107 Z2421 107)⟩,⟨⟨(R u65 Z402 65),Z3378,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z4008,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,(R Z2618 u59 59)⟩,⟨⟨(R Z578 u108 108),Z3589,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1249 121),Z4087,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1949 70),(R Z2752 u125 125)⟩,⟨⟨Z735,Z3826,Z735,Z735⟩,Z1390,(R u44 Z2239 44),Z2857⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3948,Z951,Z951⟩,(R u32 Z1538 32),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z450,Z3427,Z450,Z450⟩,⟨Z1105,(R Z4027 u53 53),Z1105,Z1105⟩,Z1758,Z2647⟩,⟨⟨Z625,Z3629,Z625,Z625⟩,⟨(R Z1294 u58 58),Z4119,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1991 71),Z2784⟩,⟨⟨(R u1 Z811 1),Z3862,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1421,Z2317,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2923 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3897,Z866,Z866⟩,Z1465,Z2360⟩,⟨⟨(R u71 Z302 71),Z3301,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z3974,Z995,Z995⟩,(R Z1582 u96 96),Z2551⟩,⟨⟨(R u107 Z504 107),Z3508,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1155 71),(R Z4051 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1879,Z2667⟩,⟨⟨(R u70 Z670 70),Z3727,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1347 u59 59),Z4156,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2074 57),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3104 u108 108) u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,(R Z3915 u100 100),Z896,Z896⟩,Z1487,(R (R Z2404 u43 43) u48 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3331,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,(R Z3992 u100 100),Z1041,Z1041⟩,(R u65 Z1670 65),(R Z2588 u122 122)⟩,⟨⟨(R u44 Z540 44),Z3557,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1216,(R Z4072 u53 53),Z1216,Z1216⟩,(R u6 Z1920 6),(R Z2699 u100 100)⟩,⟨⟨(R u7 Z704 7),Z3786,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1378,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2841⟩⟩,⟨⟨⟨Z188,Z3198,Z188,Z188⟩,⟨Z929,Z3935,Z929,Z929⟩,Z1517,(R u107 Z2427 107)⟩,⟨⟨(R Z417 u105 105),Z3385,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1724,Z2627⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,⟨(R u121 Z1257 121),(R Z4104 u100 100),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1958,Z2766⟩,⟨⟨(R Z761 u48 48),Z3830,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1394 32),Z2276,Z2862⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3237 u59 59),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,Z3952,Z958,Z958⟩,(R u32 Z1543 32),(R u57 Z2496 57)⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4031,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2651⟩,⟨⟨(R Z632 u69 69),Z3644,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1306,Z4133,Z1306,Z1306⟩,(R u71 Z1999 71),Z2788⟩,⟨⟨(R u65 Z828 65),Z3873,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1426 u96 96),(R (R Z2327 u105 105) u125 125),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3901,Z873,Z873⟩,Z1475,Z2365⟩,⟨⟨(R u71 Z310 71),(R Z3312 u96 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3978,Z1001,Z1001⟩,(R u32 Z1589 32),(R Z2565 u58 58)⟩,⟨⟨Z512,Z3514,Z512,Z512⟩,⟨(R u32 Z1168 32),Z4057,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1886,Z2678⟩,⟨⟨(R u70 Z677 70),Z3743,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1351,(R Z4160 u53 53),Z1351,Z1351⟩,Z2117,Z2823⟩⟩,⟨⟨⟨Z88,(R u57 Z3117 57),Z88,Z88⟩,⟨Z902,Z3921,Z902,Z902⟩,(R u32 Z1492 32),(R u112 Z2412 112)⟩,⟨⟨(R u1 Z376 1),Z3339,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z3998,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1682 65),(R Z2593 u122 122)⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4076,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1925 6),Z2738⟩,⟨⟨(R u71 Z720 71),Z3810,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1382 32),(R u107 Z2214 107),Z2846⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3206 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3940,Z937,Z937⟩,(R Z1529 u96 96),(R u112 Z2469 112)⟩,⟨⟨Z428,Z3408,Z428,Z428⟩,⟨(R u70 Z1091 70),Z4016,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1741 u100 100),Z2636⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,⟨Z1263,(R Z4109 u100 100),Z1263,Z1263⟩,(R u7 Z1968 7),Z2771⟩,⟨⟨(R Z786 u96 96),Z3837,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1404,Z2289,Z2872⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z974,Z3958,Z974,Z974⟩,Z1550,(R u121 Z2516 121)⟩,⟨⟨Z468,Z3470,Z468,Z468⟩,⟨(R u7 Z1126 7),(R Z4036 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1800,Z2655⟩,⟨⟨(R u6 Z642 6),Z3658,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1317 u122 122),Z4137,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2004 71),Z2793⟩,⟨⟨(R u65 Z835 65),Z3877,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1449,Z2335,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3905,Z880,Z880⟩,(R Z1479 u125 125),(R u112 Z2369 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3320,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3982,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R u32 Z1610 32) u64 64),Z2570⟩,⟨⟨Z521,Z3521,Z521,Z521⟩,⟨(R u32 Z1178 32),Z4061,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1895,Z2686⟩,⟨⟨(R u7 Z688 7),Z3757,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1370 u123 123),Z4164,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2124,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3166,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3927,Z913,Z913⟩,(R u32 Z1497 32),(R u112 Z2416 112)⟩,⟨⟨(R u1 Z386 1),Z3372,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2607⟩,⟨⟨Z574,Z3575,Z574,Z574⟩,⟨(R u57 Z1234 57),Z4083,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1941 70),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3820,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1386 32),(R (R (R u107 Z2221 107) u108 108) u123 123),Z2853⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3211,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z3944,Z947,Z947⟩,Z1534,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z437,Z3417,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4021,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1745 u100 100),Z2643⟩,⟨⟨Z616,Z3617,Z616,Z616⟩,⟨Z1277,Z4114,Z1277,Z1277⟩,(R u7 Z1976 7),Z2780⟩,⟨⟨(R u1 Z800 1),Z3858,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1411,Z2302,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3261 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z3966,Z979,Z979⟩,Z1571,(R u121 Z2525 121)⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1812,Z2659⟩,⟨⟨(R u6 Z650 6),Z3689,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),(R Z4148 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2023,Z2800⟩,⟨⟨Z847,Z3881,Z847,Z847⟩,Z1453,Z2346,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2909,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3886,Z858,Z858⟩,Z1459,(R u112 Z2357 112)⟩,⟨⟨(R u7 Z297 7),Z3295,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3971,Z991,Z991⟩,Z1578,Z2537⟩,⟨⟨(R Z498 u43 43),Z3501,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R u71 Z1150 71),Z4047,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1863,Z2664⟩,⟨⟨(R u70 Z664 70),Z3710,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),(R Z4153 u53 53),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z2060 u100 100),Z2805⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3910,Z892,Z892⟩,(R u32 Z1484 32),Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3325,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,(R u1 Z1644 1),Z2580⟩,⟨⟨(R u44 Z534 44),Z3546,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1202,Z4068,Z1202,Z1202⟩,(R u6 Z1912 6),(R Z2696 u100 100)⟩,⟨⟨(R u7 Z700 7),Z3780,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1375,(R Z2142 u58 58),Z2838⟩⟩,⟨⟨⟨Z161,(R (R Z3181 u58 58) u64 64),Z161,Z161⟩,⟨Z925,Z3932,Z925,Z925⟩,Z1513,Z2422⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,(R Z2619 u59 59)⟩,⟨⟨(R Z579 u108 108),Z3591,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1251 121),Z4088,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1950 70),Z2753⟩,⟨⟨Z739,Z3827,Z739,Z739⟩,Z1391,(R u44 Z2243 44),Z2858⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3234 u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3949,Z952,Z952⟩,(R u32 Z1539 32),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z451,Z3434,Z451,Z451⟩,⟨Z1110,Z4028,Z1110,Z1110⟩,(R Z1768 u43 43),Z2648⟩,⟨⟨(R Z627 u69 69),Z3633,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z4120,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1993 71),Z2785⟩,⟨⟨(R u65 Z821 65),Z3864,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1422 u96 96),(R (R Z2323 u105 105) u125 125),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2924 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3898,Z868,Z868⟩,Z1466,Z2361⟩,⟨⟨(R u71 Z303 71),(R u112 Z3302 112),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3975,Z998,Z998⟩,(R Z1583 u96 96),Z2560⟩,⟨⟨Z506,Z3509,Z506,Z506⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2674⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1348 u59 59),Z4157,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2081 57),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3106 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,(R Z3916 u100 100),Z897,Z897⟩,Z1488,(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3333,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z3993,Z1043,Z1043⟩,(R u65 Z1673 65),(R Z2589 u122 122)⟩,⟨⟨(R u44 Z543 44),Z3563,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1220 57),Z4073,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1921 6),Z2729⟩,⟨⟨(R u7 Z706 7),Z3787,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1379,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2843⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3199,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z931,Z3936,Z931,Z931⟩,Z1525,(R u112 Z2463 112)⟩,⟨⟨Z421,Z3386,Z421,Z421⟩,⟨Z1079,Z4013,Z1079,Z1079⟩,Z1725,Z2630⟩,⟨⟨Z599,Z3606,Z599,Z599⟩,⟨(R u121 Z1258 121),(R Z4106 u100 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1962 7),Z2767⟩,⟨⟨(R u112 Z769 112),Z3832,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1395,Z2277,Z2863⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3245,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z964,(R Z3955 u100 100),Z964,Z964⟩,(R u32 Z1544 32),(R u57 Z2497 57)⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,⟨(R u7 Z1120 7),Z4032,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 Z1786 107),Z2652⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,⟨Z1307,Z4134,Z1307,Z1307⟩,(R u71 Z2000 71),Z2790⟩,⟨⟨(R u65 Z830 65),Z3874,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1427 u96 96),(R (R Z2328 u105 105) u125 125),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2928 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3902,Z875,Z875⟩,(R Z1476 u125 125),(R u112 Z2366 112)⟩,⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3979,Z1002,Z1002⟩,(R u32 Z1601 32),(R Z2566 u58 58)⟩,⟨⟨(R u107 Z513 107),Z3515,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u32 Z1172 32),(R Z4058 u53 53),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1889,Z2680⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1356,(R Z4161 u53 53),Z1356,Z1356⟩,(R u44 Z2118 44),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3118 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3922,Z903,Z903⟩,(R u32 Z1493 32),(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨(R u1 Z377 1),Z3341,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1685 65),Z2594⟩,⟨⟨Z559,Z3570,Z559,Z559⟩,⟨(R u57 Z1229 57),(R Z4078 u100 100),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),Z2739⟩,⟨⟨(R u71 Z721 71),Z3816,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1383,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2847⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3207 u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3941,Z939,Z939⟩,(R Z1530 u96 96),(R u112 Z2471 112)⟩,⟨⟨Z431,Z3412,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4017,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1742 u100 100),Z2639⟩,⟨⟨Z610,Z3614,Z610,Z610⟩,⟨Z1269,(R Z4110 u100 100),Z1269,Z1269⟩,(R u7 Z1971 7),(R Z2776 u53 53)⟩,⟨⟨Z792,Z3839,Z792,Z792⟩,Z1405,Z2297,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3258 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z975,Z3961,Z975,Z975⟩,Z1552,(R u121 Z2519 121)⟩,⟨⟨Z469,Z3472,Z469,Z469⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1803,Z2656⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1318 u122 122),Z4138,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2005,Z2794⟩,⟨⟨(R u65 Z837 65),Z3878,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1450,Z2336,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3906,Z882,Z882⟩,(R Z1480 u125 125),(R u112 Z2371 112)⟩,⟨⟨Z315,Z3321,Z315,Z315⟩,⟨(R (R Z1030 u5 5) u53 53),Z3983,(R (R Z1030 u5 5) u53 53),(R (R Z1030 u5 5) u53 53)⟩,(R (R u32 Z1611 32) u64 64),Z2571⟩,⟨⟨Z527,Z3522,Z527,Z527⟩,⟨(R u32 Z1181 32),Z4062,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R Z1900 u69 69),Z2688⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1371 u123 123),Z4165,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2126,Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3168,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3928,Z916,Z916⟩,Z1499,(R u112 Z2418 112)⟩,⟨⟨Z391,Z3373,Z391,Z391⟩,⟨(R u6 Z1065 6),(R Z4005 u53 53),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1699,Z2613⟩,⟨⟨(R Z575 u108 108),Z3577,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1235 57),Z4084,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3823,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1387 32),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2854⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3225,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z948,Z3945,Z948,Z948⟩,(R u32 Z1535 32),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z440,Z3422,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,(R Z2644 u123 123)⟩,⟨⟨Z618,Z3619,Z618,Z618⟩,⟨(R Z1291 u58 58),Z4116,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1977 7),Z2781⟩,⟨⟨(R u1 Z802 1),Z3859,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1415,Z2304,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3263 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3967,Z981,Z981⟩,Z1572,(R u121 Z2528 121)⟩,⟨⟨Z477,Z3491,Z477,Z477⟩,⟨(R u71 Z1142 71),(R Z4043 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1817 44),Z2660⟩,⟨⟨(R u6 Z651 6),Z3690,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,Z4149,Z1322,Z1322⟩,(R Z2033 u48 48),Z2801⟩,⟨⟨Z849,Z3882,Z849,Z849⟩,Z1454,Z2348,Z2905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
